"""Referee check of Theorem S1 (SMALL.md section 2) from results/G{R}.json, independent of the authors' code.

For every stored certificate (scaled q, s4 = -1) we build the Lean certificate theta_L ourselves
(Ps,Px,Pz,z0,zA,zB,zD times R^2; ya,yb,yc,w times R; quartic part unchanged) and check the hypotheses of
Extremal.adaptive_bound DIRECTLY for every covered pair (a, b), r = R - 3:
  (Z)  z0, zA, zB, zD >= 0
  (P)  brute force: every natural triple (sigma, alpha, beta) of the pair's OWN hP set
       (alpha, beta <= R, sigma <= a+b+r, alpha>0 -> sigma >= b-3+2alpha, beta>0 -> sigma >= a-3+2beta,
        sigma = 0 -> alpha = beta = 0), phys <= physBound with the Lean indicator values; no union, no closed form
  (O)  objective(theta_L; a, b, r, p) < 0 at EVERY integer p in [max(ceil(63R/4), a+2b+r), 230R-1]
       (option --ends: only at the two ends, plus the exact p^2-coefficient z0_L >= 0)
  (F)  optional: G_L(s,x,z) = fourier(theta_L; s,x,z, w*) >= 0 with the worst w* (|w*| <= sxz) on the true
       domain {s,x,z >= 0, x <= a, z <= b, s+x <= b+r or s+z <= a+r} of the group's largest pair (amax, bmax)
       (it contains every pair's domain).  Method: scaled coordinates (divide by R, exact), exact charts
       s = (mu+rho-x) tau and s = (lam+rho-z) tau onto boxes, Bernstein branch and bound; the cube [0,T0]^3 at the
       origin (where G = 0) by three projective charts (s,x,z) = t(1,a,c), t(a,1,c), t(a,c,1) with g = G/t^2.
  coverage: every integer pair R <= a <= b <= min(2a, 3R-1) lies in the pts of some passing certificate.
Usage: python3 s1_check.py [--ends] [--fourier all|none|N(sample size per R)] R [R ...]"""
import sys, os, json, time, random
from gmpy2 import mpq
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from rcore import Q, Poly, KEYS, lean_fourier, lean_phys, lean_physBound, lean_objective, integerise, prove, ONE, ZERO

HERE = os.path.dirname(os.path.abspath(__file__))
RESULTS = os.path.join(HERE, '..', 'results')
OUT = os.path.join(HERE, 'out')


def unscale(q, R):
    T = {}
    for k in KEYS:
        v = q[k]
        if k in ('Ps', 'Px', 'Pz', 'z0', 'zA', 'zB', 'zD'):
            v = v * R * R
        elif k in ('ya', 'yb', 'yc', 'w'):
            v = v * R
        T[k] = mpq(v)
    return T


def region_pairs(R):
    return {(a, b) for a in range(R, 3 * R) for b in range(a, min(2 * a, 3 * R - 1) + 1)}


def p_range(a, b, R):
    r = R - 3
    plo = max((63 * R + 3) // 4, a + 2 * b + r)
    assert 4 * plo >= 63 * R and (plo == a + 2 * b + r or 4 * (plo - 1) < 63 * R)
    return plo, 230 * R - 1


def phys_bruteforce(Ti, a, b, R):
    """max over the pair's own hP set of (phys - physBound) (integerised); and the number of triples."""
    r = R - 3
    S = a + b + r
    worst, arg, cnt = None, None, 0
    for al in range(R + 1):
        for be in range(R + 1):
            for sg in range(S + 1):
                if al > 0 and sg < b - 3 + 2 * al:
                    continue
                if be > 0 and sg < a - 3 + 2 * be:
                    continue
                if sg == 0 and not (al == 0 and be == 0):
                    continue
                iS = 1 if sg > 0 else 0
                iA = 1 if al > 0 else 0
                iB = 1 if be > 0 else 0
                d = lean_phys(Ti, sg, al, be) - lean_physBound(Ti, sg, al, be, iS, iA, iB)
                cnt += 1
                if worst is None or d > worst:
                    worst, arg = d, (sg, al, be)
    return worst, arg, cnt


def objective_check(Ti, a, b, R, ends_only):
    r = R - 3
    plo, phi = p_range(a, b, R)
    ps = (plo, phi) if ends_only else range(plo, phi + 1)
    worst, arg = None, None
    for p in ps:
        o = lean_objective(Ti, a, b, r, p)
        if worst is None or o > worst:
            worst, arg = o, p
    return worst, arg, (plo, phi)


# ------------------------------------------------------------------ Fourier
def scaled_G(T, R):
    """G(s,x,z) = G_L(Rs, Rx, Rz) / R^4 with G_L = fourier(T; s,x,z,0) - |T.w| s x z (worst w)."""
    n = 3
    s, x, z = (Poly.var(i, n) for i in range(3))
    T0 = dict(T)
    T0['w'] = ZERO
    GL = lean_fourier(T0, s, x, z, 0) - abs(T['w']) * s * x * z
    G = GL.subst([s * R, x * R, z * R]) / (R ** 4)
    return G


def projective(G, which):
    """g(t, a, c) = G(t v)/t^2, v = (1,a,c) / (a,1,c) / (a,c,1)."""
    n = 3
    t, a, c = (Poly.var(i, n) for i in range(3))
    v = {'S': (t, t * a, t * c), 'X': (t * a, t, t * c), 'Z': (t * a, t * c, t)}[which]
    H = G.subst(list(v))
    out = {}
    for e, co in H.t.items():
        assert e[0] >= 2, 'G has a term of degree < 2'
        out[(e[0] - 2,) + e[1:]] = co
    return Poly(3, out)


def fourier_check(T, R, lam, mu, T0=mpq(1, 2), max_boxes=400000):
    """G >= 0 on D(lam, mu, rho) (scaled), rho = 1 - 3/R.  Returns dict."""
    rho = 1 - mpq(3, R)
    G = scaled_G(T, R)
    for e in G.t:
        assert 2 <= sum(e) <= 4
    res = {'ok': True, 'parts': {}, 'boxes': 0}
    n = 3
    X, Z, tau = (Poly.var(i, n) for i in range(3))
    # chart B: s + x <= mu + rho ; s = (mu + rho - x) tau ; x in [0, lam], z in [0, mu]
    PB = G.subst([(mu + rho - X) * tau, X, Z])
    boxB = [(ZERO, lam), (ZERO, mu), (ZERO, ONE)]
    skipB = lambda b: b[0][1] <= T0 and b[1][1] <= T0 and (mu + rho - b[0][0]) * b[2][1] <= T0
    r = prove(PB, boxB, 'ge0', skip=skipB, max_boxes=max_boxes)
    res['parts']['chartB'] = r
    # chart A: s + z <= lam + rho ; z <= min(mu, lam + rho)
    zmax = min(mu, lam + rho)
    PA = G.subst([(lam + rho - Z) * tau, X, Z])
    boxA = [(ZERO, lam), (ZERO, zmax), (ZERO, ONE)]
    skipA = lambda b: b[0][1] <= T0 and b[1][1] <= T0 and (lam + rho - b[1][0]) * b[2][1] <= T0
    r = prove(PA, boxA, 'ge0', skip=skipA, max_boxes=max_boxes)
    res['parts']['chartA'] = r
    # the cube [0, T0]^3 lies in D (x <= T0 <= lam, z <= T0 <= mu, s + x <= 2 T0 <= 1 <= mu + rho)
    assert T0 <= lam and T0 <= mu and 2 * T0 <= mu + rho
    for which in 'SXZ':
        g = projective(G, which)
        r = prove(g, [(ZERO, T0), (ZERO, ONE), (ZERO, ONE)], 'ge0', max_boxes=max_boxes)
        res['parts']['near' + which] = r
    for k, v in res['parts'].items():
        res['boxes'] += v['boxes']
        res['ok'] &= v['ok']
    return res


# ------------------------------------------------------------------ main
def check_R(R, ends_only=False, fourier='none', seed=0, verbose=True):
    d = json.load(open(os.path.join(RESULTS, f'G{R}.json')))
    t0 = time.time()
    assert d.get('R', R) == R
    certs = d['certs']
    allp = region_pairs(R)
    rng = random.Random(seed + R)
    if fourier == 'all':
        fset = set(range(len(certs)))
    elif fourier == 'none':
        fset = set()
    else:
        fset = set(rng.sample(range(len(certs)), min(int(fourier), len(certs))))
    cov = set()
    rep = {'R': R, 'ncerts': len(certs), 'npairs': len(allp), 'certs': []}
    allok = True
    for i, c in enumerate(certs):
        q = {k: Q(v) for k, v in c['q'].items()}
        cr = {'i': i, 'box': c.get('box'), 'npts': len(c['pts'])}
        missing = [k for k in KEYS if k not in q]
        extra = [k for k in q if k not in KEYS]
        cr['keys_ok'] = not missing and not extra
        if missing:
            cr['ok'] = False
            rep['certs'].append(cr)
            allok = False
            continue
        cr['s4'] = str(q['s4'])
        cr['w'] = float(q['w'])
        T = unscale(q, R)
        D, Ti = integerise(T)
        pts = [tuple(p) for p in c['pts']]
        cr['pts_in_region'] = all(p in allp for p in pts)
        cr['dup_pts'] = len(pts) != len(set(pts))
        sign_ok = all(T[k] >= 0 for k in ('z0', 'zA', 'zB', 'zD'))
        cr['sign_ok'] = sign_ok
        # physical, objective per pair
        pw, ow, ntri = None, None, 0
        for (a, b) in pts:
            w, arg, cnt = phys_bruteforce(Ti, a, b, R)
            ntri += cnt
            wn = mpq(w, D * R * R)          # scaled units (phys - bound)/R^2
            if pw is None or wn > pw[0]:
                pw = (wn, (a, b), arg)
            o, parg, rng_p = objective_check(Ti, a, b, R, ends_only)
            on = mpq(o, D * R ** 4)         # scaled units objective / R^4
            if ow is None or on > ow[0]:
                ow = (on, (a, b), parg, rng_p)
        cr['P_worst'] = float(pw[0]); cr['P_arg'] = [pw[1], pw[2]]; cr['P_ok'] = pw[0] <= 0
        cr['O_worst'] = float(ow[0]); cr['O_arg'] = [ow[1], ow[2], ow[3]]; cr['O_ok'] = ow[0] < 0
        cr['ntriples'] = ntri
        if ends_only:
            cr['convex_ok'] = T['z0'] >= 0
        ok = cr['keys_ok'] and sign_ok and cr['P_ok'] and cr['O_ok'] and q['s4'] == -1
        if i in fset:
            amax = max(a for a, b in pts)
            bmax = max(b for a, b in pts)
            tf = time.time()
            F = fourier_check(T, R, mpq(amax, R), mpq(bmax, R))
            cr['F_ok'] = F['ok']
            cr['F_boxes'] = F['boxes']
            cr['F_parts'] = {k: {kk: (str(vv) if not isinstance(vv, (int, bool)) else vv) for kk, vv in v.items()}
                             for k, v in F['parts'].items()}
            cr['F_secs'] = round(time.time() - tf, 1)
            ok = ok and F['ok']
        cr['ok'] = ok
        if ok:
            cov |= set(pts)
        allok &= ok
        rep['certs'].append(cr)
        if verbose:
            print(f"R={R} cert {i:2d} box={c.get('box')} npts={len(pts):3d} sign={sign_ok} "
                  f"P={cr['P_ok']} ({cr['P_worst']:.3e}) O={cr['O_ok']} ({cr['O_worst']:.3e}) "
                  f"F={cr.get('F_ok', '-')} ({cr.get('F_boxes', '-')} boxes, {cr.get('F_secs', '-')}s) "
                  f"w={cr['w']:.3g} triples={ntri}", flush=True)
    unc = sorted(allp - cov)
    rep['uncovered'] = unc
    rep['ok'] = allok and not unc
    rep['secs'] = round(time.time() - t0, 1)
    print(f"R={R}: {len(certs)} certificates, {len(allp)} pairs, uncovered {len(unc)}, "
          f"all certificates ok: {allok} -> {'PASS' if rep['ok'] else 'FAIL'} ({rep['secs']}s)", flush=True)
    if unc:
        print('   uncovered pairs:', unc[:20])
    os.makedirs(OUT, exist_ok=True)
    json.dump(rep, open(os.path.join(OUT, f'S1_R{R}_{"ends" if ends_only else "allp"}_F{fourier}.json'), 'w'),
              default=str, indent=1)
    return rep


if __name__ == '__main__':
    args = sys.argv[1:]
    ends = '--ends' in args
    four = 'none'
    if '--fourier' in args:
        four = args[args.index('--fourier') + 1]
    Rs = [int(a) for i, a in enumerate(args) if a.isdigit() and (i == 0 or args[i - 1] != '--fourier')]
    out = [check_R(R, ends_only=ends, fourier=four) for R in Rs]
    print('S1 SUMMARY:', {r['R']: ('PASS' if r['ok'] else 'FAIL') for r in out})
