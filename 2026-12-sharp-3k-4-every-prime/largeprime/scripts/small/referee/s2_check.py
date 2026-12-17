"""Referee check of Theorem S2 (SMALL.md section 3): banded cells, independent of the authors' code.

A record (ok = true) carries an exact certificate: cell [l1,l2]x[m1,m2], quartic Q (constant), F[k] = (c0, c1)
(Ps, Px, Pz, w affine in mu), P[k] = (a0, bl, bm) (ya..zD affine in (lam, mu)), and band [R1, R2].
For an integer R in the band and integers (a, b) with (a/R, b/R) in the cell, the Lean certificate is
theta_L = (Q; R^2 Ps(mu), R^2 Px(mu), R^2 Pz(mu); R w(mu); R ya(lam,mu), ...; R^2 z0(lam,mu), ...),
lam = a/R, mu = b/R (Lemma S; checked symbolically in lemma_s_check.py).

Checks per record (selectable):
  'phys'  (relaxation, all (lam,mu) in the cell and all R in the band at once)  exact global minimum of
          D = Bd - Phi over the polytope in (lam, mu, sigma[, alpha][, beta]) given by the authors' relaxation:
            l1<=lam<=l2, m1<=mu<=m2, 0<=sigma<=Smax = l2+m2+1-3/R2,
            alpha>0: 1/R2<=alpha<=1, sigma>=mu-3/R1+2alpha, sigma>=mu-alpha   (same for beta with lam)
          by face enumeration (no corner argument); plus z0,zA,zB,zD >= 0 at the cell corners (affine).
  'obj'   obj(lam,mu,delta,N) = objective(theta_L; lam R, mu R, R-3, N R)/R^4 (built from the literal Lean formula,
          R^k -> delta^(4-k)) is < 0 on (cell meet Omega) x [1/R2, 1/R1] at N = 63/4 and N = 230 (Bernstein, exact),
          and z0 >= 0 on the cell (then convex in N).
  'four'  G_mu(s,x,z) = Ps(mu)s^2+Px(mu)x^2+Pz(mu)z^2+Q4 - |w(mu)| sxz >= 0 on D(l2, mu, rho), rho = 1-3/R2,
          for all mu in [m1, m2]: 4-D Bernstein over exact charts (mu, tau, x, zeta), projective charts at the origin.
  'pts'   end-to-end at actual integers: sampled R in the band, integer pairs (a,b) with (a/R,b/R) in the cell and in
          the region R<=a<=b<=min(2a,3R-1); theta_L built at (a,b,R); hP by brute force over all integer triples
          (R <= BF_MAX) or by the exact real relaxation at that (a,b,R) (3-variable QP, contains every integer
          triple); objective at every integer p (R <= ALLP_MAX) or at both ends (+ z0_L >= 0); Fourier on the
          pair's own domain (3-D, as in s1_check) for a few pairs.
Usage: python3 s2_check.py [--checks phys,obj,four,pts] [--sample K] [--seed S] files.jsonl ..."""
import sys, os, json, time, random
from gmpy2 import mpq
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from rcore import (Q, Poly, KEYS, lean_phys, lean_physBound, lean_objective, integerise, prove, qp_min,
                   ZERO, ONE, HALF)
import s1_check

HERE = os.path.dirname(os.path.abspath(__file__))
OUT = os.path.join(HERE, 'out')
BF_MAX = 40
ALLP_MAX = 60


def load_records(files, only_ok=True):
    recs = []
    for f in files:
        for ln, line in enumerate(open(f)):
            line = line.strip()
            if not line:
                continue
            r = json.loads(line)
            if only_ok and not r.get('ok'):
                continue
            r['_src'] = (os.path.basename(f), ln)
            recs.append(r)
    return recs


class Cert:
    def __init__(self, rec):
        c = rec['cert']
        self.cell = tuple(Q(v) for v in c['cell'])
        self.Q = {k: Q(v) for k, v in c['Q'].items()}
        self.F = {k: (Q(v[0]), Q(v[1])) for k, v in c['F'].items()}
        self.P = {k: (Q(v[0]), Q(v[1]), Q(v[2])) for k, v in c['P'].items()}
        self.band = tuple(int(v) for v in rec['band'])
        assert set(self.Q) == {'s4', 's2x2', 's2z2', 'x4', 'z4', 'x2z2'}
        assert set(self.F) == {'Ps', 'Px', 'Pz', 'w'}
        assert set(self.P) == {'ya', 'yb', 'yc', 'z0', 'zA', 'zB', 'zD'}

    def f(self, k, mu):
        a, b = self.F[k]
        return a + b * mu

    def p(self, k, lam, mu):
        a, bl, bm = self.P[k]
        return a + bl * lam + bm * mu

    def theta_L(self, a, b, R):
        lam, mu = mpq(a, R), mpq(b, R)
        T = dict(self.Q)
        for k in ('Ps', 'Px', 'Pz'):
            T[k] = self.f(k, mu) * R * R
        T['w'] = self.f('w', mu) * R
        for k in ('ya', 'yb', 'yc'):
            T[k] = self.p(k, lam, mu) * R
        for k in ('z0', 'zA', 'zB', 'zD'):
            T[k] = self.p(k, lam, mu) * R * R
        return T


# ------------------------------------------------------------------ (phys) relaxation, exact global QP
def phys_relax(C, Smax_mode='authors'):
    l1, l2, m1, m2 = C.cell
    R1, R2 = C.band
    da, db = mpq(1, R2), mpq(1, R1)
    rho_max = 1 - 3 * da
    out = {'ok': True, 'items': {}}
    zmin = min(C.p(k, L, M) for k in ('z0', 'zA', 'zB', 'zD') for L in (l1, l2) for M in (m1, m2))
    out['items']['z>=0'] = float(zmin)
    out['ok'] &= zmin >= 0
    Qd = C.Q
    for (IA, IB) in ((0, 0), (1, 0), (0, 1), (1, 1)):
        names = ['lam', 'mu', 'sg'] + (['al'] if IA else []) + (['be'] if IB else [])
        n = len(names)
        V = {nm: Poly.var(i, n) for i, nm in enumerate(names)}
        lam, mu, sg = V['lam'], V['mu'], V['sg']
        al = V['al'] if IA else Poly.const(0, n)
        be = V['be'] if IB else Poly.const(0, n)
        m = lambda k: C.P[k][0] + C.P[k][1] * lam + C.P[k][2] * mu
        T = dict(Qd)
        for k in ('ya', 'yb', 'yc', 'z0', 'zA', 'zB', 'zD'):
            T[k] = m(k)
        Dp = lean_physBound(T, sg, al, be, 1, IA, IB) - lean_phys(T, sg, al, be)
        rows, rhs = [], []

        def add(co, bd):   # sum co[name]*var <= bd
            rows.append([mpq(co.get(nm, 0)) for nm in names])
            rhs.append(mpq(bd))
        add({'lam': -1}, -l1); add({'lam': 1}, l2); add({'mu': -1}, -m1); add({'mu': 1}, m2)
        add({'sg': -1}, 0)
        if Smax_mode == 'authors':
            add({'sg': 1}, l2 + m2 + rho_max)
        else:
            add({'sg': 1, 'lam': -1, 'mu': -1}, rho_max)
        if IA:
            add({'al': -1}, -da); add({'al': 1}, 1)
            add({'mu': 1, 'al': 2, 'sg': -1}, 3 * db)      # sigma >= mu - 3/R1 + 2 alpha
            add({'mu': 1, 'al': -1, 'sg': -1}, 0)          # sigma >= mu - alpha  (alpha-cut)
        if IB:
            add({'be': -1}, -da); add({'be': 1}, 1)
            add({'lam': 1, 'be': 2, 'sg': -1}, 3 * db)
            add({'lam': 1, 'be': -1, 'sg': -1}, 0)
        val, arg = qp_min(Dp, rows, rhs)
        key = f'P{IA}{IB}'
        out['items'][key] = (float(val) if val is not None else None,
                             [float(v) for v in arg] if arg is not None else None)
        if val is not None and val < 0:
            out['ok'] = False
    return out


# ------------------------------------------------------------------ (obj)
def obj_poly(C, N):
    """obj(lam, mu, delta) at fixed N as a Poly in 3 variables, from the literal Lean objective."""
    n = 4   # lam, mu, R, (N fixed)
    lam, mu, R = (Poly.var(i, n) for i in range(3))
    T = dict(C.Q)
    for k in ('Ps', 'Px', 'Pz'):
        T[k] = (C.F[k][0] + C.F[k][1] * mu) * R * R
    T['w'] = (C.F['w'][0] + C.F['w'][1] * mu) * R
    for k in ('ya', 'yb', 'yc'):
        T[k] = (C.P[k][0] + C.P[k][1] * lam + C.P[k][2] * mu) * R
    for k in ('z0', 'zA', 'zB', 'zD'):
        T[k] = (C.P[k][0] + C.P[k][1] * lam + C.P[k][2] * mu) * R * R
    O = lean_objective(T, lam * R, mu * R, R - 3, R * mpq(N))
    t = {}
    for e, c in O.t.items():
        assert e[2] <= 4 and e[3] == 0
        k = (e[0], e[1], 4 - e[2])
        t[k] = t.get(k, ZERO) + c
    return Poly(3, {k: v for k, v in t.items() if v != 0})


def omega_disjoint(lb_, mb_):
    (la, lb), (ma, mb) = lb_, mb_
    return lb < 1 or la > 3 or mb < 1 or ma > 3 or mb < la or ma > 2 * lb


def in_omega(L, M):
    return L >= 1 and L <= M and M <= 2 * L and M <= 3


def obj_check(C):
    l1, l2, m1, m2 = C.cell
    R1, R2 = C.band
    out = {'ok': True}
    z0min = min(C.p('z0', L, M) for L in (l1, l2) for M in (m1, m2))
    out['z0>=0'] = z0min >= 0
    out['ok'] &= z0min >= 0
    box = [(l1, l2), (m1, m2), (mpq(1, R2), mpq(1, R1))]
    for N in (mpq(63, 4), mpq(230)):
        P = obj_poly(C, N)
        r = prove(P, box, 'lt0', skip=lambda b: omega_disjoint(b[0], b[1]),
                  genuine=lambda pt: in_omega(pt[0], pt[1]), max_boxes=200000)
        out[f'N={N}'] = {k: (str(v) if not isinstance(v, (int, bool)) else v) for k, v in r.items()}
        out['ok'] &= r['ok']
    return out


# ------------------------------------------------------------------ (four) 4-D
def projective(G4, which):
    """G4 in (mu, s, x, z) at fixed mu substituted already -> 3 vars (s,x,z); g(t,a,c) = G(t v)/t^2."""
    return s1_check.projective(G4, which)


def four_check(C, T0=mpq(1, 2), max_boxes=400000):
    l1, l2, m1, m2 = C.cell
    R1, R2 = C.band
    rho = 1 - mpq(3, R2)
    L = l2
    out = {'ok': True, 'parts': {}, 'boxes': 0}
    w0, w1 = C.F['w']
    cuts = {m1, m2}
    wa, wb = C.f('w', m1), C.f('w', m2)
    if wa * wb < 0:
        cuts.add(-w0 / w1)
    if m1 < L + rho < m2:
        cuts.add(L + rho)
    cuts = sorted(cuts)
    # G_mu(s,x,z) with mu a variable: vars (mu, s, x, z)
    n = 4
    mu, s, x, z = (Poly.var(i, n) for i in range(4))
    Qd = C.Q

    def Gmu(eps):
        aff = lambda k: C.F[k][0] + C.F[k][1] * mu
        return (aff('Ps') * s ** 2 + aff('Px') * x ** 2 + aff('Pz') * z ** 2 + Qd['s4'] * s ** 4
                + Qd['s2x2'] * s ** 2 * x ** 2 + Qd['s2z2'] * s ** 2 * z ** 2 + Qd['x4'] * x ** 4 + Qd['z4'] * z ** 4
                + Qd['x2z2'] * x ** 2 * z ** 2 - eps * aff('w') * s * x * z)
    assert L <= m1 + rho, 'chart B would need x > mu + rho'
    for ma, mb in zip(cuts[:-1], cuts[1:]):
        wm = C.f('w', (ma + mb) / 2)
        eps = 1 if wm >= 0 else -1
        assert eps * C.f('w', ma) >= 0 and eps * C.f('w', mb) >= 0
        G = Gmu(eps)
        V = [Poly.var(i, 4) for i in range(4)]     # (mu, tau, x, zeta)
        M_, tau, X, zeta = V
        # chart B: s = (mu + rho - x) tau, z = mu zeta
        PB = G.subst([M_, (M_ + rho - X) * tau, X, M_ * zeta])
        box = [(ma, mb), (ZERO, ONE), (ZERO, L), (ZERO, ONE)]
        skipB = lambda b: ((b[0][1] + rho - b[2][0]) * b[1][1] <= T0 and b[2][1] <= T0 and b[0][1] * b[3][1] <= T0)
        r = prove(PB, box, 'ge0', skip=skipB, max_boxes=max_boxes)
        out['parts'][f'B[{float(ma):.4f},{float(mb):.4f}]'] = r
        # chart A: s = (L + rho - z) tau, z = zmax(mu) zeta
        if mb <= L + rho:
            zmx = M_
            zf = lambda mm: mm
        else:
            assert ma >= L + rho
            zmx = Poly.const(L + rho, 4)
            zf = lambda mm: L + rho
        PA = G.subst([M_, (L + rho - zmx * zeta) * tau, X, zmx * zeta])
        skipA = lambda b: ((L + rho - zf(b[0][0]) * b[3][0]) * b[1][1] <= T0 and b[2][1] <= T0
                           and zf(b[0][1]) * b[3][1] <= T0)
        r = prove(PA, box, 'ge0', skip=skipA, max_boxes=max_boxes)
        out['parts'][f'A[{float(ma):.4f},{float(mb):.4f}]'] = r
        # near: cube [0,T0]^3 inside D for every mu (T0 <= 1 <= l1, m1; 2 T0 <= 1 <= mu + rho); G affine in mu
        assert T0 <= l1 and T0 <= m1 and 2 * T0 <= m1 + rho
        for m0 in (ma, mb):
            G3 = G.subst([Poly.const(m0, 3), Poly.var(0, 3), Poly.var(1, 3), Poly.var(2, 3)])
            for which in 'SXZ':
                g = s1_check.projective(G3, which)
                r = prove(g, [(ZERO, T0), (ZERO, ONE), (ZERO, ONE)], 'ge0', max_boxes=max_boxes)
                out['parts'][f'near{which}@{float(m0):.4f}'] = r
    for k, v in out['parts'].items():
        out['boxes'] += v['boxes']
        out['ok'] &= v['ok']
    return out


# ------------------------------------------------------------------ (pts) end-to-end at integer points
def cell_pairs(C, R):
    import math
    l1, l2, m1, m2 = C.cell
    out = []
    alo = max(R, math.ceil(l1 * R))
    ahi = min(3 * R - 1, math.floor(l2 * R))
    for a in range(alo, ahi + 1):
        blo = max(a, math.ceil(m1 * R))
        bhi = min(2 * a, 3 * R - 1, math.floor(m2 * R))
        for b in range(blo, bhi + 1):
            assert l1 <= mpq(a, R) <= l2 and m1 <= mpq(b, R) <= m2
            out.append((a, b))
    return out


def phys_real_relax_point(T, a, b, R):
    """exact min of physBound - phys over the real relaxation of the integer hP set at fixed (a,b,R)."""
    r = R - 3
    S = a + b + r
    worst = None
    if T['z0'] < 0:
        return T['z0'], 'z0'
    for (IA, IB) in ((0, 0), (1, 0), (0, 1), (1, 1)):
        names = ['sg'] + (['al'] if IA else []) + (['be'] if IB else [])
        n = len(names)
        V = {nm: Poly.var(i, n) for i, nm in enumerate(names)}
        sg = V['sg']
        al = V['al'] if IA else Poly.const(0, n)
        be = V['be'] if IB else Poly.const(0, n)
        Dp = lean_physBound(T, sg, al, be, 1, IA, IB) - lean_phys(T, sg, al, be)
        rows, rhs = [], []

        def add(co, bd):
            rows.append([mpq(co.get(nm, 0)) for nm in names]); rhs.append(mpq(bd))
        add({'sg': -1}, -1); add({'sg': 1}, S)
        if IA:
            add({'al': -1}, -1); add({'al': 1}, R); add({'al': 2, 'sg': -1}, 3 - b)
        if IB:
            add({'be': -1}, -1); add({'be': 1}, R); add({'be': 2, 'sg': -1}, 3 - a)
        val, arg = qp_min(Dp, rows, rhs)
        if val is None:
            continue
        if worst is None or val < worst[0]:
            worst = (val, (IA, IB, [str(v) for v in arg]))
    return worst


def pts_check(C, rng, n_R=3, max_pairs=40, n_four=1, verbose=False):
    R1, R2 = C.band
    Rs = sorted({R1, R2} | ({rng.randint(R1, R2)} if R2 > R1 else set()))[:n_R + 1]
    out = {'ok': True, 'R': {}, 'npairs': 0, 'four': []}
    for R in Rs:
        pairs = cell_pairs(C, R)
        if len(pairs) > max_pairs:
            ext = {min(pairs), max(pairs), min(pairs, key=lambda p: (p[1], p[0])), max(pairs, key=lambda p: (p[1], -p[0]))}
            pairs = sorted(ext | set(rng.sample(pairs, max_pairs - len(ext))))
        res = {'npairs': len(pairs), 'P': None, 'O': None}
        for (a, b) in pairs:
            T = C.theta_L(a, b, R)
            D, Ti = integerise(T)
            sign_ok = all(T[k] >= 0 for k in ('z0', 'zA', 'zB', 'zD'))
            if R <= BF_MAX:
                w, arg, cnt = s1_check.phys_bruteforce(Ti, a, b, R)
                pv = -mpq(w, D * R * R)        # min of (bound - phys), scaled
                how = 'bruteforce'
            else:
                v = phys_real_relax_point(T, a, b, R)
                pv = v[0] / (R * R)
                how = 'realQP'
            o, parg, rg = s1_check.objective_check(Ti, a, b, R, ends_only=(R > ALLP_MAX))
            ov = mpq(o, D * R ** 4)
            ok = sign_ok and pv >= 0 and ov < 0
            if R > ALLP_MAX:
                ok &= T['z0'] >= 0
            if res['P'] is None or pv < res['P'][0]:
                res['P'] = (pv, (a, b), how)
            if res['O'] is None or ov > res['O'][0]:
                res['O'] = (ov, (a, b), parg)
            out['ok'] &= ok
            out['npairs'] += 1
        res['P'] = (float(res['P'][0]), res['P'][1], res['P'][2]) if res['P'] else None
        res['O'] = (float(res['O'][0]), res['O'][1], res['O'][2]) if res['O'] else None
        out['R'][R] = res
    # Fourier at a few genuine integer points (pair's own domain, 3-D)
    cand = [(R, ab) for R in Rs for ab in cell_pairs(C, R)]
    for (R, (a, b)) in rng.sample(cand, min(n_four, len(cand))):
        T = C.theta_L(a, b, R)
        F = s1_check.fourier_check(T, R, mpq(a, R), mpq(b, R))
        out['four'].append((R, a, b, F['ok'], F['boxes']))
        out['ok'] &= F['ok']
    return out


# ------------------------------------------------------------------ main
def rec_key(rec, checks):
    import hashlib
    h = hashlib.sha256(json.dumps([rec['cert'], rec['band']], sort_keys=True).encode()).hexdigest()[:24]
    return h + ':' + ','.join(sorted(checks))


def main(files, checks, sample, seed, cache_file=None):
    rng = random.Random(seed)
    recs = load_records(files)
    if sample and sample < len(recs):
        recs = rng.sample(recs, sample)
    os.makedirs(OUT, exist_ok=True)
    cache = {}
    if cache_file and os.path.exists(cache_file):
        cache = json.load(open(cache_file))
    allok = True
    rows = []
    for i, rec in enumerate(recs):
        key = rec_key(rec, checks)
        if key in cache:
            row = cache[key]
            row['src'] = rec['_src']
            rows.append(row)
            allok &= row['ok']
            continue
        C = Cert(rec)
        row = {'src': rec['_src'], 'cell': [str(v) for v in C.cell], 'band': C.band}
        t0 = time.time()
        ok = True
        if 'phys' in checks:
            P = phys_relax(C)
            row['phys'] = P
            ok &= P['ok']
        if 'obj' in checks:
            O = obj_check(C)
            row['obj'] = O
            ok &= O['ok']
        if 'four' in checks:
            F = four_check(C)
            row['four'] = {'ok': F['ok'], 'boxes': F['boxes'],
                           'fails': {k: {kk: str(vv) for kk, vv in v.items()} for k, v in F['parts'].items() if not v['ok']}}
            ok &= F['ok']
        if 'pts' in checks:
            Pp = pts_check(C, rng)
            row['pts'] = Pp
            ok &= Pp['ok']
        row['ok'] = ok
        row['secs'] = round(time.time() - t0, 1)
        allok &= ok
        rows.append(row)
        msg = f"[{i+1}/{len(recs)}] {rec['_src'][0]}:{rec['_src'][1]} cell {row['cell']} band {list(C.band)} -> {'ok' if ok else 'FAIL'}"
        if 'phys' in checks:
            its = row['phys']['items']
            msg += ' phys ' + ' '.join(f"{k}=" + (f"{(v[0] if isinstance(v, tuple) else v):.3g}" if (v[0] if isinstance(v, tuple) else v) is not None else 'empty') for k, v in its.items())
        if 'obj' in checks:
            msg += f" obj {row['obj']['ok']}"
        if 'four' in checks:
            msg += f" four {row['four']['ok']} ({row['four']['boxes']} boxes)"
        if 'pts' in checks:
            msg += f" pts {row['pts']['ok']} ({row['pts']['npairs']} pairs; four {row['pts']['four']})"
        print(msg + f" [{row['secs']}s]", flush=True)
        if cache_file:
            cache[key] = json.loads(json.dumps(row, default=str))
            json.dump(cache, open(cache_file + '.tmp', 'w'), default=str)
            os.replace(cache_file + '.tmp', cache_file)
    tag = '_'.join(sorted(checks)) + (f'_s{sample}' if sample else '_all')
    json.dump(rows, open(os.path.join(OUT, f'S2_{tag}.json'), 'w'), default=str, indent=1)
    nf = [r['src'] for r in rows if not r['ok']]
    print('S2', tag, 'records', len(recs), '->', 'ALL OK' if allok else 'SOME FAIL', 'failed:', nf, flush=True)
    json.dump(nf, open(os.path.join(OUT, f'S2_{tag}_failed.json'), 'w'), default=str)
    return allok


if __name__ == '__main__':
    args = sys.argv[1:]
    checks = {'phys', 'obj', 'four', 'pts'}
    sample = 0
    seed = 0
    if '--checks' in args:
        checks = set(args[args.index('--checks') + 1].split(','))
    if '--sample' in args:
        sample = int(args[args.index('--sample') + 1])
    if '--seed' in args:
        seed = int(args[args.index('--seed') + 1])
    cache_file = None
    if '--cache' in args:
        cache_file = args[args.index('--cache') + 1]
    skipnext = {'--checks', '--sample', '--seed', '--cache'}
    files = [a for i, a in enumerate(args) if not a.startswith('--') and (i == 0 or args[i - 1] not in skipnext)]
    main(files, checks, sample, seed, cache_file)
