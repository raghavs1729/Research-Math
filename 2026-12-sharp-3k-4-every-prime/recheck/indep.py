"""Independent end-to-end check of the EP63 small-R certificates, written from the Lean statement of
Extremal.adaptive_bound (Adaptive.lean) only.  For an integer point (R, a, b) with r = R - 3:
  theta_L = scaled cert evaluated at (lam, mu) = (a/R, b/R), unscaled: y*R, z*R^2, P*R^2, w*R, quartic as is.
  (Z)  z0,zA,zB,zD >= 0 (exact), w_L <= 0 (needed for the worst-w reduction used in the F screen)
  (hP) exact: for every (alpha, beta) in [0,R]^2, max over integer sigma of phys - physBound
       (concave in sigma since s4 = -1: ends + floor/ceil of vertex), plus the triple (0,0,0).
       Exhaustive in exact arithmetic for R <= RX; for larger R float screen of all (alpha,beta) + exact on worst 400.
  (O)  objective (literal Lean formula, exact) at every prime p with 63R <= 4p, a+2b+r <= p, p < 230R;
       also: interpolated quadratic has p^2-coeff >= 0 and is < 0 at both ends of the real interval.
  (hF) FLOAT screen only: random + boundary points of the true domain, then local minimisation.
Usage: python3 indep.py S1|S2 ..."""
import sys, json, glob, math, random, os
from fractions import Fraction as Fr
import numpy as np
HERE = sys.argv[2] if len(sys.argv) > 2 else '.'
RX = 120
NLOC = 20; MAXIT = 4000

def primes_upto(n):
    s = bytearray([1])*(n+1); s[0:2] = b'\x00\x00'
    for i in range(2, int(n**0.5)+1):
        if s[i]: s[i*i::i] = bytearray(len(s[i*i::i]))
    return [i for i in range(n+1) if s[i]]
PR = primes_upto(230*3000)

# ---- literal Lean definitions ----
def fourier(t, s, x, z, w):
    return (t['Ps']*s**2 + t['Px']*x**2 + t['Pz']*z**2 + t['s4']*s**4 + t['s2x2']*s**2*x**2
            + t['s2z2']*s**2*z**2 + t['x4']*x**4 + t['z4']*z**4 + t['x2z2']*x**2*z**2 + t['w']*w)
def phys(t, sg, al, be):
    return (t['s4']*sg**2 + t['s2x2']*sg*al + t['s2z2']*sg*be + t['x4']*al**2 + t['z4']*be**2 + t['x2z2']*al*be)
def physBound(t, sg, al, be, iS, iA, iB):
    return (t['ya']*al + t['yb']*be + t['yc']*sg + t['z0'] + t['zA']*(iS - 4*iA) + t['zB']*(iS - 4*iB)
            + t['zD']*(iS - 4*max(iA, iB)))
def objective(t, a, b, r, p):
    s = a + b + r
    return (t['Ps']*(p*s - s**2) + t['Px']*(p*a - a**2) + t['Pz']*(p*b - b**2)
            + p*(phys(t, s, a, b) + t['ya']*(a**2 - a) + t['yb']*(b**2 - b) + t['yc']*(s**2 - s) + t['z0']*(p - 1)
                 + (t['zA'] + t['zB'] + t['zD'])*(3*(b - a + r) + 3))
            - (t['s4']*s**4 + t['s2x2']*s**2*a**2 + t['s2z2']*s**2*b**2 + t['x4']*a**4 + t['z4']*b**4 + t['x2z2']*a**2*b**2)
            + t['w']*(p*a*b - a*b*s))

def unscale(q, R):
    t = dict(q)
    for k in ('ya', 'yb', 'yc'): t[k] = q[k]*R
    for k in ('z0', 'zA', 'zB', 'zD', 'Ps', 'Px', 'Pz'): t[k] = q[k]*R*R
    t['w'] = q['w']*R
    return t

def eval_band(cert, R, a, b):
    lam, mu = Fr(a, R), Fr(b, R); q = {k: Fr(v) for k, v in cert['Q'].items()}
    for k, (c0, c1) in cert['F'].items(): q[k] = Fr(c0) + Fr(c1)*mu
    for k, (c0, cl, cm) in cert['P'].items(): q[k] = Fr(c0) + Fr(cl)*lam + Fr(cm)*mu
    return q

def check_P(t, R, a, b):
    r = R - 3; S = a + b + r
    worst = None
    def upd(val, trip):
        nonlocal worst
        if worst is None or val > worst[0]: worst = (val, trip)
    upd(phys(t, 0, 0, 0) - physBound(t, 0, 0, 0, 0, 0, 0), (0, 0, 0))
    assert t['s4'] < 0
    def best_sigma(al, be, exact=True):
        iA, iB = int(al > 0), int(be > 0)
        lo = 1
        if al > 0: lo = max(lo, b - 3 + 2*al)
        if be > 0: lo = max(lo, a - 3 + 2*be)
        if lo > S: return None
        # f(sg) = s4 sg^2 + (s2x2 al + s2z2 be - yc) sg + const : vertex
        lin = t['s2x2']*al + t['s2z2']*be - t['yc']
        v = -lin/(2*t['s4'])
        cands = {lo, S, min(max(math.floor(v), lo), S), min(max(math.ceil(v), lo), S)}
        return [(phys(t, sg, al, be) - physBound(t, sg, al, be, 1, iA, iB), (sg, al, be)) for sg in cands]
    if R <= RX:
        for al in range(R+1):
            for be in range(R+1):
                res = best_sigma(al, be)
                if res:
                    for val, tr in res: upd(val, tr)
        return worst
    # float screen
    tf = {k: float(v) for k, v in t.items()}
    al = np.arange(R+1)[:, None].astype(float); be = np.arange(R+1)[None, :].astype(float)
    iA = (al > 0).astype(float); iB = (be > 0).astype(float)
    lo = np.ones((R+1, R+1)); lo = np.maximum(lo, np.where(al > 0, b - 3 + 2*al, 1)); lo = np.maximum(lo, np.where(be > 0, a - 3 + 2*be, 1))
    feas = lo <= S
    lin = tf['s2x2']*al + tf['s2z2']*be - tf['yc']; v = -lin/(2*tf['s4'])
    best = np.full((R+1, R+1), -np.inf)
    for sg in (lo, np.full_like(lo, S), np.clip(np.floor(v), lo, S), np.clip(np.ceil(v), lo, S)):
        val = (tf['s4']*sg**2 + tf['s2x2']*sg*al + tf['s2z2']*sg*be + tf['x4']*al**2 + tf['z4']*be**2 + tf['x2z2']*al*be
               - (tf['ya']*al + tf['yb']*be + tf['yc']*sg + tf['z0'] + tf['zA']*(1 - 4*iA) + tf['zB']*(1 - 4*iB) + tf['zD']*(1 - 4*np.maximum(iA, iB))))
        best = np.maximum(best, np.where(feas, val, -np.inf))
    idx = np.argsort(best, axis=None)[-400:]
    for k in idx:
        i, j = divmod(int(k), R+1)
        res = best_sigma(i, j)
        if res:
            for val, tr in res: upd(val, tr)
    return worst

def check_O(t, R, a, b):
    r = R - 3; plo = max(-(-63*R//4), a + 2*b + r); phi = 230*R - 1
    if plo > phi: return True, None
    # exact quadratic from 3 literal evaluations
    f0, f1, f2 = (objective(t, a, b, r, Fr(x)) for x in (0, 1, 2))
    c2 = (f2 - 2*f1 + f0)/2; c1 = f1 - f0 - c2; c0 = f0
    q = lambda p: c0 + c1*p + c2*p*p
    assert objective(t, a, b, r, Fr(plo)) == q(plo)
    ends = max(q(Fr(63*R, 4)) if Fr(63*R, 4) >= a + 2*b + r else q(Fr(a + 2*b + r)), q(Fr(230*R)))
    ok = c2 >= 0 and ends < 0
    import bisect
    i0 = bisect.bisect_left(PR, plo); i1 = bisect.bisect_right(PR, phi)
    wp = max((q(p) for p in PR[i0:i1]), default=None)
    if wp is not None: ok = ok and wp < 0
    return ok, (float(ends/R**4), None if wp is None else float(wp/R**4), i1 - i0)

def check_F(t, R, a, b, n=20000, rng=np.random.default_rng(1)):
    """float screen of fourier >= 0 on the domain, w = sxz (worst since w_L <= 0). Scaled by R."""
    r = R - 3
    tf = {k: float(v) for k, v in t.items()}
    lam, mu, rho = a/R, b/R, r/R
    def G(s, x, z):
        return (tf['Ps']*R**2*s**2 + tf['Px']*R**2*x**2 + tf['Pz']*R**2*z**2 + R**4*(tf['s4']*s**4 + tf['s2x2']*s**2*x**2
                + tf['s2z2']*s**2*z**2 + tf['x4']*x**4 + tf['z4']*z**4 + tf['x2z2']*x**2*z**2) + tf['w']*R**3*s*x*z)/R**4
    U = rng.random((4, n))
    x = U[0]*lam; z = U[1]*mu
    # region 1: s <= mu + rho - x ; region 2: s <= lam + rho - z ; bias s to its maximum
    smax1 = mu + rho - x; smax2 = lam + rho - z
    s1 = smax1*np.where(U[2] < 0.5, 1.0, U[3]); s2 = smax2*np.where(U[2] < 0.5, 1.0, U[3])
    # extra corners
    g = np.concatenate([G(s1, x, z), G(s2, x, z),
                        G(mu + rho - lam*U[0], lam*U[0], np.full(n, mu)), G(lam + rho - mu*U[1], np.full(n, lam), mu*U[1])])
    m = g.min()
    # local refinement from the 20 worst
    from scipy.optimize import minimize
    S = np.concatenate([np.stack([s1, x, z], 1), np.stack([s2, x, z], 1)])
    worst = np.argsort(np.concatenate([G(s1, x, z), G(s2, x, z)]))[:NLOC]
    for k in worst:
        reg = 0 if k < n else 1
        def fobj(v):
            s, xx, zz = v; xx = min(max(xx, 0), lam); zz = min(max(zz, 0), mu)
            smx = (mu + rho - xx) if reg == 0 else (lam + rho - zz)
            s = min(max(s, 0), smx)
            return G(s, xx, zz)
        res = minimize(fobj, S[k], method='Nelder-Mead', options={'xatol': 1e-10, 'fatol': 1e-14, 'maxiter': MAXIT})
        m = min(m, res.fun)
    return m

def run_S1(base):
    out = []
    for R in range(3, 16):
        d = json.load(open(f'{base}/results/G{R}.json'))
        cover = {}
        for c in d['certs']:
            q = {k: Fr(v) for k, v in c['q'].items()}
            for pt in c['pts']: cover.setdefault(tuple(pt), []).append(q)
        allp = [(a, b) for a in range(R, 3*R) for b in range(a, min(2*a, 3*R - 1) + 1)]
        nb = 0; worstP = -10**9; worstO = -10**9; minF = 10**9
        for (a, b) in allp:
            if (a, b) not in cover: print('UNCOVERED', R, a, b); nb += 1; continue
            for q in cover[(a, b)]:
                t = unscale(q, R)
                zok = all(t[k] >= 0 for k in ('z0', 'zA', 'zB', 'zD')) and t['w'] <= 0
                wp = check_P(t, R, a, b); ok, info = check_O(t, R, a, b)
                f = check_F(t, R, a, b, n=4000)
                worstP = max(worstP, float(wp[0]/R**2)); worstO = max(worstO, info[0] if info else -1); minF = min(minF, f)
                if not (zok and wp[0] <= 0 and ok and f >= -1e-12): nb += 1; print('BAD', R, a, b, zok, wp, ok, info, f)
        print(f'S1 R={R}: {len(allp)} pairs, bad {nb}; worst hP {worstP:.3g}, worst O(end)/R^4 {worstO:.3g}, min F screen {minF:.3g}', flush=True)

def run_S2(base, nR=80, seed=7):
    global NLOC, MAXIT
    NLOC, MAXIT = 6, 1500
    import time; T0 = time.time()
    recs = []
    for f in sorted(glob.glob(f'{base}/bands/*.jsonl')):
        for line in open(f):
            d = json.loads(line)
            if d.get('ok'): recs.append(d)
    uniq = {}
    for d in recs: uniq[(tuple(d['cert']['cell']), tuple(d['band']), json.dumps(d['cert'], sort_keys=True))] = d
    recs = list(uniq.values())
    rng = random.Random(seed)
    Rs = sorted(set(list(range(16, 41)) + [r for d in recs for r in d['band']] + [rng.randint(16, 2999) for _ in range(nR)]))
    Rs = [R for R in Rs if 16 <= R <= 2999]
    tot = 0; bad = 0; worstP = -1e9; worstO = -1e9; minF = 1e9
    for R in Rs:
        act = [d for d in recs if d['band'][0] <= R <= d['band'][1]]
        pts = {(R, R), (R, 2*R), (R, min(2*R, 3*R - 1)), (3*R - 1, 3*R - 1), (R + 1, R + 1), ((3*R - 1)//2, 3*R - 1)}
        for _ in range(4):
            a = rng.randint(R, 3*R - 1); b = rng.randint(a, min(2*a, 3*R - 1)); pts.add((a, b))
        # near the corner
        for _ in range(3):
            a = rng.randint(R, R + max(1, R//50)); b = rng.randint(a, a + max(1, R//50)); pts.add((a, b))
        for (a, b) in sorted(pts):
            if not (R <= a <= b <= min(2*a, 3*R - 1)): continue
            lam, mu = Fr(a, R), Fr(b, R)
            cov = [d for d in act if Fr(d['cert']['cell'][0]) <= lam <= Fr(d['cert']['cell'][1]) and Fr(d['cert']['cell'][2]) <= mu <= Fr(d['cert']['cell'][3])]
            if not cov: print('UNCOVERED', R, a, b); bad += 1; continue
            for d in cov[:2]:
                t = unscale(eval_band(d['cert'], R, a, b), R)
                zok = all(t[k] >= 0 for k in ('z0', 'zA', 'zB', 'zD')) and t['w'] <= 0
                wp = check_P(t, R, a, b); ok, info = check_O(t, R, a, b)
                f = check_F(t, R, a, b, n=3000)
                tot += 1
                worstP = max(worstP, float(wp[0]/R**2)); worstO = max(worstO, info[0] if info else -1); minF = min(minF, f)
                if not (zok and wp[0] <= 0 and ok and f >= -1e-12): bad += 1; print('BAD', R, a, b, d['cert']['cell'], d['band'], zok, float(wp[0]), ok, info, f, flush=True)
        print(f'  R={R} done; checks {tot}, bad {bad}, worst hP/R^2 {worstP:.3g}, minF {minF:.3g} [{time.time()-T0:.0f}s]', flush=True)
    print(f'S2: {len(Rs)} values of R, {tot} (pair, record) checks, bad {bad}; worst hP/R^2 {worstP:.3g}, worst O(end)/R^4 {worstO:.3g}, min F screen {minF:.3g}')

if __name__ == '__main__':
    base = HERE
    if sys.argv[1] == 'S1': run_S1(base)
    else: run_S2(base)
