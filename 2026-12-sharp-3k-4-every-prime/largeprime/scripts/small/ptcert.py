import os as _os
ROOT = _os.path.normpath(_os.path.join(_os.path.dirname(_os.path.abspath(__file__)), '../..'))  # the folder largeprime/
"""Pointwise certificates for Extremal.adaptive_bound at exact finite sizes (a, b, R = r + 3).

For fixed integers R, a, b we look for a scaled certificate theta (s4 = -1) with
  (P) at every integer (sigma, alpha, beta) allowed by adaptive_bound's hP:  Phi <= physBound   [exact enumeration]
  (F) G(s, x, z) >= 0 on the scaled Fourier domain D = {x <= a/R, z <= b/R, s + x <= (b + r)/R or s + z <= (a + r)/R}
  (O) objective(a, b, r, p) < 0 at p = p_lo and p = p_hi  (convex in p since z0 >= 0)
Scaling (Lemma S of EFFECTIVE.md): Ps_L = R^2 Ps, Px_L = R^2 Px, Pz_L = R^2 Pz, quartic unchanged, w_L = R w,
y_L = R y, z_L = R^2 z.  All final checks are exact (Fractions); the LP (HiGHS) only proposes theta."""
import sys, os, math, itertools, time
import numpy as np
from fractions import Fraction as Fr
from scipy.optimize import linprog

VARS = ['ya', 'yb', 'yc', 'z0', 'zA', 'zB', 'zD', 'Ps', 'Px', 'Pz', 's2x2', 's2z2', 'x4', 'z4', 'x2z2', 'w']
IX = {k: i for i, k in enumerate(VARS)}
NV = len(VARS)
Q4K = ['s2x2', 's2z2', 'x4', 'z4', 'x2z2']

def p_range(a, b, R):
    r = R - 3
    plo = max(-(-63*R // 4), a + 2*b + r)     # 4p >= 63R and c >= b  (p = a + b + c + r)
    phi = 230*R - 1                            # p >= 230R is trio_lowDensity_unconditional
    return plo, phi

def phys_points(a, b, R):
    """all integer (sigma, alpha, beta, iS, iA, iB) allowed by hP of adaptive_bound"""
    r = R - 3; S = a + b + r; out = []
    for al in range(R + 1):
        for be in range(R + 1):
            if al == 0 and be == 0:
                out.append((0, 0, 0, 0, 0, 0))
                out += [(sg, 0, 0, 1, 0, 0) for sg in range(1, S + 1)]
                continue
            lo = 1
            if al > 0: lo = max(lo, b - 3 + 2*al)
            if be > 0: lo = max(lo, a - 3 + 2*be)
            out += [(sg, al, be, 1, int(al > 0), int(be > 0)) for sg in range(lo, S + 1)]
    return out

def phys_rows(pts, R):
    """rows A, rhs c with A theta <= c  <=>  Phi - bound <= 0 (scaled by 1/R^2)"""
    P = np.array(pts, dtype=float); sg, al, be = P[:, 0]/R, P[:, 1]/R, P[:, 2]/R
    iS, iA, iB = P[:, 3], P[:, 4], P[:, 5]
    A = np.zeros((len(pts), NV))
    A[:, IX['s2x2']] = sg*al; A[:, IX['s2z2']] = sg*be; A[:, IX['x4']] = al*al; A[:, IX['z4']] = be*be; A[:, IX['x2z2']] = al*be
    A[:, IX['ya']] = -al; A[:, IX['yb']] = -be; A[:, IX['yc']] = -sg; A[:, IX['z0']] = -1
    A[:, IX['zA']] = -(iS - 4*iA); A[:, IX['zB']] = -(iS - 4*iB); A[:, IX['zD']] = -(iS - 4*np.maximum(iA, iB))
    return A, sg*sg

def four_rows(S3):
    """rows with A theta <= c  <=>  G(s,x,z) >= 0  (G = ... - s^4 ...)"""
    s, x, z = S3[:, 0], S3[:, 1], S3[:, 2]; A = np.zeros((len(S3), NV))
    A[:, IX['Ps']] = -s*s; A[:, IX['Px']] = -x*x; A[:, IX['Pz']] = -z*z
    A[:, IX['s2x2']] = -s*s*x*x; A[:, IX['s2z2']] = -s*s*z*z; A[:, IX['x4']] = -x**4; A[:, IX['z4']] = -z**4
    A[:, IX['x2z2']] = -x*x*z*z; A[:, IX['w']] = -s*x*z
    return A, -s**4

def unscale(th, R):
    """scaled dict (floats or Fractions) -> unscaled AdaptiveCert dict"""
    u = dict(th); u['s4'] = th.get('s4', -1)
    for k in ('Ps', 'Px', 'Pz', 'z0', 'zA', 'zB', 'zD'): u[k] = th[k]*R*R
    for k in ('ya', 'yb', 'yc', 'w'): u[k] = th[k]*R
    return u

def objective_L(t, a, b, r, p):
    s = a + b + r
    phys = t['s4']*s**2 + t['s2x2']*s*a + t['s2z2']*s*b + t['x4']*a**2 + t['z4']*b**2 + t['x2z2']*a*b
    return (t['Ps']*(p*s - s**2) + t['Px']*(p*a - a**2) + t['Pz']*(p*b - b**2)
            + p*(phys + t['ya']*(a**2 - a) + t['yb']*(b**2 - b) + t['yc']*(s**2 - s) + t['z0']*(p - 1)
                 + (t['zA'] + t['zB'] + t['zD'])*(3*(b - a + r) + 3))
            - (t['s4']*s**4 + t['s2x2']*s**2*a**2 + t['s2z2']*s**2*b**2 + t['x4']*a**4 + t['z4']*b**4 + t['x2z2']*a**2*b**2)
            + t['w']*(p*a*b - a*b*s))

def obj_row(a, b, R, p):
    """objective_L / R^4 = row . theta + const"""
    r = R - 3; base = {k: 0.0 for k in VARS}; base['s4'] = 0.0
    const = objective_L(unscale(dict(base, s4=-1.0), R) | {'s4': -1.0}, a, b, r, p)
    row = np.zeros(NV)
    for k in VARS:
        e = dict(base); e[k] = 1.0; u = unscale(e, R); u['s4'] = 0.0
        row[IX[k]] = objective_L(u, a, b, r, p)
    return row/R**4, const/R**4

def domain_samples(lam, mu, rho, n, rng):
    """points of D(lam, mu, rho) incl. boundary pieces"""
    x = rng.random(n)*lam; z = rng.random(n)*mu
    k = n//5
    x[:k] = lam*(rng.random(k) < 0.5); z[k:2*k] = mu*(rng.random(k) < 0.5)
    smax = np.maximum(mu + rho - x, lam + rho - z)
    u = rng.random(n); u[2*k:3*k] = 1.0
    s = smax*u
    return np.column_stack([s, x, z])

def grid_min(th, lam, mu, rho, n=28):
    xs = np.linspace(0, lam, n); zs = np.linspace(0, mu, n); us = np.linspace(0, 1, 2*n)
    X, Z, U = np.meshgrid(xs, zs, us, indexing='ij'); X, Z, U = X.ravel(), Z.ravel(), U.ravel()
    S = np.maximum(mu + rho - X, lam + rho - Z)*U
    P = np.column_stack([S, X, Z]); A, c = four_rows(P)
    g = -(A @ th - c)    # G values
    return g, P

def solve_point(a, b, R, etaF=1e-4, etaP=1e-5, bound=300.0, iters=40, seed=0, extraF=None, verbose=False):
    rng = np.random.default_rng(seed); r = R - 3
    lam, mu, rho = a/R, b/R, (R - 3)/R
    plo, phi = p_range(a, b, R)
    pts = phys_points(a, b, R); AP, cP = phys_rows(pts, R)
    F = domain_samples(lam, mu, rho, 3000, rng)
    if extraF is not None: F = np.vstack([F, extraF])
    o1, c1 = obj_row(a, b, R, plo); o2, c2 = obj_row(a, b, R, phi)
    # objective normalisation: divide by N^2
    n1, n2 = (plo/R)**2, (phi/R)**2
    bounds = [(-bound, bound)]*NV
    for k in ('z0', 'zA', 'zB', 'zD', 'Ps', 'Px', 'Pz'): bounds[IX[k]] = (0, bound)
    bounds[IX['w']] = (-bound, 0)
    th = None; t = None
    for it in range(iters):
        AF, cF = four_rows(F); nrm = (F**2).sum(1)
        A_ub = np.vstack([np.hstack([AP, np.zeros((len(AP), 1))]),
                          np.hstack([AF, np.zeros((len(AF), 1))]),
                          np.hstack([o1/n1, [1.0]])[None, :], np.hstack([o2/n2, [1.0]])[None, :]])
        b_ub = np.concatenate([cP - etaP, cF - etaF*nrm, [-c1/n1], [-c2/n2]])
        cost = np.zeros(NV + 1); cost[-1] = -1
        res = linprog(cost, A_ub=A_ub, b_ub=b_ub, bounds=bounds + [(None, 1.0)], method='highs')
        if res.status != 0: return None, None, res.status
        th = res.x[:NV]; t = res.x[-1]
        g, P = grid_min(th, lam, mu, rho)
        nr = (P**2).sum(1); bad = g < 0.5*etaF*nr
        if verbose: print(f'  it {it}: t={t:.4g} min G-ratio={np.min(g - etaF*nr):.3g} nbad={bad.sum()}', flush=True)
        if not bad.any(): break
        worst = np.argsort(g - etaF*nr)[:60]
        F = np.vstack([F, P[worst]])
    return th, t, 0

# ---------------------------------------------------------------- exact verification
sys.path.insert(0, (ROOT + '/scripts/cover/exact'))
sys.path.insert(0, (ROOT + '/scripts/cover/lp'))
import vpc2

# fail fast in the exact Bernstein checks during the search (a failure only triggers another exchange round)
import mpoly as _mp
_cb0 = _mp.certify_box
def _cb(p, box, strict=True, maxdepth=18, maxboxes=4000, margin=Fr(0), keep=None, pt_ok=None):
    return _cb0(p, box, strict=strict, maxdepth=min(maxdepth, 18), maxboxes=min(maxboxes, 4000), margin=margin, keep=keep, pt_ok=pt_ok)
vpc2.certify_box = _cb
_qp0 = vpc2.qp_min_polytope
_qpmemo = {}
def _qpm(Q, c, c0, A, b):
    key = (tuple(map(tuple, Q)), tuple(c), c0, tuple(map(tuple, A)), tuple(b))
    if key not in _qpmemo:
        if len(_qpmemo) > 200000: _qpmemo.clear()
        _qpmemo[key] = _qp0(Q, c, c0, A, b)
    return _qpmemo[key]
vpc2.qp_min_polytope = _qpm
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import os as _os
import fastF

DEN = 2**30
def rationalise(th):
    q = {k: Fr(round(float(th[IX[k]])*DEN), DEN) for k in VARS}
    for k in ('z0', 'zA', 'zB', 'zD', 'Ps', 'Px', 'Pz'): q[k] = max(q[k], Fr(0))
    q['w'] = min(q['w'], Fr(0)); q['s4'] = Fr(-1)
    return q

class PtCert:
    """vpc2-compatible constant-coefficient certificate on the degenerate cell (lam, lam, mu, mu)"""
    def __init__(s, q, lam, mu, rho):
        s.cell = [lam, lam, mu, mu]; s.Q = {'s4': Fr(-1)}; s.Q.update({k: q[k] for k in Q4K})
        s.F = {k: (q[k], Fr(0)) for k in ('Ps', 'Px', 'Pz', 'w')}
        s.P = {k: (q[k], Fr(0), Fr(0)) for k in ('ya', 'yb', 'yc', 'z0', 'zA', 'zB', 'zD')}
        s.sig0 = Fr(1, 20); s.rho = rho
    def f(s, k, mu): a, b = s.F[k]; return a + b*mu
    def p(s, k, lam, mu): a, bl, bm = s.P[k]; return a + bl*lam + bm*mu

def phys_exact(q, a, b, R):
    """max over all allowed integer points of (Phi - bound), scaled by 1/R^2; must be <= 0.  Exact, closed form in
    sigma: for fixed (alpha, beta) the expression is concave in sigma (s4 = -1)."""
    r = R - 3; S = a + b + r; worst = None; arg = None
    s2x2, s2z2, x4, z4, x2z2 = (q[k] for k in Q4K)
    for al in range(R + 1):
        for be in range(R + 1):
            if al == 0 and be == 0:
                cands = [(0, 0)] + [(sg, 1) for sg in range(1, S + 1)] if S < 50 else None
                lo, hi, iS = 1, S, 1
            else:
                lo = 1
                if al > 0: lo = max(lo, b - 3 + 2*al)
                if be > 0: lo = max(lo, a - 3 + 2*be)
                hi, iS = S, 1
            iA, iB = int(al > 0), int(be > 0)
            # f(sg) = -sg^2/R^2 + c1*sg/R + c0  (scaled):  Phi~ - bound~
            A_, B_ = Fr(al, R), Fr(be, R)
            c1 = s2x2*A_ + s2z2*B_ - q['yc']
            c0 = (x4*A_*A_ + z4*B_*B_ + x2z2*A_*B_ - q['ya']*A_ - q['yb']*B_ - q['z0']
                  - q['zA']*(iS - 4*iA) - q['zB']*(iS - 4*iB) - q['zD']*(iS - 4*max(iA, iB)))
            pts = set()
            if lo <= hi:
                v = c1*R/2   # vertex in sigma units
                for sg in (lo, hi, math.floor(v), math.ceil(v)):
                    if lo <= sg <= hi: pts.add(sg)
            for sg in pts:
                val = -Fr(sg*sg, R*R) + c1*Fr(sg, R) + c0
                if worst is None or val > worst: worst, arg = val, (sg, al, be)
            if al == 0 and be == 0:     # sigma = 0: Phi = 0, bound = z0
                val = -q['z0']
                if val > worst: worst, arg = val, (0, 0, 0)
    return worst, arg

def verify_point(q, a, b, R, fourier=True):
    r = R - 3; lam, mu, rho = Fr(a, R), Fr(b, R), Fr(R - 3, R)
    plo, phi = p_range(a, b, R); u = unscale(q, R)
    o1 = objective_L(u, a, b, r, plo); o2 = objective_L(u, a, b, r, phi)
    pw, parg = phys_exact(q, a, b, R)
    rep = {'O_lo': o1/R**4, 'O_hi': o2/R**4, 'P_worst': pw, 'P_arg': parg,
           'O_ok': o1 < 0 and o2 < 0, 'P_ok': pw <= 0, 'sign_ok': all(q[k] >= 0 for k in ('z0', 'zA', 'zB', 'zD'))}
    if fourier:
        F = vpc2.check_F(PtCert(q, lam, mu, rho)); rep['F'] = F; rep['F_ok'] = bool(F.get('F_ok'))
    rep['ok'] = rep['O_ok'] and rep['P_ok'] and rep['sign_ok'] and (rep.get('F_ok', True))
    return rep

# ---------------------------------------------------------------- LP, version 2 (Theorem E style Fourier side)
from cc import four_samples
ETA = 1e-3; SIG0 = 0.05

def fmarg(F): return F[:, 0]**2 + ETA*(F[:, 1]**2 + F[:, 2]**2)

def inner_samples_pt(th, lam, mu, n, rng):
    x = rng.random(n)*lam; z = rng.random(n)*mu
    k = n//4; x[:k] = lam*(rng.random(k) < 0.5); z[k:2*k] = mu*(rng.random(k) < 0.5)
    Bv = th[IX['Ps']] + th[IX['s2x2']]*x**2 + th[IX['s2z2']]*z**2
    smax = np.sqrt(np.maximum(Bv/6 + SIG0**2, 0)); s = rng.random(n)*smax; s[:n//3] = smax[:n//3]
    return np.column_stack([s, x, z])

def lp2(a, b, R, F, AP, cP, kO=10.0, bound=500.0, tame=True):
    lam, mu, rho = a/R, b/R, (R - 3)/R
    plo, phi = p_range(a, b, R)
    rows, rhs = [], []
    AF, cF = four_rows(F); rows.append(np.hstack([AF, fmarg(F)[:, None]])); rhs.append(cF)
    rows.append(np.hstack([AP, np.ones((len(AP), 1))])); rhs.append(cP)
    for p in (plo, phi):
        o, c = obj_row(a, b, R, p); n = (p/R)**2
        rows.append(np.hstack([o/n, [kO]])[None, :]); rhs.append(np.array([-c/n]))
    for x in np.linspace(0, lam, 7):           # concavity threshold inside D
        for z in np.linspace(0, mu, 7):
            e = max(mu + rho - x, lam + rho - z); row = np.zeros(NV + 1)
            row[IX['Ps']] = 1; row[IX['s2x2']] = x*x; row[IX['s2z2']] = z*z
            rows.append(row[None, :]); rhs.append(np.array([6*e*e*0.98 - 6*SIG0**2]))
    A = np.vstack(rows); bb = np.concatenate(rhs)
    sc = np.maximum(np.abs(A).max(axis=1), 1e-12); A = A/sc[:, None]; bb = bb/sc
    bounds = [(-bound, bound)]*NV
    for k in ('zA', 'zB', 'zD', 'Ps'): bounds[IX[k]] = (0, bound)
    bounds[IX['Px']] = (1e-4, bound); bounds[IX['Pz']] = (1e-4, bound); bounds[IX['z0']] = (1e-7, bound)
    bounds[IX['w']] = (-bound, 0)
    bounds = bounds + [(None, 1.0)]
    cvec = np.zeros(NV + 1); cvec[-1] = -1
    res = linprog(cvec, A_ub=A, b_ub=bb, bounds=bounds, method='highs', options={'time_limit': 120.0})
    if res.status != 0 or res.x[-1] <= 0 or not tame: return res
    tstar = res.x[-1]; n = NV + 1
    A2 = np.hstack([A, np.zeros((A.shape[0], NV))])
    E = np.zeros((2*NV, n + NV))
    for j in range(NV):
        E[2*j, j] = 1; E[2*j, n + j] = -1; E[2*j + 1, j] = -1; E[2*j + 1, n + j] = -1
    A2 = np.vstack([A2, E]); b2 = np.concatenate([bb, np.zeros(2*NV)])
    bnd2 = bounds[:NV] + [(0.5*tstar, 1.0)] + [(0, None)]*NV
    c2 = np.zeros(n + NV); c2[n:] = 1.0
    res2 = linprog(c2, A_ub=A2, b_ub=b2, bounds=bnd2, method='highs', options={'time_limit': 120.0})
    if res2.status != 0: return res
    res2.x = res2.x[:n]; return res2

def witnesses_pt(F, lam, mu, rho):
    out = []
    for k, v in F.items():
        if not (isinstance(v, tuple) and v[0] is False): continue
        info = v[1] if len(v) > 1 else None
        if k == 'bdryB' and isinstance(info, tuple):
            for (x, zh, m) in boxpts(info[1]): out.append((mu + rho - x, x, mu*zh))
        elif k.startswith('bdryA') and isinstance(info, tuple):
            for (x, z) in boxpts(info[1]): out.append((lam + rho - z, x, z))
        elif k in ('inner_m1', 'inner_m2') and len(v) > 2 and v[2] is not None:
            S, X, Z = (float(t) for t in v[2]); out.append((np.sqrt(max(S, 0)), np.sqrt(max(X, 0)), np.sqrt(max(Z, 0))))
    return np.array(out) if out else None

def boxpts(bx):
    return [tuple(float((a if t == 0 else b)) for (a, b), t in zip(bx, ts)) for ts in itertools.product([0, 1], repeat=len(bx))] + \
           [tuple(float((a + b)/2) for (a, b) in bx)]

def certify_point(a, b, R, seed=0, rounds=6, inner_iters=40, verbose=False):
    """LP + exchange + exact verification.  Returns (ok, q, rep, t)."""
    rng = np.random.default_rng(seed); lam, mu, rho = a/R, b/R, (R - 3)/R
    AP, cP = phys_rows(phys_points(a, b, R), R)
    F = four_samples(lam, mu, 4000, rng, rho)
    rep = None; q = None; t = None
    for rd in range(rounds):
        for it in range(inner_iters):
            res = lp2(a, b, R, F, AP, cP)
            if res.status != 0: return False, None, {'stage': 'lp', 'status': res.status}, None
            th = res.x[:NV]; t = res.x[-1]
            if t <= 0: return False, None, {'stage': 'lp', 't': t}, t
            G = np.vstack([four_samples(lam, mu, 6000, rng, rho), inner_samples_pt(th, lam, mu, 3000, rng)])
            AF, cF = four_rows(G); fv = -(AF @ th - cF) - t/2*fmarg(G)
            if fv.min() >= 0: break
            F = np.vstack([F, G[np.argsort(fv)[:100]]])
        q = rationalise(th); rep = verify_point(q, a, b, R)
        if verbose: print(f'   round {rd}: t={t:.4g} ok={rep["ok"]} O={rep["O_ok"]} P={rep["P_ok"]} F={rep.get("F_ok")}', flush=True)
        if rep['ok']: return True, q, rep, t
        W = witnesses_pt(rep['F'], lam, mu, rho) if not rep.get('F_ok', True) else None
        if W is None: return False, q, rep, t
        W = W[(W[:, 0] >= 0)]
        F = np.vstack([F, W])
    return False, q, rep, t

# ---------------------------------------------------------------- groups: one certificate for a rectangle of (a, b) at fixed R
def phys_points_g(amin, bmin, Smax, R):
    """union over the group of the hP point sets: alpha>0 -> sigma >= bmin-3+2alpha, beta>0 -> sigma >= amin-3+2beta,
    sigma <= Smax = amax + bmax + r"""
    out = []
    for al in range(R + 1):
        for be in range(R + 1):
            if al == 0 and be == 0:
                out.append((0, 0, 0, 0, 0, 0)); out += [(sg, 0, 0, 1, 0, 0) for sg in range(1, Smax + 1)]; continue
            lo = 1
            if al > 0: lo = max(lo, bmin - 3 + 2*al)
            if be > 0: lo = max(lo, amin - 3 + 2*be)
            out += [(sg, al, be, 1, int(al > 0), int(be > 0)) for sg in range(lo, Smax + 1)]
    return out

def phys_exact_g(q, amin, bmin, Smax, R):
    worst = None; arg = None
    s2x2, s2z2, x4, z4, x2z2 = (q[k] for k in Q4K)
    for al in range(R + 1):
        for be in range(R + 1):
            lo = 1
            if al > 0: lo = max(lo, bmin - 3 + 2*al)
            if be > 0: lo = max(lo, amin - 3 + 2*be)
            iA, iB = int(al > 0), int(be > 0); A_, B_ = Fr(al, R), Fr(be, R)
            c1 = s2x2*A_ + s2z2*B_ - q['yc']
            c0 = (x4*A_*A_ + z4*B_*B_ + x2z2*A_*B_ - q['ya']*A_ - q['yb']*B_ - q['z0']
                  - q['zA']*(1 - 4*iA) - q['zB']*(1 - 4*iB) - q['zD']*(1 - 4*max(iA, iB)))
            if lo <= Smax:
                v = c1*R/2
                for sg in {lo, Smax, max(lo, min(Smax, math.floor(v))), max(lo, min(Smax, math.ceil(v)))}:
                    val = -Fr(sg*sg, R*R) + c1*Fr(sg, R) + c0
                    if worst is None or val > worst: worst, arg = val, (sg, al, be)
    val = -q['z0']                                  # sigma = alpha = beta = 0
    if val > worst: worst, arg = val, (0, 0, 0)
    return worst, arg

def verify_group(q, pts, R, fourier=True):
    r = R - 3; amax = max(a for a, b in pts); bmax = max(b for a, b in pts)
    amin = min(a for a, b in pts); bmin = min(b for a, b in pts); Smax = amax + bmax + r
    rep = {'sign_ok': all(q[k] >= 0 for k in ('z0', 'zA', 'zB', 'zD'))}
    pw, parg = phys_exact_g(q, amin, bmin, Smax, R); rep['P_worst'] = pw; rep['P_arg'] = parg; rep['P_ok'] = pw <= 0
    u = unscale(q, R); worstO = None
    for (a, b) in pts:
        plo, phi = p_range(a, b, R)
        for p in (plo, phi):
            o = objective_L(u, a, b, r, p)/R**4
            if worstO is None or o > worstO[0]: worstO = (o, a, b, p)
    rep['O_worst'] = worstO; rep['O_ok'] = worstO[0] < 0
    if fourier:
        F = fastF.check_F_fast(PtCert(q, Fr(amax, R), Fr(bmax, R), Fr(R - 3, R))); rep['F'] = F; rep['F_ok'] = bool(F.get('F_ok'))
    rep['ok'] = rep['sign_ok'] and rep['P_ok'] and rep['O_ok'] and rep.get('F_ok', True)
    return rep

def lp_group(pts, R, F, AP, cP, kO=10.0, bound=500.0, tame=True):
    amax = max(a for a, b in pts); bmax = max(b for a, b in pts)
    lam, mu, rho = amax/R, bmax/R, (R - 3)/R
    rows, rhs = [], []
    AF, cF = four_rows(F); rows.append(np.hstack([AF, fmarg(F)[:, None]])); rhs.append(cF)
    rows.append(np.hstack([AP, np.ones((len(AP), 1))])); rhs.append(cP)
    for (a, b) in pts:
        for p in p_range(a, b, R):
            o, c = obj_row(a, b, R, p); n = (p/R)**2
            rows.append(np.hstack([o/n, [kO]])[None, :]); rhs.append(np.array([-c/n]))
    for x in np.linspace(0, lam, 7):
        for z in np.linspace(0, mu, 7):
            e = max(mu + rho - x, lam + rho - z); row = np.zeros(NV + 1)
            row[IX['Ps']] = 1; row[IX['s2x2']] = x*x; row[IX['s2z2']] = z*z
            rows.append(row[None, :]); rhs.append(np.array([6*e*e*0.98 - 6*SIG0**2]))
    A = np.vstack(rows); bb = np.concatenate(rhs)
    sc = np.maximum(np.abs(A).max(axis=1), 1e-12); A = A/sc[:, None]; bb = bb/sc
    bounds = [(-bound, bound)]*NV
    for k in ('zA', 'zB', 'zD', 'Ps'): bounds[IX[k]] = (0, bound)
    bounds[IX['Px']] = (1e-4, bound); bounds[IX['Pz']] = (1e-4, bound); bounds[IX['z0']] = (1e-7, bound)
    bounds[IX['w']] = (-bound, 0); bounds = bounds + [(None, 1.0)]
    cvec = np.zeros(NV + 1); cvec[-1] = -1
    res = linprog(cvec, A_ub=A, b_ub=bb, bounds=bounds, method='highs', options={'time_limit': 120.0})
    if res.status != 0 or res.x[-1] <= 0 or not tame: return res
    tstar = res.x[-1]; n = NV + 1
    A2 = np.hstack([A, np.zeros((A.shape[0], NV))]); E = np.zeros((2*NV, n + NV))
    for j in range(NV):
        E[2*j, j] = 1; E[2*j, n + j] = -1; E[2*j + 1, j] = -1; E[2*j + 1, n + j] = -1
    A2 = np.vstack([A2, E]); b2 = np.concatenate([bb, np.zeros(2*NV)])
    bnd2 = bounds[:NV] + [(0.5*tstar, 1.0)] + [(0, None)]*NV; c2 = np.zeros(n + NV); c2[n:] = 1.0
    res2 = linprog(c2, A_ub=A2, b_ub=b2, bounds=bnd2, method='highs', options={'time_limit': 120.0})
    if res2.status != 0: return res
    res2.x = res2.x[:n]; return res2

TMIN = 1e-3
def certify_group(pts, R, seed=0, rounds=6, inner_iters=40, verbose=False):
    rng = np.random.default_rng(seed); r = R - 3
    amax = max(a for a, b in pts); bmax = max(b for a, b in pts)
    amin = min(a for a, b in pts); bmin = min(b for a, b in pts)
    lam, mu, rho = amax/R, bmax/R, (R - 3)/R
    AP, cP = phys_rows(phys_points_g(amin, bmin, amax + bmax + r, R), R)
    F = four_samples(lam, mu, 4000, rng, rho)
    rep = None; q = None; t = None
    for rd in range(rounds):
        for it in range(inner_iters):
            res = lp_group(pts, R, F, AP, cP)
            if res.status != 0: return False, None, {'stage': 'lp', 'status': res.status}, None
            th = res.x[:NV]; t = res.x[-1]
            if t <= 0: return False, None, {'stage': 'lp', 't': t}, t
            if len(pts) > 1 and t < TMIN: return False, None, {'stage': 'lp-small', 't': t}, t
            G = np.vstack([four_samples(lam, mu, 6000, rng, rho), inner_samples_pt(th, lam, mu, 3000, rng)])
            AF, cF = four_rows(G); fv = -(AF @ th - cF) - t/2*fmarg(G)
            if fv.min() >= 0: break
            F = np.vstack([F, G[np.argsort(fv)[:100]]])
        q = rationalise(th); rep = verify_group(q, pts, R)
        if verbose: print(f'   round {rd}: t={t:.4g} ok={rep["ok"]} O={rep["O_ok"]} P={rep["P_ok"]} F={rep.get("F_ok")}', flush=True)
        if rep['ok']: return True, q, rep, t
        W = witnesses_pt(rep['F'], lam, mu, rho) if not rep.get('F_ok', True) else None
        if W is None: return False, q, rep, t
        F = np.vstack([F, W[W[:, 0] >= 0]])
    return False, q, rep, t
