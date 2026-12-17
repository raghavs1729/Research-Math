"""Adaptive Fourier certificate at FIXED integer sizes (r, a, b), floating-point LP.

Interface: the hypotheses hF, hP and the conclusion `objective >= 0` of
`Extremal.adaptive_bound` (lean/LowDensity/LargePrime/Adaptive.lean, on
the large-prime branch).  The formulas fourier / phys / physBound / objective below are literal
transcriptions of that file.  A size (r, a, b) is CERTIFIED (numerically) on the window
p in [p1, p2] if we find theta with z0, zA, zB, zD >= 0, hP (finite, exact list of integer points),
hF (sampled + local search), and objective(p1) < 0, objective(p2) < 0.  The objective is convex in
p (p^2 coefficient z0 >= 0), so this excludes every p in [p1, p2].

Variables are scaled for conditioning: theta_L = SCL * theta', SCL = (R,R,R,R^2,R^2,R^2,R^2,
R^2,R^2,R^2,1,1,1,1,1,1,R).  s4 is fixed to -1.
"""
import numpy as np, sys, json
from scipy.optimize import linprog, minimize

NAMES = ['ya', 'yb', 'yc', 'z0', 'zA', 'zB', 'zD', 'Ps', 'Px', 'Pz', 's4', 's2x2', 's2z2', 'x4', 'z4',
         'x2z2', 'w']
IDX = {n: i for i, n in enumerate(NAMES)}


def scl(R):
    return np.array([R, R, R, R*R, R*R, R*R, R*R, R*R, R*R, R*R, 1, 1, 1, 1, 1, 1, R], dtype=float)


# ---- literal Lean formulas (theta is a dict or array in NAMES order, unscaled) ----
def fourier(t, s, x, z, w):
    return (t[7]*s**2 + t[8]*x**2 + t[9]*z**2 + t[10]*s**4 + t[11]*s**2*x**2 + t[12]*s**2*z**2
            + t[13]*x**4 + t[14]*z**4 + t[15]*x**2*z**2 + t[16]*w)


def phys(t, sg, al, be):
    return (t[10]*sg**2 + t[11]*sg*al + t[12]*sg*be + t[13]*al**2 + t[14]*be**2 + t[15]*al*be)


def physBound(t, sg, al, be, iS, iA, iB):
    return (t[0]*al + t[1]*be + t[2]*sg + t[3] + t[4]*(iS - 4*iA) + t[5]*(iS - 4*iB)
            + t[6]*(iS - 4*max(iA, iB)))


def objective(t, a, b, r, p):
    s = a + b + r
    return (t[7]*(p*s - s**2) + t[8]*(p*a - a**2) + t[9]*(p*b - b**2)
            + p*(phys(t, s, a, b) + t[0]*(a**2 - a) + t[1]*(b**2 - b) + t[2]*(s**2 - s) + t[3]*(p - 1)
                 + (t[4] + t[5] + t[6])*(3*(b - a + r) + 3))
            - (t[10]*s**4 + t[11]*s**2*a**2 + t[12]*s**2*b**2 + t[13]*a**4 + t[14]*b**4
               + t[15]*a**2*b**2)
            + t[16]*(p*a*b - a*b*s))


def linrow(f):
    """row vector of a function linear-homogeneous in theta (17 unit evaluations)."""
    return np.array([f(np.eye(17)[i]) for i in range(17)])


# ---- the finite physical point set of hP ----
def phys_points(r, a, b):
    R = r + 3; s = a + b + r; pts = []
    for al in range(R + 1):
        for be in range(R + 1):
            for sg in range(s + 1):
                if al > 0 and sg < b - 3 + 2*al: continue
                if be > 0 and sg < a - 3 + 2*be: continue
                if sg == 0 and (al > 0 or be > 0): continue
                pts.append((sg, al, be))
    return pts


def phys_rows(r, a, b):
    R = r + 3; S = scl(R); rows = []
    for (sg, al, be) in phys_points(r, a, b):
        iS, iA, iB = int(sg > 0), int(al > 0), int(be > 0)
        f = lambda t: physBound(t, sg, al, be, iS, iA, iB) - phys(t, sg, al, be)
        rows.append(linrow(f) * S / R**2)
    return np.array(rows)


# ---- Fourier side, scaled coordinates (s', x', z') = (s, x, z)/R ----
def four_rows(P):
    s, x, z = P.T; n = len(s); out = []
    for sg in (1.0, -1.0):
        out.append(np.column_stack([np.zeros((n, 7)), s**2, x**2, z**2, s**4, s**2*x**2, s**2*z**2,
                                    x**4, z**4, x**2*z**2, sg*s*x*z]))
    return np.vstack(out)


def smax(x, z, lam, mu, rho):
    return np.maximum(mu + rho - x, lam + rho - z)


def G(th, s, x, z):
    """min over |w| <= sxz of the scaled Fourier form; th = scaled theta'."""
    return (th[7]*s**2 + th[8]*x**2 + th[9]*z**2 + th[10]*s**4 + th[11]*s**2*x**2
            + th[12]*s**2*z**2 + th[13]*x**4 + th[14]*z**4 + th[15]*x**2*z**2 - abs(th[16])*s*x*z)


def grid_min(th, lam, mu, rho, n=72, keep=60):
    u = np.linspace(0, 1, n); x = np.linspace(0, lam, n); z = np.linspace(0, mu, n)
    U, X, Z = np.meshgrid(u, x, z, indexing='ij')
    Sm = smax(X, Z, lam, mu, rho); S = U*Sm
    V = G(th, S, X, Z)
    flat = np.argsort(V, axis=None)[:keep]
    pts = np.column_stack([S.ravel()[flat], X.ravel()[flat], Z.ravel()[flat]])
    return V.ravel()[flat], pts


def refine(th, lam, mu, rho, pts):
    out = []
    for (s, x, z) in pts:
        sm = max(mu + rho - x, lam + rho - z); u0 = s/sm if sm > 0 else 0
        f = lambda v: G(th, v[0]*max(mu + rho - v[1], lam + rho - v[2]), v[1], v[2])
        res = minimize(f, [u0, x, z], bounds=[(0, 1), (0, lam), (0, mu)], method='L-BFGS-B')
        uu, xx, zz = res.x
        out.append((uu*max(mu + rho - xx, lam + rho - zz), xx, zz, res.fun))
    return out


def init_four(lam, mu, rho, n=24):
    u = np.linspace(0, 1, n); x = np.linspace(0, lam, n); z = np.linspace(0, mu, n)
    U, X, Z = np.meshgrid(u, x, z, indexing='ij')
    S = U*smax(X, Z, lam, mu, rho)
    return np.column_stack([S.ravel(), X.ravel(), Z.ravel()])


def certify(r, a, b, p1, p2, iters=60, tolF=1e-9, bound=1e3, eta=0.0, verbose=False, PR=None):
    R = r + 3; lam, mu, rho = a/R, b/R, r/R; Sc = scl(R)
    if PR is None: PR = phys_rows(r, a, b)
    F = init_four(lam, mu, rho)
    RO = np.array([linrow(lambda t: objective(t, a, b, r, p)) * Sc / R**4 for p in (p1, p2)])
    for it in range(iters):
        RF = four_rows(F)
        # constraints  -RF th <= -eta*|pt|^2 ;  -PR th <= 0 ;  RO th + t <= 0
        nF, nP = len(RF), len(PR)
        A = np.vstack([np.column_stack([-RF, np.zeros(nF)]), np.column_stack([-PR, np.zeros(nP)]),
                       np.column_stack([RO, np.ones(2)])])
        rhsF = -eta*np.tile((F**2).sum(1), 2)
        bub = np.concatenate([rhsF, np.zeros(nP), np.zeros(2)])
        bounds = [(-bound, bound)]*17 + [(None, 10.0)]
        for n in ('z0', 'zA', 'zB', 'zD', 'Ps', 'Px', 'Pz'): bounds[IDX[n]] = (0, bound)
        bounds[IDX['s4']] = (-1, -1)
        c = np.zeros(18); c[-1] = -1.0
        res = linprog(c, A_ub=A, b_ub=bub, bounds=bounds, method='highs')
        if res.status != 0:
            return dict(ok=False, status=res.status, it=it)
        th = res.x[:17]; tm = res.x[-1]
        vals, pts = grid_min(th, lam, mu, rho)
        ref = refine(th, lam, mu, rho, pts[:12])
        worst = min([v for v in vals] + [q[3] for q in ref])
        if verbose: print(f'  it{it} t={tm:.5f} minG={worst:.2e} nF={len(F)}', flush=True)
        if worst >= -tolF:
            return dict(ok=bool(tm > 0), t=tm, theta=th.tolist(), it=it, minG=worst)
        newp = [q[:3] for q in ref if q[3] < -tolF] + [tuple(p) for v, p in zip(vals, pts) if v < -tolF]
        F = np.vstack([F, np.array(newp)])
    return dict(ok=False, t=tm, theta=th.tolist(), it=iters, minG=worst, note='iter cap')


if __name__ == '__main__':
    r, a, b = map(int, sys.argv[1:4]); R = r + 3
    p1 = 63*R/4 if len(sys.argv) < 5 else float(sys.argv[4])
    p2 = 230*R if len(sys.argv) < 6 else float(sys.argv[5])
    out = certify(r, a, b, p1, p2, verbose=True)
    print(json.dumps({k: v for k, v in out.items() if k != 'theta'}))
    if 'theta' in out: print(dict(zip(NAMES, np.round(out['theta'], 5))))
