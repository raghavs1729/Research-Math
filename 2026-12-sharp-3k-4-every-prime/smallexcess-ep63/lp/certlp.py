"""Pass 2: verification-ready certificates at fixed sizes (r, a, b).

Same LP as fixlp.certify, with strict margins so that rounding to rationals and exact
verification succeed:
  Fourier:   G'(s,x,z) >= eta * (s^2 + x^2 z^2 + x^4 + z^4)   (scaled coordinates)
  physical:  (physBound - phys)/R^2 >= etaP                   (all points of hP)
  x4, z4, x2z2, Px, Pz, Ps >= 0 (used by the origin lemma of the exact checker)
  objective(p1)/R^4 <= -t, objective(p2)/R^4 <= -t, maximise t (capped at tcap).
Output: theta' (scaled) rounded to multiples of 2^-24 (s4 = -1 exactly)."""
import numpy as np
from fractions import Fraction as Fr
from scipy.optimize import linprog
from fixlp import (NAMES, IDX, scl, linrow, objective, phys_rows, four_rows, grid_min, refine,
                   init_four, G)


def margin(P):
    s, x, z = P.T
    return s**2 + x**2*z**2 + x**4 + z**4


def certify2(r, a, b, p1, p2, eta=1e-2, etaP=1e-2, tcap=1.0, iters=80, bound=1e3, PR=None,
             verbose=False, extra=None):
    R = r + 3; lam, mu, rho = a/R, b/R, r/R; Sc = scl(R)
    if PR is None: PR = phys_rows(r, a, b)
    F = init_four(lam, mu, rho)
    if extra is not None and len(extra): F = np.vstack([F, np.array(extra)])
    RO = np.array([linrow(lambda t: objective(t, a, b, r, p)) * Sc / R**4 for p in (p1, p2)])
    worst = None
    for it in range(iters):
        RF = four_rows(F); nF, nP = len(RF), len(PR)
        A = np.vstack([np.column_stack([-RF, np.zeros(nF)]), np.column_stack([-PR, np.zeros(nP)]),
                       np.column_stack([RO, np.ones(2)])])
        bub = np.concatenate([-eta*np.tile(margin(F), 2), -etaP*np.ones(nP), np.zeros(2)])
        bounds = [(-bound, bound)]*17 + [(None, tcap)]
        for n in ('z0', 'zA', 'zB', 'zD', 'Ps', 'Px', 'Pz', 'x4', 'z4', 'x2z2'):
            bounds[IDX[n]] = (0, bound)
        bounds[IDX['s4']] = (-1, -1)
        c = np.zeros(18); c[-1] = -1.0
        res = linprog(c, A_ub=A, b_ub=bub, bounds=bounds, method='highs')
        if res.status != 0:
            return dict(ok=False, status=int(res.status), it=it)
        th = res.x[:17]; tm = res.x[-1]
        # search for violations of G >= eta*margin (shifted function)
        thm = th.copy()
        Gm = lambda s, x, z: G(th, s, x, z) - eta*(s**2 + x**2*z**2 + x**4 + z**4)
        vals, pts = grid_min_f(Gm, lam, mu, rho)
        ref = refine_f(Gm, lam, mu, rho, pts[:12])
        worst = min(list(vals) + [q[3] for q in ref])
        if verbose: print(f'  it{it} t={tm:.5f} min(G-eta M)={worst:.2e} nF={len(F)}', flush=True)
        if worst >= -1e-9 or tm <= 0:
            return dict(ok=bool(tm > 0 and worst >= -1e-9), t=float(tm), theta=th.tolist(), it=it,
                        minGm=float(worst))
        newp = [q[:3] for q in ref if q[3] < -1e-9] + [tuple(p) for v, p in zip(vals, pts) if v < -1e-9]
        F = np.vstack([F, np.array(newp)])
    return dict(ok=False, t=float(tm), theta=th.tolist(), it=iters, minGm=float(worst), note='iter cap')


def grid_min_f(f, lam, mu, rho, n=72, keep=60):
    u = np.linspace(0, 1, n); x = np.linspace(0, lam, n); z = np.linspace(0, mu, n)
    U, X, Z = np.meshgrid(u, x, z, indexing='ij')
    S = U*np.maximum(mu + rho - X, lam + rho - Z)
    V = f(S, X, Z)
    flat = np.argsort(V, axis=None)[:keep]
    return V.ravel()[flat], np.column_stack([S.ravel()[flat], X.ravel()[flat], Z.ravel()[flat]])


def refine_f(f, lam, mu, rho, pts):
    from scipy.optimize import minimize
    out = []
    for (s, x, z) in pts:
        sm = max(mu + rho - x, lam + rho - z); u0 = s/sm if sm > 0 else 0
        g = lambda v: f(v[0]*max(mu + rho - v[1], lam + rho - v[2]), v[1], v[2])
        res = minimize(g, [u0, x, z], bounds=[(0, 1), (0, lam), (0, mu)], method='L-BFGS-B')
        uu, xx, zz = res.x
        out.append((uu*max(mu + rho - xx, lam + rho - zz), xx, zz, float(res.fun)))
    return out


def to_rational(th, k=24):
    q = [Fr(round(v * 2**k), 2**k) for v in th]
    q[IDX['s4']] = Fr(-1)
    for n in ('z0', 'zA', 'zB', 'zD', 'Ps', 'Px', 'Pz', 'x4', 'z4', 'x2z2'):
        if q[IDX[n]] < 0: q[IDX[n]] = Fr(0)
    return q


def unscale(q, R):
    S = [R, R, R, R*R, R*R, R*R, R*R, R*R, R*R, R*R, 1, 1, 1, 1, 1, 1, R]
    return [Fr(v) * s for v, s in zip(q, S)]
