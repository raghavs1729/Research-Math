"""Uniform-margin version of the constant-coefficient cell LP: maximise t subject to
Fourier >= t s^2 (on D(L, M)), physical >= t (union domain), objective <= -kO t; t <= 1."""
import numpy as np
from scipy.optimize import linprog
from cc import rows_four, rows_phys, obj_row, four_samples, phys_samples, cell_points
from physqp import phys_minimisers

def solve(F, P, RO, kO, bound):
    RF = rows_four(F); RP = rows_phys(P); s2 = np.concatenate([F[:,0]**2]*2)
    A = np.vstack([np.column_stack([-RF, s2]), np.column_stack([-RP, np.ones(len(RP))]), np.column_stack([RO, kO*np.ones(len(RO))])])
    bounds = [(-bound, bound)]*3 + [(0, bound)]*6 + [(-bound, bound)]*7 + [(0, bound)] + [(None, 1.0)]; bounds[9] = (-1, -1)
    c = np.zeros(18); c[-1] = -1
    return linprog(c, A_ub=A, b_ub=np.zeros(len(A)), bounds=bounds, method='highs')

def certify(L, M, la, lb, Smax, OP, d0=1/3000, N1=15.75, kO=10.0, iters=60, n=20000, bound=500.0, seed=0, tol=1e-9, verbose=False):
    rng = np.random.default_rng(seed)
    F = four_samples(L, M, 3000, rng); P = phys_samples(la, lb, Smax, 600, rng)
    RO = np.array([obj_row(l, m, d, NN) for (l, m) in OP for d in (0.0, d0/2, d0) for NN in (N1, 230.0)])
    t = None
    for it in range(iters):
        res = solve(F, P, RO, kO, bound)
        if res.status != 0: return False, None, None
        y = res.x[:17]; t = res.x[-1]
        if t <= 0: return False, y, t
        Fs = four_samples(L, M, n, rng); fv = rows_four(Fs) @ y - t*np.concatenate([Fs[:,0]**2]*2)
        Ps = np.vstack([phys_samples(la, lb, Smax, n//4, rng), phys_minimisers(y, la, lb, Smax)]); pv = rows_phys(Ps) @ y - t
        if verbose: print(f'  it{it} t={t:.4g} minF={fv.min():.2e} minP={pv.min():.2e}', flush=True)
        # accept if the violations are tiny relative to t (keep half the margin)
        if fv.min() >= -t/2*1e-3 and pv.min() >= -t/2:
            return True, y, t
        if fv.min() < 0: F = np.vstack([F, Fs[np.argsort(fv)[:300] % len(Fs)]])
        if pv.min() < 0: P = np.vstack([P, Ps[np.argsort(pv)[:300]]])
    return False, y, t

def certify_cell(cell, d0=1/3000, **kw):
    l1, l2, m1, m2 = cell
    return certify(l2, m2, m1 - 3*d0, l1 - 3*d0, l2 + m2 + 1, cell_points(cell), d0=d0, **kw)
