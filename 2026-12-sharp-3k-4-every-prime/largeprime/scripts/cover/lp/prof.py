"""Sensitivity of the threshold to the Fourier domain: Fourier constraints on D(Lam, M) (Lam >= lam, M >= mu),
physical constraints and objective at (lam, mu).  Leading order; exchange method as exch3."""
import numpy as np, sys
from scipy.optimize import linprog
from exch3 import fourier_f, phys_f, four_sample, phys_sample
from param import rows_phys, rows_four, row_obj

def certify(lam, mu, Lam, M, N, iters=120, n=30000, tol=1e-7, bound=200.0):
    np.random.seed(0)
    F = four_sample(Lam, M, 4000); P = phys_sample(lam, mu, 2000)
    for it in range(iters):
        RF = rows_four(Lam, M, F); RP = rows_phys(lam, mu, P)
        A = np.vstack([np.column_stack([-RF, np.zeros(len(RF))]), np.column_stack([-RP, np.zeros(len(RP))]),
                       np.concatenate([row_obj(lam, mu, N), [1.0]])[None, :], np.concatenate([row_obj(lam, mu, 230.0), [1.0]])[None, :]])
        bounds = [(-bound, bound)]*3 + [(0, bound)]*3 + [(0, bound)]*3 + [(-bound, bound)]*7 + [(0, bound)] + [(None, 1.0)]
        bounds[9] = (-1, -1)
        c = np.zeros(18); c[-1] = -1.0
        res = linprog(c, A_ub=A, b_ub=np.zeros(len(A)), bounds=bounds, method='highs')
        if res.status != 0 or res.x[-1] <= 0: return False, None
        y = res.x[:17]
        Fs = four_sample(Lam, M, n); fv = fourier_f(y, Fs)
        Ps = phys_sample(lam, mu, n//4); pv = phys_f(y, Ps[:, :3], Ps[:,3], Ps[:,4], (Ps[:,0] > 0)*1.0)
        bf, bp = fv < -tol, pv < -tol
        if not bf.any() and not bp.any(): return True, y
        if bf.any(): F = np.vstack([F, Fs[bf][np.argsort(fv[bf])[:400]]])
        if bp.any(): P = np.vstack([P, Ps[bp][np.argsort(pv[bp])[:400]]])
    return False, None

def threshold(lam, mu, Lam, M, lo=12.0, hi=17.5, tol=0.01):
    ok, _ = certify(lam, mu, Lam, M, hi)
    if not ok: return float('inf')
    while hi - lo > tol:
        mid = (lo + hi)/2
        if certify(lam, mu, Lam, M, mid)[0]: hi = mid
        else: lo = mid
    return hi

if __name__ == '__main__':
    lam, mu = float(sys.argv[1]), float(sys.argv[2])
    for h in map(float, sys.argv[3:]):
        print(f'({lam},{mu}) Fourier domain D({lam+h:.4f},{mu+h:.4f}): N* = {threshold(lam, mu, lam + h, mu + h):.3f}', flush=True)
