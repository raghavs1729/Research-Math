"""Exchange-method box certificate: one fixed certificate valid for all (lam, mu) in a cell.
Fourier constraints on the largest domain (lam2, mu2); physical constraints on the union of physical
domains (sigma >= mu1 + 2 alpha, sigma >= lam1 + 2 beta, sigma <= lam2 + mu2 + 1); objective at a grid of
(lam, mu) in the cell (it is convex in N, so N in {N1, 230} suffices)."""
import numpy as np, sys
from scipy.optimize import linprog
from exch2 import fourier_f, phys_f
from param import rows_phys, rows_four, row_obj

def four_sample_box(l2, m2, n):
    s = np.random.rand(n)*(m2 + 1); x = np.random.rand(n)*l2; z = np.random.rand(n)*m2
    k = n//4; x2 = np.random.rand(k)*l2; z2 = np.random.rand(k)*m2
    pts = np.vstack([np.column_stack([s, x, z]),
                     np.column_stack([np.clip(m2 + 1 - x2, 0, None), x2, z2]), np.column_stack([np.clip(l2 + 1 - z2, 0, None), x2, z2]),
                     np.column_stack([np.random.rand(k)*(m2+1), np.full(k, l2), np.random.rand(k)*m2]),
                     np.column_stack([np.random.rand(k)*(m2+1), np.random.rand(k)*l2, np.full(k, m2)]),
                     np.column_stack([np.zeros(k), np.random.rand(k)*l2, np.random.rand(k)*m2])])
    ok = (pts[:,0] + pts[:,1] <= m2 + 1 + 1e-12) | (pts[:,0] + pts[:,2] <= l2 + 1 + 1e-12)
    return pts[ok]

def phys_sample_box(l1, m1, Smax, n):
    out = []
    al = np.random.rand(n); be = np.random.rand(n); lo = np.maximum(m1 + 2*al, l1 + 2*be); ok = lo <= Smax
    sg = lo + np.random.rand(n)*np.clip(Smax - lo, 0, None)
    out += [np.column_stack([sg, al, be, np.ones(n), np.ones(n)])[ok], np.column_stack([lo, al, be, np.ones(n), np.ones(n)])[ok]]
    al = np.random.rand(n); lo = m1 + 2*al; ok = lo <= Smax; sg = lo + np.random.rand(n)*np.clip(Smax - lo, 0, None)
    out += [np.column_stack([sg, al, 0*al, np.ones(n), 0*al])[ok], np.column_stack([lo, al, 0*al, np.ones(n), 0*al])[ok]]
    be = np.random.rand(n); lo = l1 + 2*be; ok = lo <= Smax; sg = lo + np.random.rand(n)*np.clip(Smax - lo, 0, None)
    out += [np.column_stack([sg, 0*be, be, 0*be, np.ones(n)])[ok], np.column_stack([lo, 0*be, be, 0*be, np.ones(n)])[ok]]
    sg = np.random.rand(n)*Smax; out.append(np.column_stack([sg, 0*sg, 0*sg, 0*sg, 0*sg]))
    return np.vstack(out)

def obj_points(l1, l2, m1, m2, k=4):
    pts = []
    for lam in np.linspace(l1, l2, k):
        for mu in np.linspace(m1, m2, k):
            if mu >= lam - 1e-12 and mu <= min(2*lam, 3.0) + 1e-12: pts.append((lam, mu))
    return pts

def certify_box(box, N1=15.75, iters=150, n=30000, tol=1e-7, bound=200.0, verbose=False):
    l1, l2, m1, m2 = box; Smax = l2 + m2 + 1
    np.random.seed(0)
    F = four_sample_box(l2, m2, 3000); P = phys_sample_box(l1, m1, Smax, 1500)
    OP = obj_points(*box)
    if not OP: return True, None, 0
    for it in range(iters):
        RF = rows_four(l2, m2, F); RP = rows_phys(l1, m1, P)
        RO = np.array([row_obj(lam, mu, NN) for lam, mu in OP for NN in (N1, 230.0)])
        A = np.vstack([np.column_stack([-RF, np.zeros(len(RF))]), np.column_stack([-RP, np.zeros(len(RP))]),
                       np.column_stack([RO, np.ones(len(RO))])])
        bounds = [(-bound, bound)]*3 + [(0, bound)]*3 + [(-bound, bound)]*10 + [(0, bound)] + [(None, 1.0)]
        bounds[9] = (-1, -1)
        c = np.zeros(18); c[-1] = -1.0
        res = linprog(c, A_ub=A, b_ub=np.zeros(len(A)), bounds=bounds, method='highs')
        if res.status != 0 or res.x[-1] <= 0: return False, None, it
        y = res.x[:17]
        Fs = four_sample_box(l2, m2, n); fv = rows_four(l2, m2, Fs) @ y
        Ps = phys_sample_box(l1, m1, Smax, n//4); pv = rows_phys(l1, m1, Ps) @ y
        bf = fv < -tol; bp = pv < -tol
        if verbose: print(f'  it{it} margin={res.x[-1]:.4f} minF={fv.min():.2e} minP={pv.min():.2e}', flush=True)
        if not bf.any() and not bp.any(): return True, y, it
        if bf.any():
            idx = np.argsort(fv)[:300]; F = np.vstack([F, np.vstack([Fs, Fs])[idx % len(Fs)] if False else rows_idx(Fs, fv, 300)])
        if bp.any(): P = np.vstack([P, Ps[np.argsort(pv)[:300]]])
    return False, None, iters

def rows_idx(Fs, fv, k):
    # the rows of rows_four are duplicated (w = +-sxz); map back to points
    n = len(Fs); idx = np.argsort(fv)[:k] % n
    return Fs[idx]

if __name__ == '__main__':
    box = tuple(map(float, sys.argv[1:5]))
    ok, y, it = certify_box(box, verbose=True)
    print('box', box, ok, it, np.round(y, 4) if y is not None else None)
