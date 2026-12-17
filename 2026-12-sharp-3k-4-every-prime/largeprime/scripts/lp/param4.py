"""Parametric certificate (each multiplier a polynomial of degree d in (lam, mu)), exchange method.
Each (lam, mu) uses its own exact leading-order domains.  Only the worst violators are added."""
import numpy as np, sys
from scipy.optimize import linprog
from exch3 import four_sample, phys_sample
from param import rows_phys, rows_four, row_obj
CELL = [0.0, 1.0, 0.0, 1.0]
def monos(lam, mu, d):
    u = (lam - CELL[0]) / CELL[1]; v = (mu - CELL[2]) / CELL[3]
    return np.array([u**i * v**j for i in range(d+1) for j in range(d+1-i)])
NY = 17
def build_rows(R, lam, mu, d): return np.kron(R, monos(lam, mu, d)[None, :])

def solve(samples, objpts, d, N, bound=300.0):
    nm = len(monos(1.0, 1.0, d)); nv = NY*nm
    blocks = []
    for (lam, mu, P, F) in samples:
        if len(P): blocks.append(-build_rows(rows_phys(lam, mu, P), lam, mu, d))
        if len(F): blocks.append(-build_rows(rows_four(lam, mu, F), lam, mu, d))
    A = np.vstack(blocks); A = np.column_stack([A, np.zeros(len(A))])
    extra = []
    for (lam, mu) in objpts:
        for NN in (N, 230.0):
            extra.append(np.concatenate([build_rows(row_obj(lam, mu, NN)[None, :], lam, mu, d)[0], [1.0]]))
        for j in (3, 4, 5, 16, 6, 7, 8):   # z multipliers and Ps, Px, Pz >= 0
            r = np.zeros(nv + 1); r[j*nm:(j+1)*nm] = -monos(lam, mu, d); extra.append(r)
    A = np.vstack([A, np.array(extra)])
    bounds = [(-bound, bound)]*nv + [(None, 1.0)]
    for jj in (6, 7, 8):   # Ps, Px, Pz >= 0 (at the sample points; enforced via rows below)
        pass
    j = 9; bounds[j*nm] = (-1, -1)
    for k in range(1, nm): bounds[j*nm + k] = (0, 0)
    c = np.zeros(nv + 1); c[-1] = -1.0
    return linprog(c, A_ub=A, b_ub=np.zeros(len(A)), bounds=bounds, method='highs-ipm', options={'time_limit': 600}), nm

def run(l1, l2, dm1, dm2, d, N=15.75, iters=200, verbose=True, seed=0):
    rng = np.random.default_rng(seed); np.random.seed(seed)
    CELL[:] = [(l1 + l2)/2, max((l2 - l1)/2, 1e-9), (l1 + l2)/2 + (dm1 + dm2)/2, max((l2 - l1)/2 + (dm2 - dm1)/2, 1e-9)]
    grid = [(l, l + dm) for l in np.linspace(l1, l2, 4) for dm in np.linspace(dm1, dm2, 4) if l + dm <= min(2*l, 3.0)]
    samples = [(lam, mu, phys_sample(lam, mu, 25), four_sample(lam, mu, 80)) for lam, mu in grid]
    objpts = list(grid)
    for it in range(iters):
        res, nm = solve(samples, objpts, d, N)
        if res.status != 0 or res.x[-1] <= 1e-9:
            if verbose: print(f'  FAIL at it{it} status={res.status}', flush=True)
            return False, None
        C = res.x[:NY*nm].reshape(NY, nm); added = 0; worst = 0.0
        test = grid + [(l, l + dm) for l, dm in zip(l1 + rng.random(12)*(l2 - l1), dm1 + rng.random(12)*(dm2 - dm1))]
        for lam, mu in test:
            if mu > min(2*lam, 3.0): continue
            y = C @ monos(lam, mu, d)
            Fs = four_sample(lam, mu, 8000); Ps = phys_sample(lam, mu, 2000)
            fv = rows_four(lam, mu, Fs) @ y; pv = rows_phys(lam, mu, Ps) @ y
            ob = max(row_obj(lam, mu, NN) @ y for NN in (N, 230.0)); zmin = min(y[j] for j in (3, 4, 5, 16, 6, 7, 8))
            worst = min(worst, fv.min(), pv.min())
            newF = Fs[np.argsort(fv)[:40] % len(Fs)] if fv.min() < -1e-7 else Fs[:0]
            newP = Ps[np.argsort(pv)[:40]] if pv.min() < -1e-7 else Ps[:0]
            if len(newF) or len(newP):
                samples.append((lam, mu, newP, newF)); added += 1
            if ob > -1e-9 or zmin < -1e-9:
                objpts.append((lam, mu)); added += 1
        if verbose: print(f'  it{it} margin={res.x[-1]:.4f} worst={worst:.2e} added={added} rows~{sum(len(a[2])+2*len(a[3]) for a in samples)}', flush=True)
        if added == 0: return True, C
    return False, None

if __name__ == '__main__':
    l1, l2, dm1, dm2, d = float(sys.argv[1]), float(sys.argv[2]), float(sys.argv[3]), float(sys.argv[4]), int(sys.argv[5])
    ok, C = run(l1, l2, dm1, dm2, d)
    print('cell lam', (l1, l2), 'mu-lam', (dm1, dm2), 'degree', d, '->', ok, flush=True)
