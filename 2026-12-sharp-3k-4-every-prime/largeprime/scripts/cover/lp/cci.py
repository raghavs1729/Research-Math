"""Bilinear-interpolated cell certificate: corner certificates th_c (c = 00, 10, 01, 11), each satisfying (F) on
D(l2, m2) and (P) on the cell's union physical domain; theta(lam, mu) = sum_c phi_c(lam, mu) th_c (bilinear hats),
objective (exact finite R) at sampled (lam, mu, delta)."""
import numpy as np
from scipy.optimize import linprog
from cc import rows_four, rows_phys, obj_row, four_samples, phys_samples, cell_points
from physqp import phys_minimisers

def hats(cell, lam, mu):
    l1, l2, m1, m2 = cell
    u = (lam - l1)/(l2 - l1) if l2 > l1 else 0.5; v = (mu - m1)/(m2 - m1) if m2 > m1 else 0.5
    return np.array([(1-u)*(1-v), u*(1-v), (1-u)*v, u*v])

def certify_icell(cell, N1=15.75, d0=1/3000, etaF=1e-3, etaP=1e-3, iters=150, n=20000, bound=500.0, seed=0, verbose=False, k=7):
    l1, l2, m1, m2 = cell; rng = np.random.default_rng(seed)
    L, M, Smax, la, lb = l2, m2, l2 + m2 + 1, m1 - 3*d0, l1 - 3*d0
    F = four_samples(L, M, 3000, rng); Pc = [phys_samples(la, lb, Smax, 600, rng) for _ in range(4)]
    OP = cell_points(cell, k)
    nv = 4*17
    for it in range(iters):
        blocks, rhs = [], []
        RF = rows_four(F); bF = etaF*np.concatenate([F[:,0]**2]*2)
        for c in range(4):
            Z = np.zeros((len(RF), nv + 1)); Z[:, 17*c:17*c+17] = -RF; blocks.append(Z); rhs.append(-bF)
            RP = rows_phys(Pc[c]); Z = np.zeros((len(RP), nv + 1)); Z[:, 17*c:17*c+17] = -RP; blocks.append(Z); rhs.append(-etaP*np.ones(len(RP)))
        RO = []
        for (lam, mu) in OP:
            h = hats(cell, lam, mu)
            for d in (0.0, d0/2, d0):
                for NN in (N1, 230.0):
                    r = obj_row(lam, mu, d, NN); RO.append(np.concatenate([np.kron(h, r), [1.0]]))
        blocks.append(np.array(RO)); rhs.append(np.zeros(len(RO)))
        A = np.vstack(blocks); b = np.concatenate(rhs)
        bounds = []
        for c in range(4):
            bb = [(-bound, bound)]*3 + [(0, bound)]*3 + [(0, bound)]*3 + [(-bound, bound)]*7 + [(0, bound)]; bb[9] = (-1, -1); bounds += bb
        bounds += [(None, 1.0)]
        cvec = np.zeros(nv + 1); cvec[-1] = -1.0
        res = linprog(cvec, A_ub=A, b_ub=b, bounds=bounds, method='highs')
        if res.status != 0 or res.x[-1] <= 1e-9: return False, None, (res.x[-1] if res.status == 0 else None)
        Y = res.x[:nv].reshape(4, 17); bad = False
        Fs = four_samples(L, M, n, rng); addF = []
        for c in range(4):
            fv = rows_four(Fs) @ Y[c] - etaF*np.concatenate([Fs[:,0]**2]*2)
            if (fv < -1e-9).any(): bad = True; addF.append(Fs[np.argsort(fv)[:150] % len(Fs)])
            Ps = np.vstack([phys_samples(la, lb, Smax, n//8, rng), phys_minimisers(Y[c], la, lb, Smax)])
            pv = rows_phys(Ps) @ Y[c] - etaP
            if (pv < -1e-9).any(): bad = True; Pc[c] = np.vstack([Pc[c], Ps[np.argsort(pv)[:200]]])
        if addF: F = np.vstack([F] + addF)
        if verbose: print(f'  it{it} margin={res.x[-1]:.4g}', flush=True)
        if not bad: return True, Y, res.x[-1]
    return False, None, None

if __name__ == '__main__':
    import sys, time
    from multiprocessing import Pool
    cells = [(1.0, 1.01, 1.2, 1.4), (1.0, 1.01, 1.2, 1.25), (1.0, 1.01, 1.03, 1.1), (1.0, 1.01, 1.6, 2.0), (1.03, 1.1, 1.2, 1.4), (1.0, 1.01, 1.01, 1.03)]
    def job(c):
        t0 = time.time(); ok, Y, m = certify_icell(c); return c, ok, m, time.time() - t0
    with Pool(2) as pool:
        for c, ok, m, dt in pool.imap(job, cells): print('interp', c, ok, None if m is None else round(m, 4), f'{dt:.0f}s', flush=True)
