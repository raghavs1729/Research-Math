"""Parametric cell certificate with exact domains, structured for low-dimensional exact verification:
  quartic part Q4 constant; Ps, Px, Pz, w affine in mu; physical multipliers ya..zD affine in (lam, mu).
Cell [l1,l2] x [m1,m2].  Fourier: for mu in [m1,m2], form >= t s^2 on D(l2, mu)  (union in lam: cheap direction).
Physical: for (lam, mu) in cell, Phi <= bound - t on D_P(lam, mu) with delta in [0, d0] (lower bounds -3 d0).
Objective (exact finite R): <= -kO t at (lam, mu, delta), N in {N1, 230}."""
import numpy as np
from scipy.optimize import linprog
from cc import obj_row, four_samples, phys_samples
from physqp import phys_minimisers
# variable layout
Q4 = ['s2x2', 's2z2', 'x4', 'z4', 'x2z2']            # s4 = -1 fixed
FA = ['Ps', 'Px', 'Pz', 'w']                         # affine in mu: c0 + c1 * vm
PA = ['ya', 'yb', 'yc', 'z0', 'zA', 'zB', 'zD']       # affine in (lam, mu): c0 + cl * ul + cm * vm
NV = len(Q4) + 2*len(FA) + 3*len(PA) + 1
iQ = {k: i for i, k in enumerate(Q4)}
iF = {k: len(Q4) + 2*i for i, k in enumerate(FA)}
iP = {k: len(Q4) + 2*len(FA) + 3*i for i, k in enumerate(PA)}
IT = NV - 1
ORDER = 'ya yb yc z0 zA zB Ps Px Pz s4 s2x2 s2z2 x4 z4 x2z2 w zD'.split()
FLOOR = {'Px': 1e-4, 'Pz': 1e-4, 'z0': 1e-6, 'zA': 1e-6, 'zB': 1e-6, 'zD': 1e-6}

class Cell:
    def __init__(s, l1, l2, m1, m2):
        s.l1, s.l2, s.m1, s.m2 = l1, l2, m1, m2
        s.lc, s.hl = (l1 + l2)/2, max((l2 - l1)/2, 1e-12); s.mc, s.hm = (m1 + m2)/2, max((m2 - m1)/2, 1e-12)
    def ul(s, lam): return (lam - s.lc)/s.hl
    def vm(s, mu): return (mu - s.mc)/s.hm
    def theta_map(s, lam, mu):
        """matrix T (17 x NV): full 17-vector of the certificate at (lam, mu) = T @ vars (+ const for s4)"""
        T = np.zeros((17, NV)); c = np.zeros(17); c[ORDER.index('s4')] = -1.0
        for k in Q4: T[ORDER.index(k), iQ[k]] = 1
        for k in FA: T[ORDER.index(k), iF[k]] = 1; T[ORDER.index(k), iF[k] + 1] = s.vm(mu)
        for k in PA:
            j = ORDER.index(k); T[j, iP[k]] = 1; T[j, iP[k] + 1] = s.ul(lam); T[j, iP[k] + 2] = s.vm(mu)
        return T, c

def rows_four17(F):
    s, x, z = F.T; out = []
    for sgn in (1.0, -1.0):
        out.append(np.column_stack([np.zeros((len(s), 6)), s**2, x**2, z**2, s**4, s**2*x**2, s**2*z**2, x**4, z**4,
                                    x**2*z**2, sgn*s*x*z, np.zeros(len(s))]))
    return np.vstack(out)
def rows_phys17(P):
    sg, al, be, IA, IB = P.T; IS = (sg > 0)*1.0; ID = np.maximum(IA, IB)
    return np.column_stack([al, be, sg, np.ones_like(sg), IS - 4*IA, IS - 4*IB, np.zeros((len(sg), 3)),
                            -sg**2, -sg*al, -sg*be, -al**2, -be**2, -al*be, np.zeros(len(sg)), IS - 4*ID])

def solve(cell, Fs, Ps, Os, kO, bound):
    A, b = [], []
    for (mu, F) in Fs:                       # form(theta(mu)) - t s^2 >= 0
        T, c = cell.theta_map(cell.lc, mu); R = rows_four17(F); s2 = np.concatenate([F[:,0]**2]*2)
        M = R @ T; A.append(-M); A[-1][:, IT] = s2; b.append(R @ c)
    for (lam, mu, P) in Ps:                  # bound - Phi - t >= 0
        T, c = cell.theta_map(lam, mu); R = rows_phys17(P)
        M = R @ T; A.append(-M); A[-1][:, IT] = 1.0; b.append(R @ c)
    for (lam, mu, d, N) in Os:               # obj <= -kO t
        T, c = cell.theta_map(lam, mu); r = obj_row(lam, mu, d, N)
        row = r @ T; row[IT] = kO; A.append(row[None, :]); b.append(np.array([-(r @ c)]))
    # concavity in s beyond s1: Ps(mu) + s2x2 X + s2z2 Z <= 6 s1^2 at X in {0, L^2}, Z in {0, mu^2}, mu in {m1, m2}
    s1 = min(1.0, cell.m1 + 1 - cell.l2) - 1e-3
    for mu in (cell.m1, cell.m2):
        T, c = cell.theta_map(cell.lc, mu)
        for X in (0.0, cell.l2**2):
            for Zc in (0.0, mu**2):
                row = T[ORDER.index('Ps')] + X*T[ORDER.index('s2x2')] + Zc*T[ORDER.index('s2z2')]
                A.append(row[None, :]); b.append(np.array([6*s1*s1]))
    # sign constraints at corners
    for lam in (cell.l1, cell.l2):
        for mu in (cell.m1, cell.m2):
            T, c = cell.theta_map(lam, mu)
            for k in ('z0', 'zA', 'zB', 'zD', 'Ps', 'Px', 'Pz'):
                row = -T[ORDER.index(k)].copy(); A.append(row[None, :]); b.append(np.array([-FLOOR.get(k, 0.0)]))
    A = np.vstack(A); b = np.concatenate(b)
    bounds = [(-bound, bound)]*(NV - 1) + [(None, 1.0)]
    cvec = np.zeros(NV); cvec[IT] = -1
    return linprog(cvec, A_ub=A, b_ub=b, bounds=bounds, method='highs')

def certify(cell_t, d0=1/3000, N1=15.75, kO=10.0, iters=80, bound=500.0, seed=0, verbose=False):
    cell = Cell(*cell_t); rng = np.random.default_rng(seed)
    mus = list(np.linspace(cell.m1, cell.m2, 5))
    lams = list(np.linspace(cell.l1, cell.l2, 4))
    Fs = [(mu, four_samples(cell.l2, mu, 1500, rng)) for mu in mus]
    Ps = [(lam, mu, phys_samples(mu - 3*d0, lam - 3*d0, lam + mu + 1, 300, rng)) for lam in lams for mu in mus]
    Os = [(lam, mu, d, N) for lam in np.linspace(cell.l1, cell.l2, 5) for mu in np.linspace(cell.m1, cell.m2, 7)
          for d in (0.0, d0) for N in (N1, 230.0) if mu >= lam - 1e-12]
    t = None
    for it in range(iters):
        res = solve(cell, Fs, Ps, Os, kO, bound)
        if res.status != 0: return False, None, None
        v = res.x; t = v[IT]
        if t <= 0: return False, v, t
        worstF = worstP = 0.0; nadd = 0
        for mu in list(rng.uniform(cell.m1, cell.m2, 6)) + [cell.m1, cell.m2]:
            T, c = cell.theta_map(cell.lc, mu); y = T @ v + c
            F = four_samples(cell.l2, mu, 6000, rng); fv = rows_four17(F) @ y - t/2*np.concatenate([F[:,0]**2]*2)
            worstF = min(worstF, fv.min())
            if fv.min() < 0: Fs.append((mu, F[np.argsort(fv)[:100] % len(F)])); nadd += 1
        for lam in list(rng.uniform(cell.l1, cell.l2, 4)) + [cell.l1, cell.l2]:
            for mu in list(rng.uniform(cell.m1, cell.m2, 3)) + [cell.m1, cell.m2]:
                T, c = cell.theta_map(lam, mu); y = T @ v + c
                la, lb, Sm = mu - 3*d0, lam - 3*d0, lam + mu + 1
                P = np.vstack([phys_samples(la, lb, Sm, 800, rng), phys_minimisers(y, la, lb, Sm)])
                pv = rows_phys17(P) @ y - t/2; worstP = min(worstP, pv.min())
                if pv.min() < 0: Ps.append((lam, mu, P[np.argsort(pv)[:60]])); nadd += 1
        # objective on a finer grid
        for lam in np.linspace(cell.l1, cell.l2, 9):
            for mu in np.linspace(cell.m1, cell.m2, 13):
                if mu < lam - 1e-12: continue
                T, c = cell.theta_map(lam, mu); y = T @ v + c
                for d in (0.0, d0):
                    for N in (N1, 230.0):
                        if obj_row(lam, mu, d, N) @ y > -kO*t/2: Os.append((lam, mu, d, N)); nadd += 1
        if verbose: print(f'  it{it} t={t:.4f} worstF={worstF:.2e} worstP={worstP:.2e} added={nadd}', flush=True)
        if nadd == 0: return True, v, t
    return False, v, t

if __name__ == '__main__':
    import sys, time
    from multiprocessing import Pool
    cells = [tuple(map(float, a.split(','))) for a in sys.argv[1:]]
    def job(c):
        t0 = time.time(); ok, v, t = certify(c); return c, ok, t, time.time() - t0
    with Pool(min(4, len(cells))) as pool:
        for c, ok, t, dt in pool.imap(job, cells): print('pcell', c, ok, None if t is None else round(t, 4), f'{dt:.0f}s', flush=True)
