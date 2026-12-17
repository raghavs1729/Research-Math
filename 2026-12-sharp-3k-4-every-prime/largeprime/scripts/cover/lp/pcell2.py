"""Parametric cell LP, version 2 (see ADAPTIVE.md, 'exactly verified cover'):
  quartic Q4 constant (s4 = -1); Ps, Px, Pz, w affine in mu; physical multipliers affine in (lam, mu).
  Fourier margin: form >= t (s^2 + ETA (x^2 + z^2)).  Inner region (verifier): s^2 <= (Psmax + s2x2 x^2 + s2z2 z^2)/6 + SIG0^2."""
import numpy as np
from scipy.optimize import linprog
from cc import obj_row
Q4 = ['s2x2', 's2z2', 'x4', 'z4', 'x2z2']
FA = ['Ps', 'Px', 'Pz', 'w']
PA = ['ya', 'yb', 'yc', 'z0', 'zA', 'zB', 'zD']
NV = len(Q4) + 2*len(FA) + 3*len(PA) + 1
iQ = {k: i for i, k in enumerate(Q4)}
iF = {k: len(Q4) + 2*i for i, k in enumerate(FA)}
iP = {k: len(Q4) + 2*len(FA) + 3*i for i, k in enumerate(PA)}
IT = NV - 1
ORDER = 'ya yb yc z0 zA zB Ps Px Pz s4 s2x2 s2z2 x4 z4 x2z2 w zD'.split()
FLOOR = {'Px': 1e-4, 'Pz': 1e-4, 'z0': 1e-7, 'zA': 0.0, 'zB': 0.0, 'zD': 0.0}
ETA = 1e-3
SIG0 = 0.05
TAME = True
TAME_FRAC = 0.5

class Cell:
    def __init__(s, l1, l2, m1, m2):
        s.l1, s.l2, s.m1, s.m2 = l1, l2, m1, m2
        s.lc, s.hl = (l1 + l2)/2, max((l2 - l1)/2, 1e-12); s.mc, s.hm = (m1 + m2)/2, max((m2 - m1)/2, 1e-12)
    def ul(s, lam): return (lam - s.lc)/s.hl
    def vm(s, mu): return (mu - s.mc)/s.hm
    def theta_map(s, lam, mu):
        T = np.zeros((17, NV)); c = np.zeros(17); c[ORDER.index('s4')] = -1.0
        for k in Q4: T[ORDER.index(k), iQ[k]] = 1
        for k in FA: T[ORDER.index(k), iF[k]] = 1; T[ORDER.index(k), iF[k] + 1] = s.vm(mu)
        for k in PA:
            j = ORDER.index(k); T[j, iP[k]] = 1; T[j, iP[k] + 1] = s.ul(lam); T[j, iP[k] + 2] = s.vm(mu)
        return T, c
    def y(s, v, lam, mu):
        T, c = s.theta_map(lam, mu); return T @ v + c

def rows_four17(F):
    s, x, z = F.T; out = []
    for sgn in (1.0, -1.0):
        out.append(np.column_stack([np.zeros((len(s), 6)), s**2, x**2, z**2, s**4, s**2*x**2, s**2*z**2, x**4, z**4,
                                    x**2*z**2, sgn*s*x*z, np.zeros(len(s))]))
    return np.vstack(out)
def fmargin(F): return np.concatenate([F[:,0]**2 + ETA*(F[:,1]**2 + F[:,2]**2)]*2)
def rows_phys17(P):
    sg, al, be, IA, IB = P.T; IS = (sg > 0)*1.0; ID = np.maximum(IA, IB)
    return np.column_stack([al, be, sg, np.ones_like(sg), IS - 4*IA, IS - 4*IB, np.zeros((len(sg), 3)),
                            -sg**2, -sg*al, -sg*be, -al**2, -be**2, -al*be, np.zeros(len(sg)), IS - 4*ID])

def solve(cell, Fs, Ps, Os, kO=10.0, bound=500.0, inner_in_D=True):
    A, b = [], []
    for (mu, F) in Fs:
        T, c = cell.theta_map(cell.lc, mu); R = rows_four17(F)
        M = R @ T; Ar = -M; Ar[:, IT] = fmargin(F); A.append(Ar); b.append(R @ c)
    for (lam, mu, P) in Ps:
        T, c = cell.theta_map(lam, mu); R = rows_phys17(P)
        M = R @ T; Ar = -M; Ar[:, IT] = 1.0; A.append(Ar); b.append(R @ c)
    for (lam, mu, d, N) in Os:
        T, c = cell.theta_map(lam, mu); r = obj_row(lam, mu, d, N)
        row = r @ T; row[IT] = kO; A.append(row[None, :]); b.append(np.array([-(r @ c)]))
    for lam in (cell.l1, cell.l2):
        for mu in (cell.m1, cell.m2):
            T, c = cell.theta_map(lam, mu)
            for k in ('z0', 'zA', 'zB', 'zD', 'Ps', 'Px', 'Pz'):
                row = -T[ORDER.index(k)].copy(); A.append(row[None, :]); b.append(np.array([-FLOOR.get(k, 0.0)]))
    if inner_in_D:   # concavity threshold inside the domain: Ps(mu_e) + s2x2 x^2 + s2z2 z^2 + 6 SIG0^2 <= 6 e(x,z)^2
        L = cell.l2
        for mu_e in (cell.m1, cell.m2):
            T, c = cell.theta_map(cell.lc, mu_e)
            for x in np.linspace(0, L, 7):
                for z in np.linspace(0, cell.m2, 7):
                    rho = getattr(cell, 'rho', 1.0); e = max(max(cell.m1, z) + rho - x, L + rho - z)
                    row = T[ORDER.index('Ps')] + x*x*T[ORDER.index('s2x2')] + z*z*T[ORDER.index('s2z2')]
                    A.append(row[None, :]); b.append(np.array([6*e*e*0.98 - 6*SIG0**2]))
    A = np.vstack(A); b = np.concatenate(b)
    sc = np.maximum(np.abs(A).max(axis=1), 1e-12); A = A/sc[:, None]; b = b/sc      # row normalisation
    bounds = [(-bound, bound)]*(NV - 1) + [(None, 1.0)]
    cvec = np.zeros(NV); cvec[IT] = -1
    res = linprog(cvec, A_ub=A, b_ub=b, bounds=bounds, method='highs', options={'time_limit': 120.0})
    if res.status != 0:
        res = linprog(cvec, A_ub=A, b_ub=b, bounds=bounds, method='highs-ipm', options={'time_limit': 240.0})
    if res.status != 0 or res.x[IT] <= 0 or not TAME: return res
    # stage 2: keep t >= TAME_FRAC * t*, minimise the L1 norm of the coefficients (tame certificates)
    tstar = res.x[IT]; n = NV
    A2 = np.hstack([A, np.zeros((A.shape[0], n - 1))])
    E = np.zeros((2*(n - 1), 2*n - 1))
    for j in range(n - 1):
        E[2*j, j] = 1; E[2*j, n + j] = -1          #  v_j - u_j <= 0
        E[2*j + 1, j] = -1; E[2*j + 1, n + j] = -1   # -v_j - u_j <= 0
    A2 = np.vstack([A2, E]); b2 = np.concatenate([b, np.zeros(2*(n - 1))])
    bnd2 = bounds[:IT] + [(TAME_FRAC*tstar, 1.0)] + [(0, None)]*(n - 1)
    c2 = np.zeros(2*n - 1); c2[n:] = 1.0
    res2 = linprog(c2, A_ub=A2, b_ub=b2, bounds=bnd2, method='highs', options={'time_limit': 120.0})
    if res2.status != 0: return res
    res2.x = res2.x[:n]; return res2
