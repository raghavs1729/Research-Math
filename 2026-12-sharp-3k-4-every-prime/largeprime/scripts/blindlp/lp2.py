"""Vectorised / sparse version of the blind LP (same LP as blindlp.py), plus column generation.

Row order (fixed for both the fixed-N feasibility LP and the max-N LP):
  ub rows: 0 P1 (nu(all) <= N)            [feasibility LP only; maxN LP: optional linearisation]
           1 P3a nu(fS)-4nu(fA) <= W
           2 P3b nu(fS)-4nu(fB) <= W
           3 Q1  int s^2 <= N sbar - sbar^2
           4 Q2  int x^2 <= N lam - lam^2
           5 Q3  int z^2 <= N mu - mu^2
           6 C   -int sxz <= -(N lam mu - lam mu sbar)
  eq rows: 0..2 P2 (int alpha, int beta, int sigma)
           3..8 F1..F6 (int four_i - N int phys_i = -k0_i)
"""
import numpy as np
import scipy.sparse as sp
from scipy.optimize import linprog
import time


def kgrid(lo, hi, h):
    k0 = int(np.ceil(lo / h - 1e-9)); k1 = int(np.floor(hi / h + 1e-9))
    return np.arange(k0, k1 + 1) * h


def dedupe_sorted(v):
    v = np.sort(v)
    keep = np.concatenate([[True], np.diff(v) > 1e-10])
    return v[keep]


def build_phys(lam, mu, h, lowA=None, lowB=None):
    """lowA: alpha>0 => sigma >= lowA + 2 alpha (default mu: the asymmetric fact; weak: lam)."""
    sbar = lam + mu + 1.0
    lowA = mu if lowA is None else lowA
    lowB = lam if lowB is None else lowB
    ag = kgrid(0.0, 1.0, h)
    out = []
    def sig_range(lo):
        g = kgrid(lo, sbar, h)
        return dedupe_sorted(np.concatenate([g[(g > lo + 1e-10) & (g < sbar - 1e-10)], [lo, sbar]]))
    # type S
    g = kgrid(0.0, sbar, h); g = g[g > 1e-12]
    g = dedupe_sorted(np.concatenate([g[g < sbar - 1e-10], [sbar]]))
    out.append(np.column_stack([g, 0 * g, 0 * g, 1 + 0 * g, 0 * g, 0 * g]))
    for al in ag:
        sg = sig_range(lowA + 2 * al)
        out.append(np.column_stack([sg, al + 0 * sg, 0 * sg, 1 + 0 * sg, 1 + 0 * sg, 0 * sg]))
    for be in ag:
        sg = sig_range(lowB + 2 * be)
        out.append(np.column_stack([sg, 0 * sg, be + 0 * sg, 1 + 0 * sg, 0 * sg, 1 + 0 * sg]))
    for al in ag:
        for be in ag:
            lo = max(lowA + 2 * al, lowB + 2 * be)
            if lo <= sbar + 1e-12:
                sg = sig_range(lo)
                out.append(np.column_stack([sg, al + 0 * sg, be + 0 * sg, 1 + 0 * sg, 1 + 0 * sg, 1 + 0 * sg]))
    return np.vstack(out)   # columns: sig, al, be, fS, fA, fB


def smax_default(lam, mu):
    return lambda x, z: np.maximum(mu + 1 - x, lam + 1 - z)


def build_four(lam, mu, h, smax=None):
    smax = smax or smax_default(lam, mu)
    xg = dedupe_sorted(np.concatenate([kgrid(0, lam, h), [lam]]))
    zg = dedupe_sorted(np.concatenate([kgrid(0, mu, h), [mu]]))
    X, Z = np.meshgrid(xg, zg, indexing='ij'); X = X.ravel(); Z = Z.ravel()
    SM = smax(X, Z)
    nmax = int(np.floor(SM.max() / h + 1e-9))
    ks = np.arange(0, nmax + 1) * h
    # grid points s = k h < smax, plus s = smax
    Sg = ks[None, :] + 0 * X[:, None]
    mask = Sg < SM[:, None] - 1e-10
    S1 = Sg[mask]; X1 = np.repeat(X, mask.sum(1)); Z1 = np.repeat(Z, mask.sum(1))
    S = np.concatenate([S1, SM]); Xa = np.concatenate([X1, X]); Za = np.concatenate([Z1, Z])
    keep = ~((S == 0) & (Xa == 0) & (Za == 0))
    return np.column_stack([S[keep], Xa[keep], Za[keep]])


def phys_rows(P):
    sg, al, be, fS, fA, fB = P.T
    return np.vstack([np.ones_like(sg), fS - 4 * fA, fS - 4 * fB, al, be, sg,
                      sg * sg, sg * al, sg * be, al * al, be * be, al * be])


def four_rows(F):
    s, x, z = F.T
    return np.vstack([s * s, x * x, z * z, s * x * z, s ** 4, s * s * x * x, s * s * z * z,
                      x ** 4, z ** 4, x * x * z * z])


def consts(lam, mu):
    sbar = lam + mu + 1.0
    W = 3 * (mu - lam + 1)
    k0 = np.array([sbar ** 4, sbar ** 2 * lam ** 2, sbar ** 2 * mu ** 2, lam ** 4, mu ** 4, lam ** 2 * mu ** 2])
    return sbar, W, k0


def blocks_fixedN(N, Pr, Fr, dust=True):
    """returns (A_ub, A_eq) blocks for phys and four as dense small-row arrays"""
    nP, nF = Pr.shape[1], Fr.shape[1]
    ubP = np.vstack([Pr[0], Pr[1], Pr[2], np.zeros((4, nP))])
    ubF = np.vstack([np.zeros((3, nF)), Fr[0], Fr[1], Fr[2], -Fr[3]])
    eqP = np.vstack([Pr[3], Pr[4], Pr[5], -N * Pr[6:12]])
    eqF = np.vstack([np.zeros((3, nF)), Fr[4:10]])
    if not dust:
        # move Q rows to equalities (rows 3,4,5 of ub become eq)
        eqP = np.vstack([eqP, np.zeros((3, nP))]); eqF = np.vstack([eqF, Fr[0:3]])
        ubF[3:6] = 0
    return ubP, ubF, eqP, eqF


def rhs_fixedN(N, lam, mu, dust=True):
    sbar, W, k0 = consts(lam, mu)
    b_ub = np.array([N, W, W, N * sbar - sbar ** 2, N * lam - lam ** 2, N * mu - mu ** 2,
                     -(N * lam * mu - lam * mu * sbar)])
    b_eq = np.concatenate([[lam ** 2, mu ** 2, sbar ** 2], -k0])
    if not dust:
        b_eq = np.concatenate([b_eq, b_ub[3:6]]); b_ub = b_ub.copy(); b_ub[3:6] = 0.0
    return b_ub, b_eq


HOPTS = dict(primal_feasibility_tolerance=1e-9, dual_feasibility_tolerance=1e-9)


def feasible(N, lam, mu, Pr, Fr, dust=True, method='highs'):
    ubP, ubF, eqP, eqF = blocks_fixedN(N, Pr, Fr, dust)
    A_ub = sp.csr_matrix(np.hstack([ubP, ubF])); A_eq = sp.csr_matrix(np.hstack([eqP, eqF]))
    b_ub, b_eq = rhs_fixedN(N, lam, mu, dust)
    c = np.zeros(A_ub.shape[1])
    res = linprog(c, A_ub=A_ub, b_ub=b_ub, A_eq=A_eq, b_eq=b_eq, bounds=(0, None), method=method,
                  options=HOPTS)
    return res.status == 0, res


def bisect(lam, mu, Pr, Fr, lo, hi, tol=1e-6, dust=True, method='highs'):
    flo, _ = feasible(lo, lam, mu, Pr, Fr, dust, method)
    fhi, _ = feasible(hi, lam, mu, Pr, Fr, dust, method)
    if not flo or fhi:
        return None, (lo, flo, hi, fhi)
    while hi - lo > tol:
        m = 0.5 * (lo + hi)
        f, _ = feasible(m, lam, mu, Pr, Fr, dust, method)
        if f: lo = m
        else: hi = m
    return (lo, hi), None


# ---------------- max-N LP (nu' = N nu), P1 dropped (or linearised as nu'(all) <= N0 N) -----------
def maxN_matrices(lam, mu, Pr, Fr, N0=None, dust=True):
    sbar, W, k0 = consts(lam, mu)
    nP, nF = Pr.shape[1], Fr.shape[1]
    # ub rows: [P1lin], P3a, P3b, Q1, Q2, Q3, C
    ubP = [Pr[1], Pr[2], np.zeros(nP), np.zeros(nP), np.zeros(nP), np.zeros(nP)]
    ubF = [np.zeros(nF), np.zeros(nF), Fr[0], Fr[1], Fr[2], -Fr[3]]
    ubN = [-W, -W, -sbar, -lam, -mu, lam * mu]
    b_ub = [0, 0, -sbar ** 2, -lam ** 2, -mu ** 2, lam * mu * sbar]
    if N0 is not None:
        ubP = [Pr[0]] + ubP; ubF = [np.zeros(nF)] + ubF; ubN = [-N0] + ubN; b_ub = [0] + b_ub
    eqP = [Pr[3], Pr[4], Pr[5]] + [-Pr[6 + i] for i in range(6)]
    eqF = [np.zeros(nF)] * 3 + [Fr[4 + i] for i in range(6)]
    eqN = [-lam ** 2, -mu ** 2, -sbar ** 2] + [0] * 6
    b_eq = [0, 0, 0] + list(-k0)
    if not dust:
        # Q rows become equalities
        qi = [2, 3, 4] if N0 is None else [3, 4, 5]
        for i in sorted(qi, reverse=True):
            eqP.append(ubP.pop(i)); eqF.append(ubF.pop(i)); eqN.append(ubN.pop(i)); b_eq.append(b_ub.pop(i))
    A_ub = np.hstack([np.array(ubP), np.array(ubF), np.array(ubN)[:, None]])
    A_eq = np.hstack([np.array(eqP), np.array(eqF), np.array(eqN)[:, None]])
    return A_ub, np.array(b_ub, float), A_eq, np.array(b_eq, float)


def solve_maxN(lam, mu, Pr, Fr, N0=None, dust=True, Nmax=1e3, method='highs'):
    A_ub, b_ub, A_eq, b_eq = maxN_matrices(lam, mu, Pr, Fr, N0, dust)
    n = A_ub.shape[1]
    c = np.zeros(n); c[-1] = -1
    bounds = [(0, None)] * (n - 1) + [(0, Nmax)]
    res = linprog(c, A_ub=sp.csr_matrix(A_ub), b_ub=b_ub, A_eq=sp.csr_matrix(A_eq), b_eq=b_eq,
                  bounds=bounds, method=method, options=HOPTS)
    return res, (A_ub, b_ub, A_eq, b_eq)


def reduced_costs_maxN(res, lam, mu, Pr_cand, Fr_cand, N0=None, dust=True):
    """reduced cost d_j = c_j - A_j^T y (min form, c_j = 0 for measure columns).
    negative => column would improve."""
    y_ub = res.ineqlin.marginals; y_eq = res.eqlin.marginals
    A_ub, _, A_eq, _ = maxN_matrices(lam, mu, Pr_cand, Fr_cand, N0, dust)
    d = -(A_ub[:, :-1].T @ y_ub + A_eq[:, :-1].T @ y_eq)
    nP = Pr_cand.shape[1]
    return d[:nP], d[nP:]
