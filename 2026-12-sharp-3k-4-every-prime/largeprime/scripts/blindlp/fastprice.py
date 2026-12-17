"""Exact-on-grid fast pricing.  For each (x,z) the Fourier reduced cost is a quartic in s,
 d(s) = a4 s^4 + a2 s^2 + a1 s + a0 ; its minimum over the grid {k h} ∩ [0,smax] ∪ {smax} is attained
at a grid point adjacent to a real critical point of d, or at 0, smax, or the last grid point below smax
(d is monotone between consecutive critical points).  Same for physical columns: quadratic in sigma."""
import numpy as np
import scipy.sparse as sp
from scipy.optimize import linprog
import lp2


def coef_maxN(res, lam, mu, N0=None):
    return lp2.reduced_costs_maxN(res, lam, mu, np.eye(12), np.eye(10), N0=N0)


def coef_fixedN(res, N, dust=True):
    y_ub = res.ineqlin.marginals; y_eq = res.eqlin.marginals
    ubP, ubF, eqP, eqF = lp2.blocks_fixedN(N, np.eye(12), np.eye(10), dust)
    return -(ubP.T @ y_ub + eqP.T @ y_eq), -(ubF.T @ y_ub + eqF.T @ y_eq)


def _cands_1d(crit_list, smax, h):
    """candidate s values (array per row) : 0, smax, last grid point below smax, and grid neighbours of crit."""
    pass


def price_four_fast(cF, lam, mu, h, keep=300, tol=1e-11, smax=None):
    smax = smax or lp2.smax_default(lam, mu)
    xg = lp2.dedupe_sorted(np.concatenate([lp2.kgrid(0, lam, h), [lam]]))
    zg = lp2.dedupe_sorted(np.concatenate([lp2.kgrid(0, mu, h), [mu]]))
    X, Z = np.meshgrid(xg, zg, indexing='ij'); X = X.ravel(); Z = Z.ravel()
    SM = smax(X, Z)
    # d(s) coefficients per (x,z): monomials [s2,x2,z2,sxz,s4,s2x2,s2z2,x4,z4,x2z2]
    a4 = cF[4] + 0 * X
    a2 = cF[0] + cF[5] * X * X + cF[6] * Z * Z
    a1 = cF[3] * X * Z
    a0 = cF[1] * X * X + cF[2] * Z * Z + cF[7] * X ** 4 + cF[8] * Z ** 4 + cF[9] * X * X * Z * Z
    # critical points of 4 a4 s^3 + 2 a2 s + a1
    cands = [0 * X, SM, np.floor(SM / h - 1e-9) * h]
    for i in range(len(X)):
        pass
    # vectorised cubic roots via numpy per row is slow; use companion-free approach: Cardano is fiddly,
    # so solve with np.roots on unique coefficient triples (a4 is constant across rows).
    R = np.full((len(X), 3), np.nan)
    A4 = cF[4]
    if abs(A4) > 1e-14:
        # depressed cubic s^3 + p s + q = 0 with p = a2/(2 a4), q = a1/(4 a4)
        p = a2 / (2 * A4); q = a1 / (4 * A4)
        disc = (q / 2) ** 2 + (p / 3) ** 3
        one = disc >= 0
        # one real root
        sq = np.sqrt(np.where(one, disc, 0))
        u = np.cbrt(-q / 2 + sq); v = np.cbrt(-q / 2 - sq)
        R[one, 0] = (u + v)[one]
        # three real roots
        th = ~one
        if th.any():
            pp = p[th]; qq = q[th]
            m = 2 * np.sqrt(-pp / 3)
            arg = np.clip(3 * qq / (pp * m), -1, 1)
            phi = np.arccos(arg) / 3
            for k in range(3):
                R[th, k] = m * np.cos(phi - 2 * np.pi * k / 3)
    else:
        # quadratic-free: 2 a2 s + a1 = 0
        with np.errstate(divide='ignore', invalid='ignore'):
            R[:, 0] = np.where(np.abs(a2) > 1e-14, -a1 / (2 * a2), np.nan)
    for k in range(3):
        r = R[:, k]
        ok = np.isfinite(r) & (r > 0) & (r < SM)
        lo_ = np.where(ok, np.floor(r / h) * h, 0.0)
        hi_ = np.where(ok, np.minimum(np.ceil(r / h) * h, SM), 0.0)
        hi_ = np.where(hi_ > SM - 1e-10, SM, hi_)       # if ceil passes smax, use smax (it is a column)
        cands += [lo_, hi_]
    C = np.vstack(cands).T     # rows x ncand
    C = np.clip(C, 0, SM[:, None])
    d = a4[:, None] * C ** 4 + a2[:, None] * C ** 2 + a1[:, None] * C + a0[:, None]
    # exclude origin point
    d = np.where((C == 0) & (X[:, None] == 0) & (Z[:, None] == 0), np.inf, d)
    j = np.argmin(d, axis=1)
    dmin = d[np.arange(len(X)), j]; smin = C[np.arange(len(X)), j]
    gmin = dmin.min()
    sel = np.where(dmin < -tol)[0]
    sel = sel[np.argsort(dmin[sel])][:keep]
    return np.column_stack([smin[sel], X[sel], Z[sel]]), gmin


def price_phys_fast(cP, lam, mu, h, lowA=None, lowB=None, keep=300, tol=1e-11):
    """physical reduced cost: cP . [1, fS-4fA, fS-4fB, al, be, sg, sg^2, sg al, sg be, al^2, be^2, al be]"""
    sbar = lam + mu + 1.0
    lowA = mu if lowA is None else lowA; lowB = lam if lowB is None else lowB
    ag = lp2.kgrid(0.0, 1.0, h)
    rows = []   # (al, be, fA, fB, lo)
    rows.append((0.0, 0.0, 0, 0, None))
    for al in ag: rows.append((al, 0.0, 1, 0, lowA + 2 * al))
    for be in ag: rows.append((0.0, be, 0, 1, lowB + 2 * be))
    A_, B_ = np.meshgrid(ag, ag, indexing='ij')
    for al, be in zip(A_.ravel(), B_.ravel()):
        rows.append((al, be, 1, 1, max(lowA + 2 * al, lowB + 2 * be)))
    al = np.array([r[0] for r in rows]); be = np.array([r[1] for r in rows])
    fA = np.array([r[2] for r in rows]); fB = np.array([r[3] for r in rows])
    isS = np.array([r[4] is None for r in rows])
    lo = np.array([h if r[4] is None else r[4] for r in rows])     # type S: smallest sigma is h (grid, >0)
    ok = lo <= sbar + 1e-12
    al, be, fA, fB, isS, lo = al[ok], be[ok], fA[ok], fB[ok], isS[ok], lo[ok]
    fS = np.ones_like(al)
    c2 = cP[6] + 0 * al
    c1 = cP[5] + cP[7] * al + cP[8] * be
    c0 = cP[0] + cP[1] * (fS - 4 * fA) + cP[2] * (fS - 4 * fB) + cP[3] * al + cP[4] * be + cP[9] * al * al + cP[10] * be * be + cP[11] * al * be
    cands = [lo, sbar + 0 * lo, np.ceil(lo / h - 1e-9) * h, np.floor(sbar / h + 1e-9) * h + 0 * lo]
    with np.errstate(divide='ignore', invalid='ignore'):
        v = np.where(np.abs(c2) > 1e-14, -c1 / (2 * c2), np.nan)
    okv = np.isfinite(v) & (v > lo) & (v < sbar)
    cands += [np.where(okv, np.floor(v / h) * h, lo), np.where(okv, np.ceil(v / h) * h, lo)]
    C = np.vstack(cands).T
    C = np.clip(C, lo[:, None], sbar)
    d = c2[:, None] * C * C + c1[:, None] * C + c0[:, None]
    j = np.argmin(d, axis=1)
    dmin = d[np.arange(len(lo)), j]; smin = C[np.arange(len(lo)), j]
    gmin = dmin.min()
    sel = np.where(dmin < -tol)[0]
    sel = sel[np.argsort(dmin[sel])][:keep]
    P = np.column_stack([smin[sel], al[sel], be[sel], fS[sel], fA[sel], fB[sel]])
    return P, gmin


# ---------- CG drivers using fast pricing ----------
def cg_maxN(lam, mu, h, P, F, lowA=None, N0=None, maxit=200, keep=300):
    for it in range(maxit):
        res, _ = lp2.solve_maxN(lam, mu, lp2.phys_rows(P), lp2.four_rows(F), N0=N0)
        assert res.status == 0, res.message
        cP, cF = coef_maxN(res, lam, mu, N0)
        nF, gF = price_four_fast(cF, lam, mu, h, keep)
        nP, gP = price_phys_fast(cP, lam, mu, h, lowA, keep=keep)
        if len(nF) == 0 and len(nP) == 0:
            return -res.fun, res, P, F
        n0 = len(F) + len(P)
        if len(nF): F = np.unique(np.round(np.vstack([F, nF]), 12), axis=0)
        if len(nP): P = np.unique(np.round(np.vstack([P, nP]), 12), axis=0)
        if len(F) + len(P) == n0:      # only re-found existing columns: LP tolerance noise
            print(f"      [cg_maxN stalled: min redcost F {gF:.1e} P {gP:.1e}; stopping]", flush=True)
            return -res.fun, res, P, F
    raise RuntimeError('maxit')


def phase1(N, lam, mu, P, F, dust=True):
    Pr, Fr = lp2.phys_rows(P), lp2.four_rows(F)
    ubP, ubF, eqP, eqF = lp2.blocks_fixedN(N, Pr, Fr, dust)
    b_ub, b_eq = lp2.rhs_fixedN(N, lam, mu, dust)
    m_, me = ubP.shape[0], eqP.shape[0]
    n = ubP.shape[1] + ubF.shape[1]
    A_ub = sp.hstack([sp.csr_matrix(np.hstack([ubP, ubF])), -sp.identity(m_), sp.csr_matrix((m_, 2 * me))])
    A_eq = sp.hstack([sp.csr_matrix(np.hstack([eqP, eqF])), sp.csr_matrix((me, m_)), sp.identity(me), -sp.identity(me)])
    c = np.concatenate([np.zeros(n), np.ones(m_ + 2 * me)])
    res = linprog(c, A_ub=A_ub.tocsr(), b_ub=b_ub, A_eq=A_eq.tocsr(), b_eq=b_eq, bounds=(0, None),
                  method='highs', options=lp2.HOPTS)
    assert res.status == 0, res.message
    return res


def feasible_cg(N, lam, mu, P, F, h, lowA=None, ftol=1e-9, keep=300, maxit=200, dust=True):
    for it in range(maxit):
        res = phase1(N, lam, mu, P, F, dust)
        if res.fun <= ftol:
            return True, P, F, res.fun
        cP, cF = coef_fixedN(res, N, dust)
        nF, gF = price_four_fast(cF, lam, mu, h, keep)
        nP, gP = price_phys_fast(cP, lam, mu, h, lowA, keep=keep)
        if len(nF) == 0 and len(nP) == 0:
            return False, P, F, res.fun
        n0 = len(F) + len(P)
        if len(nF): F = np.unique(np.round(np.vstack([F, nF]), 12), axis=0)
        if len(nP): P = np.unique(np.round(np.vstack([P, nP]), 12), axis=0)
        if len(F) + len(P) == n0:
            print(f"      [feasible_cg stalled at N={N}: phase1={res.fun:.2e}, min redcost F {gF:.1e} P {gP:.1e}]", flush=True)
            return res.fun <= 1e-7, P, F, res.fun
    raise RuntimeError('maxit')


def bisect_cg(lam, mu, h, lo, hi, P, F, lowA=None, tol=1e-7, dust=True):
    f, P, F, v = feasible_cg(lo, lam, mu, P, F, h, lowA, dust=dust)
    if not f:
        return None, ('lo infeasible', lo, v), P, F
    f, P, F, v = feasible_cg(hi, lam, mu, P, F, h, lowA, dust=dust)
    if f:
        return None, ('hi feasible', hi), P, F
    while hi - lo > tol:
        m = 0.5 * (lo + hi)
        f, P, F, v = feasible_cg(m, lam, mu, P, F, h, lowA, dust=dust)
        if f: lo = m
        else: hi = m
    return (lo, hi), None, P, F
