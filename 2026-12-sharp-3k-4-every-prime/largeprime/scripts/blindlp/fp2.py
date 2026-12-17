"""Better-conditioned exact-grid computation of N* (with P1):
  f(U) = max N  s.t. all linear constraints (nu' = N nu) and nu'(all) <= U N      [column generation, exact on grid]
  T(U) := f(U) >= U.   T(U) true  => the optimal primal has nu'(all) <= U f(U) <= f(U)^2, i.e. it satisfies the
                                     true P1 at N = f(U) >= U, so N* >= U;
                       T(U) false => no P1-feasible point at N = U (it would be feasible for f(U)'s LP at N=U).
  Bisection on U with T.  Rows are scaled to unit max-norm before calling HiGHS; marginals are unscaled."""
import numpy as np, scipy.sparse as sp, time
from scipy.optimize import linprog
import lp2, fastprice as fp

OPTS = dict(primal_feasibility_tolerance=1e-10, dual_feasibility_tolerance=1e-10)


class R:   # minimal result container
    pass


def solve_maxN_scaled(lam, mu, Pr, Fr, N0=None, Nmax=1e3):
    A_ub, b_ub, A_eq, b_eq = lp2.maxN_matrices(lam, mu, Pr, Fr, N0)
    su = 1.0 / np.maximum(np.abs(A_ub).max(1), 1e-300); se = 1.0 / np.maximum(np.abs(A_eq).max(1), 1e-300)
    n = A_ub.shape[1]
    A1 = A_ub * su[:, None]; A2 = A_eq * se[:, None]
    cs = 1.0 / np.maximum(np.maximum(np.abs(A1).max(0), np.abs(A2).max(0)), 1e-12)   # column scaling
    cs[-1] = 1.0
    A1 = A1 * cs[None, :]; A2 = A2 * cs[None, :]
    c = np.zeros(n); c[-1] = -1
    bounds = [(0, None)] * (n - 1) + [(0, Nmax)]
    args = dict(A_ub=sp.csr_matrix(A1), b_ub=b_ub * su, A_eq=sp.csr_matrix(A2), b_eq=b_eq * se, bounds=bounds)
    tries = [('highs', OPTS), ('highs-ds', dict(OPTS, presolve=False)), ('highs-ipm', OPTS),
             ('highs', dict(primal_feasibility_tolerance=1e-9, dual_feasibility_tolerance=1e-9)),
             ('highs-ds', dict(presolve=False, primal_feasibility_tolerance=1e-8, dual_feasibility_tolerance=1e-8))]
    res = None
    for meth, o in tries:
        res = linprog(c, method=meth, options=o, **args)
        if res.status in (0, 2):
            break
    if res.status not in (0, 2):
        # unscaled fallbacks (the (1,2) LP is very ill-conditioned; scaling can hurt)
        argsr = dict(A_ub=sp.csr_matrix(A_ub), b_ub=b_ub, A_eq=sp.csr_matrix(A_eq), b_eq=b_eq, bounds=bounds)
        for meth, tl in [('highs', 1e-9), ('highs', 1e-8), ('highs', 1e-7), ('highs-ipm', 1e-7)]:
            rr = linprog(c, method=meth, options=dict(primal_feasibility_tolerance=tl, dual_feasibility_tolerance=tl), **argsr)
            if rr.status in (0, 2):
                if rr.status == 2:
                    return None
                xx = rr.x
                viol = max(np.max(A_ub @ xx - b_ub, initial=0), np.max(np.abs(A_eq @ xx - b_eq), initial=0), -xx.min())
                out = R(); out.fun = rr.fun; out.x = xx; out.status = 0; out.ineqlin = R(); out.eqlin = R()
                out.ineqlin.marginals = rr.ineqlin.marginals; out.eqlin.marginals = rr.eqlin.marginals
                out.viol = viol; out.note = f'unscaled {meth} tol {tl}'
                return out
    if res.status == 2:
        return None
    assert res.status == 0, res.message
    out = R(); out.fun = res.fun; out.x = res.x * cs; out.status = 0
    out.ineqlin = R(); out.eqlin = R()
    out.ineqlin.marginals = res.ineqlin.marginals * su
    out.eqlin.marginals = res.eqlin.marginals * se
    return out


def prune(res, P, F, lam, mu, N0, keep_thresh=1e-4, base=None):
    cP, cF = fp.coef_maxN(res, lam, mu, N0)
    dP = cP @ lp2.phys_rows(P); dF = cF @ lp2.four_rows(F)
    nP = len(P)
    xP = res.x[:nP]; xF = res.x[nP:nP + len(F)]
    kP = (xP > 0) | (dP < keep_thresh); kF = (xF > 0) | (dF < keep_thresh)
    P, F = P[kP], F[kF]
    if base is not None:
        P = np.unique(np.round(np.vstack([P, base[0]]), 12), axis=0); F = np.unique(np.round(np.vstack([F, base[1]]), 12), axis=0)
    return P, F


def cg_f(lam, mu, h, P, F, U, lowA=None, maxit=300, keep=300):
    for it in range(maxit):
        res = solve_maxN_scaled(lam, mu, lp2.phys_rows(P), lp2.four_rows(F), N0=U)
        if res is None:
            return -np.inf, None, P, F, None
        cP, cF = fp.coef_maxN(res, lam, mu, U)
        nF, gF = fp.price_four_fast(cF, lam, mu, h, keep, tol=1e-10)
        nP, gP = fp.price_phys_fast(cP, lam, mu, h, lowA, keep=keep, tol=1e-10)
        if len(nF) == 0 and len(nP) == 0:
            return -res.fun, res, P, F, (gF, gP)
        n0 = len(F) + len(P)
        if len(nF): F = np.unique(np.round(np.vstack([F, nF]), 12), axis=0)
        if len(nP): P = np.unique(np.round(np.vstack([P, nP]), 12), axis=0)
        if len(F) + len(P) == n0:
            return -res.fun, res, P, F, (gF, gP)
    raise RuntimeError('maxit')


def nstar(lam, mu, h, P, F, lo, hi, lowA=None, tol=1e-7, base=None):
    """bisection on U with T(U) = [f(U) >= U]; base = (Pbase, Fbase) always kept in the pool."""
    if base is not None:
        P = np.unique(np.round(np.vstack([P, base[0]]), 12), axis=0); F = np.unique(np.round(np.vstack([F, base[1]]), 12), axis=0)
    f, res, P, F, g = cg_f(lam, mu, h, P, F, lo, lowA)
    if not (f >= lo - 1e-12):
        return None, P, F, ('T(lo) false', lo, f)
    best_lower = f
    P, F = prune(res, P, F, lam, mu, lo, base=base)
    while hi - lo > tol:
        m = 0.5 * (lo + hi)
        f, res, P, F, g = cg_f(lam, mu, h, P, F, m, lowA)
        if f >= m:
            lo = m; best_lower = max(best_lower, f)
            P, F = prune(res, P, F, lam, mu, m, base=base)
        else:
            hi = m
    return (lo, hi, best_lower), P, F, g


def maxN_noP1(lam, mu, h, P, F, lowA=None, maxit=300, keep=300):
    for it in range(maxit):
        res = solve_maxN_scaled(lam, mu, lp2.phys_rows(P), lp2.four_rows(F), N0=None)
        cP, cF = fp.coef_maxN(res, lam, mu, None)
        nF, gF = fp.price_four_fast(cF, lam, mu, h, keep, tol=1e-10)
        nP, gP = fp.price_phys_fast(cP, lam, mu, h, lowA, keep=keep, tol=1e-10)
        if len(nF) == 0 and len(nP) == 0:
            return -res.fun, res, P, F
        n0 = len(F) + len(P)
        if len(nF): F = np.unique(np.round(np.vstack([F, nF]), 12), axis=0)
        if len(nP): P = np.unique(np.round(np.vstack([P, nP]), 12), axis=0)
        if len(F) + len(P) == n0:
            return -res.fun, res, P, F
    raise RuntimeError('maxit')
