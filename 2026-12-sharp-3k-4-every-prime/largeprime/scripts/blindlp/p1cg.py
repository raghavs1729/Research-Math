"""Exact fine-grid bisection WITH P1, via phase-1 column generation at each fixed N.
At fixed N: min sum(artificials) s.t. constraints (+artificials) over the column pool;
price every column of the fine grid with the phase-1 duals; add negative-reduced-cost columns;
when none is left, the phase-1 value is the exact phase-1 optimum over the full fine grid:
  value <= ftol  -> feasible at N ; value > ftol and no improving column -> infeasible at N."""
import numpy as np, scipy.sparse as sp, time, sys
from scipy.optimize import linprog
import lp2, cg as cgm


def phase1(N, lam, mu, P, F, dust=True):
    Pr, Fr = lp2.phys_rows(P), lp2.four_rows(F)
    ubP, ubF, eqP, eqF = lp2.blocks_fixedN(N, Pr, Fr, dust)
    b_ub, b_eq = lp2.rhs_fixedN(N, lam, mu, dust)
    mu_, me = ubP.shape[0], eqP.shape[0]
    n = ubP.shape[1] + ubF.shape[1]
    # artificials: one per ub row (subtract), two per eq row
    A_ub = sp.hstack([sp.csr_matrix(np.hstack([ubP, ubF])), -sp.identity(mu_), sp.csr_matrix((mu_, 2 * me))])
    A_eq = sp.hstack([sp.csr_matrix(np.hstack([eqP, eqF])), sp.csr_matrix((me, mu_)), sp.identity(me), -sp.identity(me)])
    c = np.concatenate([np.zeros(n), np.ones(mu_ + 2 * me)])
    res = linprog(c, A_ub=A_ub.tocsr(), b_ub=b_ub, A_eq=A_eq.tocsr(), b_eq=b_eq, bounds=(0, None),
                  method='highs', options=lp2.HOPTS)
    assert res.status == 0, res.message
    return res


def redcost_fixedN(res, N, Pcand, Fcand, dust=True):
    y_ub = res.ineqlin.marginals; y_eq = res.eqlin.marginals
    Pr = lp2.phys_rows(Pcand) if len(Pcand) else np.zeros((12, 0))
    Fr = lp2.four_rows(Fcand) if len(Fcand) else np.zeros((10, 0))
    ubP, ubF, eqP, eqF = lp2.blocks_fixedN(N, Pr, Fr, dust)
    dP = -(ubP.T @ y_ub + eqP.T @ y_eq)
    dF = -(ubF.T @ y_ub + eqF.T @ y_eq)
    return dP, dF


def four_chunks(lam, mu, hf, smax=None):
    smax = smax or lp2.smax_default(lam, mu)
    xg = lp2.dedupe_sorted(np.concatenate([lp2.kgrid(0, lam, hf), [lam]]))
    zg = lp2.dedupe_sorted(np.concatenate([lp2.kgrid(0, mu, hf), [mu]]))
    for x in xg:
        Z = zg
        SM = smax(x + 0 * Z, Z)
        nmax = int(np.floor(SM.max() / hf + 1e-9))
        ks = np.arange(0, nmax + 1) * hf
        Sg = ks[None, :] + 0 * Z[:, None]
        mask = Sg < SM[:, None] - 1e-10
        S1 = Sg[mask]; Z1 = np.repeat(Z, mask.sum(1))
        S = np.concatenate([S1, SM]); Za = np.concatenate([Z1, Z]); Xa = x + 0 * S
        k = ~((S == 0) & (Xa == 0) & (Za == 0))
        yield np.column_stack([S[k], Xa[k], Za[k]])


def feasible_cg(N, lam, mu, P, F, hf, lowA=None, ftol=1e-9, keep=300, maxit=100, dust=True):
    for it in range(maxit):
        res = phase1(N, lam, mu, P, F, dust)
        v = res.fun
        if v <= ftol:
            return True, P, F, v, it
        newF, newP = [], []
        for Fc in four_chunks(lam, mu, hf):
            _, dF = redcost_fixedN(res, N, np.zeros((0, 6)), Fc, dust)
            sel = dF < -1e-11
            if sel.any():
                newF.append((dF[sel], Fc[sel]))
        for Pc in cgm.phys_chunks(lam, mu, hf, lowA):
            dP, _ = redcost_fixedN(res, N, Pc, np.zeros((0, 3)), dust)
            sel = dP < -1e-11
            if sel.any():
                newP.append((dP[sel], Pc[sel]))
        if not newF and not newP:
            return False, P, F, v, it
        if newF:
            d = np.concatenate([a for a, _ in newF]); pts = np.vstack([b for _, b in newF])
            F = np.unique(np.round(np.vstack([F, pts[np.argsort(d)[:keep]]]), 12), axis=0)
        if newP:
            d = np.concatenate([a for a, _ in newP]); pts = np.vstack([b for _, b in newP])
            P = np.unique(np.round(np.vstack([P, pts[np.argsort(d)[:keep]]]), 12), axis=0)
    raise RuntimeError("maxit")


def bisect_cg(lam, mu, hf, lo, hi, lowA=None, tol=1e-6, P=None, F=None, verbose=False, dust=True):
    if P is None:
        P = lp2.build_phys(lam, mu, 1 / 10, lowA=lowA); F = lp2.build_four(lam, mu, 1 / 10)
    f, P, F, v, _ = feasible_cg(lo, lam, mu, P, F, hf, lowA, dust=dust)
    assert f, ("lo not feasible", lo, v)
    f, P, F, v, _ = feasible_cg(hi, lam, mu, P, F, hf, lowA, dust=dust)
    assert not f, ("hi feasible", hi)
    while hi - lo > tol:
        m = 0.5 * (lo + hi)
        f, P, F, v, it = feasible_cg(m, lam, mu, P, F, hf, lowA, dust=dust)
        if verbose:
            print(f"    N={m:.8f} feasible={f} phase1={v:.2e} cgits={it} pool={len(P)}+{len(F)}", flush=True)
        if f: lo = m
        else: hi = m
    return lo, hi, P, F


if __name__ == '__main__':
    lam, mu, n = float(sys.argv[1]), float(sys.argv[2]), int(sys.argv[3])
    lowA = lam if (len(sys.argv) > 4 and sys.argv[4] == 'weak') else None
    t = time.time()
    Nm, res, P, F, T = cgm.cg(lam, mu, 1 / 10, 1 / n, lowA=lowA)
    lo, hi, P, F = bisect_cg(lam, mu, 1 / n, Nm - 0.6, Nm + 1e-4, lowA=lowA, tol=1e-6, P=P, F=F)
    print(f"({lam},{mu}) {'weak' if lowA else 'full'} h=1/{n}: maxN(noP1)={Nm:.8f}  N*(P1, exact fine grid) in [{lo:.8f},{hi:.8f}]  [{time.time()-t:.1f}s]")
