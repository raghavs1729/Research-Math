import numpy as np, scipy.sparse as sp, lp2, fp2, fastprice as fp
from scipy.optimize import linprog
lam, mu = 1.0, 2.0; lowA = None
P = lp2.build_phys(lam, mu, 1/10); F = lp2.build_four(lam, mu, 1/10); base = (P.copy(), F.copy())
r, P, F, info = fp2.nstar(lam, mu, 1/320, P, F, 10.2, 10.40, tol=1e-6, base=base)
print("1/320 N*", r)
U = r[0]; h = 1/640
# replicate cg_f at 1/640 but catch failure
for it in range(100):
    A_ub, b_ub, A_eq, b_eq = lp2.maxN_matrices(lam, mu, lp2.phys_rows(P), lp2.four_rows(F), U)
    try:
        res = fp2.solve_maxN_scaled(lam, mu, lp2.phys_rows(P), lp2.four_rows(F), N0=U)
    except AssertionError as e:
        print("FAILED at it", it, "pool", len(P), len(F)); break
    cP, cF = fp.coef_maxN(res, lam, mu, U)
    nF, gF = fp.price_four_fast(cF, lam, mu, h, 300, tol=1e-10)
    nP, gP = fp.price_phys_fast(cP, lam, mu, h, lowA, keep=300, tol=1e-10)
    print(" it", it, "N", -res.fun, "add", len(nF), len(nP), "min red", gF, gP, " |duals| max", np.abs(res.ineqlin.marginals).max(), np.abs(res.eqlin.marginals).max(), flush=True)
    if len(nF) == 0 and len(nP) == 0: print("converged"); break
    F = np.unique(np.round(np.vstack([F, nF]), 12), axis=0) if len(nF) else F
    P = np.unique(np.round(np.vstack([P, nP]), 12), axis=0) if len(nP) else P
np.save("fail_P.npy", P); np.save("fail_F.npy", F); np.save("fail_U.npy", np.array([U]))
# try variants
A_ub, b_ub, A_eq, b_eq = lp2.maxN_matrices(lam, mu, lp2.phys_rows(P), lp2.four_rows(F), U)
n = A_ub.shape[1]; c = np.zeros(n); c[-1] = -1
su = 1/np.abs(A_ub).max(1); se = 1/np.abs(A_eq).max(1)
for name, (Au, bu, Ae, be) in {"raw": (A_ub, b_ub, A_eq, b_eq), "rowscaled": (A_ub*su[:,None], b_ub*su, A_eq*se[:,None], b_eq*se)}.items():
    for meth in ['highs', 'highs-ds', 'highs-ipm']:
        for tol in [1e-7, 1e-9, 1e-10]:
            for pre in [True, False]:
                rr = linprog(c, A_ub=sp.csr_matrix(Au), b_ub=bu, A_eq=sp.csr_matrix(Ae), b_eq=be, bounds=[(0,None)]*(n-1)+[(0,1e3)],
                             method=meth, options=dict(presolve=pre, primal_feasibility_tolerance=tol, dual_feasibility_tolerance=tol))
                print(f"  {name:9s} {meth:9s} tol={tol:.0e} presolve={pre}: status {rr.status} N={-rr.fun if rr.status==0 else None}")
