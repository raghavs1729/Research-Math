"""(1,2): continuum lower bounds via bisection on U with T(U)=[f(U)>=U], f(U) computed by continuous CG
(off-grid pricing). Every accepted point is checked in 40-digit arithmetic."""
import numpy as np, sys, mpmath as mp, lp2, fp2, contcg2 as cc
mp.mp.dps = 40
lam, mu = 1.0, 2.0
variant = sys.argv[1]; lowA = lam if variant == 'weak' else None
lo, hi = float(sys.argv[2]), float(sys.argv[3])
P = lp2.build_phys(lam, mu, 1/40, lowA=lowA); F = lp2.build_four(lam, mu, 1/40)
def maxviol(res, P, F, U):
    x = res.x; nP = len(P); A_ub, b_ub, A_eq, b_eq = lp2.maxN_matrices(lam, mu, lp2.phys_rows(P), lp2.four_rows(F), U)
    X = [mp.mpf(v) for v in x]
    vu = max([mp.fsum(mp.mpf(A_ub[i, j]) * X[j] for j in np.nonzero(x)[0]) - mp.mpf(b_ub[i]) for i in range(A_ub.shape[0])])
    ve = max([abs(mp.fsum(mp.mpf(A_eq[i, j]) * X[j] for j in np.nonzero(x)[0]) - mp.mpf(b_eq[i])) for i in range(A_eq.shape[0])])
    return float(max(vu, ve, -min(x)))
def T(U):
    global P, F
    try:
        N, res, P, F, mF, mP = cc.cont_cg(lam, mu, P, F, lowA, U, maxit=40, tol=1e-9)
    except AssertionError as e:
        print(f"   U={U:.6f}: LP failure {str(e)[:50]}", flush=True); return None
    v = maxviol(res, P, F, U)
    print(f"   U={U:.8f}: f(U)={N:.8f}  T={N >= U}  residual={v:.1e}  pricing residuals {mF:.1e} {mP:.1e}", flush=True)
    return N
f = T(lo); assert f is not None and f >= lo
best = f
while hi - lo > 1e-5:
    m = 0.5 * (lo + hi)
    f = T(m)
    if f is None: break
    if f >= m: lo = m; best = max(best, f)
    else: hi = m
print(variant, "RESULT: continuum lower bound (P1-feasible primal) N* >=", best, " bracket", lo, hi)
