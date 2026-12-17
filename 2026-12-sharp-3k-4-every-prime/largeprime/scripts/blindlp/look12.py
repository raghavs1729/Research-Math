import numpy as np, lp2, fastprice as fp
lam, mu = 1.0, 2.0
P = lp2.build_phys(lam, mu, 1/40); F = lp2.build_four(lam, mu, 1/40)
Pr, Fr = lp2.phys_rows(P), lp2.four_rows(F)
for N0 in [None]:
    res, _ = lp2.solve_maxN(lam, mu, Pr, Fr, N0=N0)
    N = -res.fun; x = res.x; nP = len(P); nu = x[:nP]/N; om = x[nP:nP+len(F)]
    print("maxN noP1 at 1/40:", N, " nu(all) =", nu.sum())
    for i in np.where(nu > 1e-9)[0]:
        s,a,b,fS,fA,fB = P[i]; typ = 'S' if fA+fB==0 else ('AB' if fA and fB else ('A' if fA else 'B'))
        print(f"   phys sigma={s:.4f} al={a:.4f} be={b:.4f} {typ:2s} mass={nu[i]:.5f}")
    for j in np.where(om > 1e-9)[0]:
        print(f"   four s={F[j,0]:.4f} x={F[j,1]:.4f} z={F[j,2]:.4f} mass={om[j]:.5f}")
    print("  duals ub", np.round(res.ineqlin.marginals,6), "eq", np.round(res.eqlin.marginals,6))
