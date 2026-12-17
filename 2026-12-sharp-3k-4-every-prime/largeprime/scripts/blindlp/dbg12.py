import numpy as np, lp2, fp2, fastprice as fp
lam, mu = 1.0, 2.0
P = lp2.build_phys(lam, mu, 1/10); F = lp2.build_four(lam, mu, 1/10); base = (P.copy(), F.copy())
lo = 6.0
for n in [40, 160, 320]:
    try:
        Nm, res, P, F = fp2.maxN_noP1(lam, mu, 1/n, P, F); hi = Nm + 1e-6
    except AssertionError:
        hi = 10.36
    r, P, F, info = fp2.nstar(lam, mu, 1/n, P, F, lo, hi, tol=1e-8, base=base); lo = r[0]
    print(n, r)
U = lo
f, res, P, F, g = fp2.cg_f(lam, mu, 1/320, P, F, U)
N = -res.fun; nP = len(P); x = res.x; nu = x[:nP]/N; om = x[nP:nP+len(F)]
print("f(U)=", f, "U=", U, "nu(all)=", nu.sum())
for i in np.where(nu > 1e-10)[0]:
    s,a,b,fS,fA,fB = P[i]; typ = 'S' if fA+fB==0 else ('AB' if fA and fB else ('A' if fA else 'B'))
    print(f"   phys sigma={s:.5f} al={a:.5f} be={b:.5f} {typ:2s} mass={nu[i]:.6g}")
for j in np.where(om > 1e-10)[0]:
    print(f"   four s={F[j,0]:.5f} x={F[j,1]:.5f} z={F[j,2]:.5f} mass={om[j]:.6g}")
print(" duals ub", res.ineqlin.marginals, "\n duals eq", res.eqlin.marginals)
sb = lam+mu+1; Q = lp2.four_rows(F) @ om
print(" Parseval slacks:", N*sb-sb**2-Q[0], N*lam-lam**2-Q[1], N*mu-mu**2-Q[2], " C slack:", Q[3]-(N*lam*mu-lam*mu*sb))
