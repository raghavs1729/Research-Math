import numpy as np, sys, lp2, fp2
lam, mu = 1.0, 2.0
variant = sys.argv[1]; lowA = lam if variant == 'weak' else None
P = lp2.build_phys(lam, mu, 1/10, lowA=lowA); F = lp2.build_four(lam, mu, 1/10); base = (P.copy(), F.copy())
lo = 6.0
for n in [int(v) for v in sys.argv[2].split(',')]:
    r, P, F, info = fp2.nstar(lam, mu, 1/n, P, F, lo, 10.40, lowA=lowA, tol=1e-8, base=base)
    lo = r[0]
    f, res, P2, F2, g = fp2.cg_f(lam, mu, 1/n, P, F, lo, lowA)
    x = res.x; nP = len(P2); N = x[-1]; nu = x[:nP]/N; om = x[nP:nP+len(F2)]
    print(f"--- 1/{n}: N*={lo:.8f}  nu(all)={nu.sum():.5f}")
    for i in np.where(nu > 1e-9)[0]:
        s,a,b,fS,fA,fB = P2[i]; typ = 'S' if fA+fB==0 else ('AB' if fA and fB else ('A' if fA else 'B'))
        print(f"   phys sigma={s:.5f} al={a:.5f} be={b:.5f} {typ:2s} mass={nu[i]:.5f}")
    for j in np.where(om > 1e-9)[0]:
        s, X, z = F2[j]; reg = ('I' if s + X <= mu + 1 + 1e-9 else '') + ('II' if s + z <= lam + 1 + 1e-9 else '')
        print(f"   four s={s:.5f} x={X:.5f} z={z:.5f} mass={om[j]:.5f} {reg}")
