import numpy as np, sys, lp2
lam, mu, variant = float(sys.argv[1]), float(sys.argv[2]), sys.argv[3]
tag = f"{lam}_{mu}_{variant}"
P = np.load(f"pool_{tag}_P.npy"); F = np.load(f"pool_{tag}_F.npy")
res, _ = lp2.solve_maxN(lam, mu, lp2.phys_rows(P), lp2.four_rows(F))
N = -res.fun; x = res.x; nP = len(P)
nu = x[:nP] / N; om = x[nP:nP+len(F)]
print(f"{tag}: maxN={N:.8f}; physical mass nu(all)={nu.sum():.5f} (P1 needs <= N)")
print(" physical atoms (sigma, alpha, beta, type, mass nu):")
for i in np.where(nu > 1e-9)[0]:
    s, a, b, fS, fA, fB = P[i]; typ = 'S' if fA+fB==0 else ('AB' if fA and fB else ('A' if fA else 'B'))
    print(f"   sigma={s:.5f} alpha={a:.5f} beta={b:.5f} type={typ:2s} mass={nu[i]:.6f}")
print(" Fourier atoms (s, x, z, mass omega; region I: s+x<=mu+1, II: s+z<=lam+1):")
for j in np.where(om > 1e-9)[0]:
    s, xx, z = F[j]
    reg = ('I' if s + xx <= mu + 1 + 1e-9 else '') + ('II' if s + z <= lam + 1 + 1e-9 else '')
    print(f"   s={s:.5f} x={xx:.5f} z={z:.5f} mass={om[j]:.6f} region={reg}")
sb = lam+mu+1
Q = lp2.four_rows(F) @ om
print(f" slack of Parseval (dust share): s^2 {N*sb-sb**2-Q[0]:.5f} of {N*sb-sb**2:.5f}; x^2 {N*lam-lam**2-Q[1]:.5f} of {N*lam-lam**2:.5f}; z^2 {N*mu-mu**2-Q[2]:.5f} of {N*mu-mu**2:.5f}")
print(" duals (ub: P3a,P3b,Q1,Q2,Q3,C):", np.round(res.ineqlin.marginals, 6))
print(" duals (eq: Ea,Eb,Es,F1..F6):", np.round(res.eqlin.marginals, 6))
