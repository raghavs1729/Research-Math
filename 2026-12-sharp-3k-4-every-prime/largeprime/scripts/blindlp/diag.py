import numpy as np, lp2, fp2
for lam in [1.0001, 1.001]:
    mu = lam
    P = lp2.build_phys(lam, mu, 1/10); F = lp2.build_four(lam, mu, 1/10); base = (P.copy(), F.copy())
    lo = 6.0; out = []
    for n in [160, 640, 2560]:
        Nm, res, P, F = fp2.maxN_noP1(lam, mu, 1/n, P, F)
        r, P, F, info = fp2.nstar(lam, mu, 1/n, P, F, lo, Nm + 1e-6, tol=1e-8, base=base)
        lo = r[0]; out.append(round(r[0], 6))
    print(f"({lam},{mu}): N* at 1/160,1/640,1/2560 = {out}", flush=True)
