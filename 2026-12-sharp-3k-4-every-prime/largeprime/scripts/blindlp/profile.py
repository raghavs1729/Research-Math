import numpy as np, time, lp2, fp2, sys
variant = sys.argv[1]
for mu in [1.0, 1.001, 1.005, 1.01, 1.02, 1.03, 1.05, 1.1]:
    lam = 1.0; lowA = lam if variant == 'weak' else None
    P = lp2.build_phys(lam, mu, 1/10, lowA=lowA); F = lp2.build_four(lam, mu, 1/10)
    lo = 5.0; out = []
    for n in [40, 160, 640]:
        Nm, res, P, F = fp2.maxN_noP1(lam, mu, 1/n, P, F, lowA=lowA)
        r, P, F, info = fp2.nstar(lam, mu, 1/n, P, F, lo, Nm + 1e-6, lowA=lowA)
        lo = r[0]; out.append(r[0])
    print(f"{variant} (1,{mu}): N* at 1/40,1/160,1/640 = " + ", ".join(f"{v:.6f}" for v in out), flush=True)
