# Compare T(U)-bisection with the brute-force full-grid phase-1 bisection on grids where the latter is exact
import numpy as np, time, lp2, fp2
ref = {(1.0,1.0):{10:15.1982841,20:15.4987665,40:15.5499582}, (1.0,1.2):{10:14.0870460,20:14.2406251,40:14.2783581},
       (1.25,1.25):{10:10.3979840,20:10.4905255,40:10.5140041}, (1.0,1.05):{10:13.5490721,20:14.1802792,40:15.1860482},
       (1.0,2.0):{10:8.3914283,20:9.4288072,40:10.2002013}}
for (lam,mu), d in ref.items():
    P = lp2.build_phys(lam, mu, 1/10); F = lp2.build_four(lam, mu, 1/10)
    lo = 5.0
    for n in [10, 20, 40]:
        t = time.time()
        Nm, res, P, F = fp2.maxN_noP1(lam, mu, 1/n, P, F)
        r, P, F, info = fp2.nstar(lam, mu, 1/n, P, F, lo, Nm + 1e-6)
        lo = r[0]
        print(f"({lam},{mu}) 1/{n}: T-bisection N* in [{r[0]:.7f},{r[1]:.7f}] (f(lo)={r[2]:.7f}); ref {d[n]:.7f}; maxN noP1 {Nm:.7f} [{time.time()-t:.1f}s]", flush=True)
