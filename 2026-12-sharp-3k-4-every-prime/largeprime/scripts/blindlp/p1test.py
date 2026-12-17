# validate p1cg against brute-force bisection on full grids (1/10, 1/20)
import numpy as np, time, lp2, p1cg
for (lam, mu) in [(1.0, 1.05), (1.25, 1.25), (1.0, 1.0)]:
    for n in [10, 20]:
        t = time.time()
        lo, hi, P, F = p1cg.bisect_cg(lam, mu, 1/n, 8.0, 16.0, tol=1e-7)
        print(f"({lam},{mu}) 1/{n}: p1cg bisection [{lo:.7f},{hi:.7f}] pool {len(P)}+{len(F)} [{time.time()-t:.1f}s]", flush=True)
