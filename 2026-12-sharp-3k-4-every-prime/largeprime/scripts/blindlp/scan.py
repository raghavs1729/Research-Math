import numpy as np, time, sys
from blindlp import *
lam, mu = float(sys.argv[1]), float(sys.argv[2]); h = 1.0/int(sys.argv[3])
t=time.time()
P = build_phys(lam, mu, h); F = build_four(lam, mu, h)
Pc = phys_cols(P); Fc = four_cols(F)
print("nP", Pc.shape[1], "nF", Fc.shape[1], "build", round(time.time()-t,2))
for N in np.arange(2.0, 30.01, 1.0):
    t=time.time(); f, res = feasible(N, lam, mu, Pc, Fc)
    print(f"N={N:5.2f} feasible={f} status={res.status} {time.time()-t:.2f}s", flush=True)
t=time.time(); r = maxN(lam, mu, Pc, Fc); print("maxN LP:", r.status, -r.fun if r.status==0 else None, f"{time.time()-t:.2f}s")
