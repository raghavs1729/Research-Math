import numpy as np, time, sys
from blindlp import *
lam, mu = float(sys.argv[1]), float(sys.argv[2])
weak = len(sys.argv) > 4 and sys.argv[4] == 'weak'
for n in [int(v) for v in sys.argv[3].split(',')]:
    h = 1.0/n
    t=time.time()
    P = build_phys(lam, mu, h, weak=weak); F = build_four(lam, mu, h)
    Pc = phys_cols(P); Fc = four_cols(F)
    tb = time.time()-t
    t=time.time(); r = maxN(lam, mu, Pc, Fc); tm = time.time()-t
    Nm = -r.fun
    # check P1 at the maxN solution: nu'(all)/N <= N ?
    x = r.x; nP = Pc.shape[1]; mass = x[:nP].sum()/Nm
    t=time.time(); lo, hi = bisect(lam, mu, Pc, Fc, 3.5, 20.0, tol=1e-6); tbis = time.time()-t
    print(f"h=1/{n}: nP={Pc.shape[1]} nF={Fc.shape[1]}  maxN-LP N*={Nm:.6f} (phys mass {mass:.3f}, {tm:.1f}s)  bisection N* in [{lo:.6f},{hi:.6f}] ({tbis:.1f}s)", flush=True)
