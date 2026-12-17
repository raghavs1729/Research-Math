# validate fast pricing vs brute-force pricing: same grid optimum (maxN) and same P1-bisection results
import numpy as np, time, lp2, fastprice as fp, cg as cgm, p1cg
for (lam, mu) in [(1.0, 1.0), (1.0, 1.2), (1.25, 1.25)]:
    for n in [40, 80]:
        h = 1/n
        P0 = lp2.build_phys(lam, mu, 1/10); F0 = lp2.build_four(lam, mu, 1/10)
        t = time.time(); Nf, res, P, F = fp.cg_maxN(lam, mu, h, P0, F0); t1 = time.time()-t
        t = time.time(); Nb, res2, Pb, Fb, _ = cgm.cg(lam, mu, 1/10, h); t2 = time.time()-t
        # full-grid check of the fast result: price whole grid brute force with the final duals
        _, gF = cgm.price_four_chunked(res, lam, mu, h); _, gP = cgm.price_phys(res, lam, mu, h)
        print(f"({lam},{mu}) 1/{n}: fast maxN={Nf:.9f} [{t1:.1f}s]  brute-pricing maxN={Nb:.9f} [{t2:.1f}s]  brute min redcost at fast duals: F {gF:.1e} P {gP:.1e}", flush=True)
# P1 bisection: fast vs p1cg (brute pricing) at 1/40
for (lam, mu) in [(1.0, 1.2), (1.25, 1.25)]:
    h = 1/40
    P0 = lp2.build_phys(lam, mu, 1/10); F0 = lp2.build_four(lam, mu, 1/10)
    t = time.time(); br, err, P, F = fp.bisect_cg(lam, mu, h, 10.0, 16.0, P0, F0); t1 = time.time()-t
    print(f"({lam},{mu}) 1/40 P1-bisection fast-CG: {br} {err} [{t1:.1f}s]  (brute full-grid bisection earlier: (1,1.2): 14.278358, (1.25,1.25): 10.514004)", flush=True)
