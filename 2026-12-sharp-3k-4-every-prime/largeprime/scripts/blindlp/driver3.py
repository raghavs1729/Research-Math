"""For (lam,mu,variant): exact N* (with P1) on nested grids h=1/10..1/1280 by bisection,
using phase-1 column generation with exact grid pricing (fast). Also max-N (no P1) per grid."""
import numpy as np, time, sys, json
import lp2, fastprice as fp

lam, mu = float(sys.argv[1]), float(sys.argv[2])
variant = sys.argv[3] if len(sys.argv) > 3 else 'full'
grids = [int(v) for v in (sys.argv[4] if len(sys.argv) > 4 else '10,20,40,80,160,320,640,1280').split(',')]
lowA = lam if variant == 'weak' else None
tag = f"{lam}_{mu}_{variant}"
out = dict(lam=lam, mu=mu, variant=variant, grids={})
P = lp2.build_phys(lam, mu, 1 / 10, lowA=lowA); F = lp2.build_four(lam, mu, 1 / 10)
lo_prev = None
for n in grids:
    h = 1 / n
    t = time.time()
    Nm, res, P, F = fp.cg_maxN(lam, mu, h, P, F, lowA=lowA)
    t_max = time.time() - t
    if Nm >= 999:
        print(tag, f"1/{n}: max-N LP unbounded (hit cap)", flush=True)
        out['grids'][n] = dict(maxN=Nm)
        continue
    lo = lo_prev if lo_prev is not None else min(5.0, Nm - 0.5)
    hi = Nm + 1e-6
    br, err, P, F = fp.bisect_cg(lam, mu, h, lo, hi, P, F, lowA=lowA, tol=1e-7)
    T = time.time() - t
    if br is None:
        print(tag, f"1/{n}: bisection failed {err}", flush=True)
        out['grids'][n] = dict(maxN=Nm, err=str(err)); continue
    lo_prev = br[0]
    out['grids'][n] = dict(maxN_noP1=Nm, Nstar=br, P1_binding=bool(br[1] < Nm - 1e-6), pool=(len(P), len(F)),
                           t_maxN=t_max, t_total=T)
    print(tag, f"h=1/{n}: N* in [{br[0]:.7f},{br[1]:.7f}]  maxN(noP1)={Nm:.7f}  P1 binding={br[1] < Nm - 1e-6}  pool={len(P)}+{len(F)}  [{T:.1f}s]", flush=True)
np.save(f"pool_{tag}_P.npy", P); np.save(f"pool_{tag}_F.npy", F)
json.dump(out, open(f"res3_{tag}.json", "w"), indent=1, default=str)
print(tag, "DONE", flush=True)
