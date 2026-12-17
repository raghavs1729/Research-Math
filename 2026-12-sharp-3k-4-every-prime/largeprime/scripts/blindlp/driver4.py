"""Definitive grid runs: for each nested grid h=1/n, exact (CG, fast exact pricing) max-N without P1, and N* with P1
by bisection on U using T(U)=[f(U)>=U] (rows scaled). Chained pools; lo = previous grid's N* (monotone in nested grids)."""
import numpy as np, time, sys, json, lp2, fp2
lam, mu = float(sys.argv[1]), float(sys.argv[2])
variant = sys.argv[3]; lowA = lam if variant == 'weak' else None
grids = [int(v) for v in sys.argv[4].split(',')]
tag = f"{lam}_{mu}_{variant}"
P = lp2.build_phys(lam, mu, 1/10, lowA=lowA); F = lp2.build_four(lam, mu, 1/10)
base = (P.copy(), F.copy())
lo = 6.0; out = {}; prevNm = 20.0
for n in grids:
    t = time.time()
    try:
        Nm, res, P, F = fp2.maxN_noP1(lam, mu, 1/n, P, F, lowA=lowA)
        hi = Nm + 1e-6
    except AssertionError as e:
        print(tag, f"1/{n}: no-P1 max-N LP failed numerically ({str(e)[:60]}); using hi = prev maxN + 0.05", flush=True)
        Nm = float('nan'); hi = prevNm + 0.05
    prevNm = Nm if Nm == Nm else prevNm
    r, P, F, info = fp2.nstar(lam, mu, 1/n, P, F, lo, hi, lowA=lowA, tol=1e-8, base=base)
    T = time.time() - t
    if r is None:
        print(tag, f"1/{n}: FAILED {info}", flush=True); break
    lo = r[0]
    out[n] = dict(Nstar_lo=r[0], Nstar_hi=r[1], f_lo=r[2], maxN_noP1=Nm, P1_binding=bool(r[1] < Nm - 1e-7), pool=[len(P), len(F)], time=T)
    print(tag, f"h=1/{n}: N* in [{r[0]:.8f},{r[1]:.8f}]  maxN(noP1)={Nm:.8f}  P1 binding={r[1] < Nm - 1e-7}  pool={len(P)}+{len(F)}  [{T:.1f}s]", flush=True)
np.save(f"pool4_{tag}_P.npy", P); np.save(f"pool4_{tag}_F.npy", F)
json.dump(out, open(f"res4_{tag}.json", "w"), indent=1)
print(tag, "DONE", flush=True)
