import numpy as np, time, sys, json
import lp2, cg

lam, mu = float(sys.argv[1]), float(sys.argv[2])
variant = sys.argv[3] if len(sys.argv) > 3 else 'full'
lowA = lam if variant == 'weak' else None
tag = f"{lam}_{mu}_{variant}"
out = dict(lam=lam, mu=mu, variant=variant, scan=None, brute={}, cg={})

def log(*a):
    print(*a, flush=True)

# 1. coarse scan (1/20) of feasibility in N, to see the feasible set and find a bracket
h = 1 / 20
P = lp2.build_phys(lam, mu, h, lowA=lowA); F = lp2.build_four(lam, mu, h)
Pr, Fr = lp2.phys_rows(P), lp2.four_rows(F)
Ns = np.arange(0.5, 40.01, 0.5)
feas = [lp2.feasible(N, lam, mu, Pr, Fr)[0] for N in Ns]
fN = [float(N) for N, f in zip(Ns, feas) if f]
out['scan'] = dict(grid='1/20', N_feasible_min=min(fN) if fN else None, N_feasible_max=max(fN) if fN else None,
                   contiguous=bool(fN) and len(fN) == round((max(fN) - min(fN)) / 0.5) + 1)
log(tag, "scan 1/20 over N in [0.5,40] step .5: feasible N from", out['scan'])

# 2. brute-force bisection on full nested grids
for n in [10, 20, 40]:
    h = 1 / n
    t = time.time()
    P = lp2.build_phys(lam, mu, h, lowA=lowA); F = lp2.build_four(lam, mu, h)
    Pr, Fr = lp2.phys_rows(P), lp2.four_rows(F)
    res, _ = lp2.solve_maxN(lam, mu, Pr, Fr)
    Nm = -res.fun
    hi = Nm + 1e-3
    lo = max(fN) - 1.0 if fN else 1.0
    lo = min(lo, Nm - 0.5)
    br, err = lp2.bisect(lam, mu, Pr, Fr, lo, hi, tol=1e-7)
    T = time.time() - t
    out['brute'][n] = dict(nP=int(P.shape[0]), nF=int(F.shape[0]), maxN_noP1=Nm,
                          bisect=br, err=str(err), time=T)
    log(tag, f"h=1/{n}: nP={P.shape[0]} nF={F.shape[0]} maxN(no P1)={Nm:.7f} bisection N* in {br} {err or ''} [{T:.1f}s]")

# 3. column generation on finer grids
for n in [80, 160, 320]:
    t = time.time()
    Nm, res, P, F, Tcg = cg.cg(lam, mu, 1 / 10, 1 / n, lowA=lowA)
    Pr, Fr = lp2.phys_rows(P), lp2.four_rows(F)
    br, err = lp2.bisect(lam, mu, Pr, Fr, Nm - 0.05, Nm + 1e-3, tol=1e-7)
    T = time.time() - t
    out['cg'][n] = dict(ncolsP=int(P.shape[0]), ncolsF=int(F.shape[0]), maxN_noP1=Nm, bisect=br, err=str(err), time=T)
    log(tag, f"h=1/{n} (CG, exact over full grid for maxN): maxN={Nm:.8f}; bisection(P1) on generated cols: {br} {err or ''} [{T:.1f}s]")

json.dump(out, open(f"res_{tag}.json", "w"), indent=1, default=str)
log(tag, "DONE")
