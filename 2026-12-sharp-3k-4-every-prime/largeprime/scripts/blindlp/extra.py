import numpy as np, time, lp2, fp2, fastprice as fp
# (a) dust=False (Parseval as equalities) at (1,1), brute grids, P1 not binding at (1,1) for h<=1/20: use phase-1 bisection on full grid
for n in [20, 40]:
    P = lp2.build_phys(1, 1, 1/n); F = lp2.build_four(1, 1, 1/n)
    Pr, Fr = lp2.phys_rows(P), lp2.four_rows(F)
    br, err = lp2.bisect(1.0, 1.0, Pr, Fr, 10.0, 16.0, tol=1e-7, dust=False)
    br2, err2 = lp2.bisect(1.0, 1.0, Pr, Fr, 10.0, 16.0, tol=1e-7, dust=True)
    print(f"(1,1) 1/{n}: Parseval-as-equality N* = {br[0]:.7f}   vs with dust (<=) N* = {br2[0]:.7f}", flush=True)
# (b) extra points, T-bisection on grids 1/40, 1/160, 1/640
for (lam, mu) in [(1.01, 1.01), (1.05, 1.05), (1.1, 1.1), (1.02, 1.05), (1.05, 1.2), (1.0, 1.5)]:
    P = lp2.build_phys(lam, mu, 1/10); F = lp2.build_four(lam, mu, 1/10); base = (P.copy(), F.copy())
    lo = 6.0; out = []
    try:
        for n in [40, 160, 640]:
            Nm, res, P, F = fp2.maxN_noP1(lam, mu, 1/n, P, F)
            r, P, F, info = fp2.nstar(lam, mu, 1/n, P, F, lo, Nm + 1e-6, tol=1e-8, base=base)
            lo = r[0]; out.append(r[0])
    except AssertionError as e:
        out.append('LP failure')
    print(f"({lam},{mu}): N* at 1/40,1/160,1/640 = {out}", flush=True)
