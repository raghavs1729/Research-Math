import numpy as np, lp2, fp2
orig = lp2.maxN_matrices
def maxN_sharp(lam, mu, Pr, Fr, N0=None, dust=True):
    A_ub, b_ub, A_eq, b_eq = orig(lam, mu, Pr, Fr, N0, dust)
    off = 0 if N0 is None else 1
    A_ub = A_ub.copy(); A_ub[off + 1, -1] = -3 * (lam - mu + 1)     # P3b row: nu'(fS)-4nu'(fB) <= 3(a-b+r) N
    return A_ub, b_ub, A_eq, b_eq
for (lam, mu) in [(1.0, 1.05), (1.0, 1.2)]:
    for tag, fn in [('brief (3(b-a+r) for both)', orig), ('sharp B-version 3(a-b+r)', maxN_sharp)]:
        lp2.maxN_matrices = fn
        P = lp2.build_phys(lam, mu, 1/10); F = lp2.build_four(lam, mu, 1/10); base = (P.copy(), F.copy())
        lo = 6.0; out = []
        for n in [40, 160, 640]:
            Nm, res, P, F = fp2.maxN_noP1(lam, mu, 1/n, P, F)
            r, P, F, info = fp2.nstar(lam, mu, 1/n, P, F, lo, Nm + 1e-6, tol=1e-8, base=base)
            lo = r[0]; out.append(round(r[0], 6))
        print(f"({lam},{mu}) {tag}: N* at 1/40,1/160,1/640 = {out}", flush=True)
    lp2.maxN_matrices = orig
