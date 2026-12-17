import numpy as np, time
import lp2, blindlp
lam, mu = 1.0, 1.0
for n in [10, 20]:
    h = 1/n
    P = lp2.build_phys(lam, mu, h); F = lp2.build_four(lam, mu, h)
    Pr = lp2.phys_rows(P); Fr = lp2.four_rows(F)
    P0 = blindlp.build_phys(lam, mu, h); F0 = blindlp.build_four(lam, mu, h)
    print("sizes new", P.shape[0], F.shape[0], "old", len(P0['sig']), len(F0['s']))
    # same point sets?
    a = set(map(tuple, np.round(P,9))); b = set(zip(*[np.round(P0[k],9) for k in ['sig','alp','bet','fS','fA','fB']]))
    print(" phys sets equal:", a == b)
    a = set(map(tuple, np.round(F,9))); b = set(zip(*[np.round(F0[k],9) for k in ['s','x','z']]))
    print(" four sets equal:", a == b)
    res, _ = lp2.solve_maxN(lam, mu, Pr, Fr); print(" maxN", -res.fun)
    br, err = lp2.bisect(lam, mu, Pr, Fr, 10.0, 20.0); print(" bisect", br, err)
    # reduced costs check
    dP, dF = lp2.reduced_costs_maxN(res, lam, mu, Pr, Fr)
    print(" min reduced cost on own columns", dP.min(), dF.min())
