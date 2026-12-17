import numpy as np, lp2, fp2, contcg2 as cc
lam = mu = 1.0
P = np.load("pool4_1.0_1.0_full_P.npy"); F = np.load("pool4_1.0_1.0_full_F.npy")
N, res, P, F, mF, mP = cc.cont_cg(lam, mu, P, F, None, None)
yu, ye = res.ineqlin.marginals, res.eqlin.marginals     # ub: P3a,P3b,Q1,Q2,Q3,C ; eq: Ea,Eb,Es,F1..F6
s = ye[3]
print(f"continuum N = {N:.8f}")
print("LP optimal dual, normalised so that the s^4 (F1) multiplier = 1, vs Theorem 1 (c0=1/50):")
rows = [("F1 s^4 <-> sigma^2", ye[3]/s, 1), ("F2 s^2x^2 <-> sigma alpha", ye[4]/s, 2), ("F3 s^2z^2 <-> sigma beta", ye[5]/s, 2),
        ("F4 x^4 <-> alpha^2", ye[6]/s, -9), ("F5 z^4 <-> beta^2", ye[7]/s, -9), ("F6 x^2z^2 <-> alpha beta", ye[8]/s, 6),
        ("C  sxz (Re ABS)", -yu[5]/s, 6.5), ("Q1 s^2 Parseval", -yu[2]/s, 4.5-0.02), ("Q2 x^2 Parseval", -yu[3]/s, 0), ("Q3 z^2 Parseval", -yu[4]/s, 0),
        ("P3a |S-S|<=4|A-A|+W", -yu[0]/s, 1/9), ("P3b |S-S|<=4|B-B|+W", -yu[1]/s, 0),
        ("E_alpha", ye[0]/s, 10/3), ("E_beta", ye[1]/s, 10/3), ("E_sigma", ye[2]/s, 2/3)]
for name, v, t in rows:
    print(f"   {name:28s} LP {v:+.6f}    Thm1 {t:+.6f}")
