import numpy as np, mpmath as mp, lp2, fp2, fastprice as fp, contcg2 as cc
mp.mp.dps = 40
lam, mu = 1.0, 1.0; sb = 3.0
P = np.load("pool4_1.0_1.0_full_P.npy"); F = np.load("pool4_1.0_1.0_full_F.npy")
N, res, P, F, mF, mP = cc.cont_cg(lam, mu, P, F, None, None, verbose=False)
x = res.x; nP = len(P); nuP = x[:nP]; om = x[nP:nP+len(F)]; Nv = x[-1]
print("continuum LP N =", repr(N), " N var =", repr(Nv))
# (a) primal residuals in 40-digit arithmetic, using the float atoms/masses as exact numbers
supP = np.where(nuP > 0)[0]; supF = np.where(om > 0)[0]
Nm = mp.mpf(Nv)
def phys_vec(p):
    s, a, b, fS, fA, fB = [mp.mpf(v) for v in p]
    return [1, fS-4*fA, fS-4*fB, a, b, s, s*s, s*a, s*b, a*a, b*b, a*b]
def four_vec(f):
    s, X, z = [mp.mpf(v) for v in f]
    return [s*s, X*X, z*z, s*X*z, s**4, s*s*X*X, s*s*z*z, X**4, z**4, X*X*z*z]
SP = [mp.mpf(0)]*12; SF = [mp.mpf(0)]*10
for i in supP:
    v = phys_vec(P[i]); w = mp.mpf(nuP[i]); SP = [SP[k] + w*v[k] for k in range(12)]
for j in supF:
    v = four_vec(F[j]); w = mp.mpf(om[j]); SF = [SF[k] + w*v[k] for k in range(10)]
L, M, S = mp.mpf(lam), mp.mpf(mu), mp.mpf(sb)
k0 = [S**4, S**2*L**2, S**2*M**2, L**4, M**4, L**2*M**2]
W = 3*(M-L+1)
res_ = {}
res_['P1 (nu(all) - N^2 <= 0)'] = SP[0] - Nm**2
res_['P3a <= 0'] = SP[1] - W*Nm; res_['P3b <= 0'] = SP[2] - W*Nm
res_['E_alpha =0'] = SP[3] - L**2*Nm; res_['E_beta =0'] = SP[4] - M**2*Nm; res_['E_sigma =0'] = SP[5] - S**2*Nm
res_['Q1 <= 0'] = SF[0] - (Nm*S - S**2); res_['Q2 <= 0'] = SF[1] - (Nm*L - L**2); res_['Q3 <= 0'] = SF[2] - (Nm*M - M**2)
res_['C >= 0'] = SF[3] - (Nm*L*M - L*M*S)
for i in range(6):
    res_[f'F{i+1} =0'] = SF[4+i] + k0[i] - SP[6+i]
for k, v in res_.items():
    print(f"   {k:28s} {mp.nstr(v, 5)}")
print("   min physical atom mass", nuP[supP].min(), " min Fourier atom mass", om[supF].min())
# (b) repaired dual: evaluate reduced costs at many random points (independent of the optimiser)
UB, info = cc.repaired_upper_bound(res, lam, mu, None, None)
print("repaired UB =", repr(UB), info)
cP, cF = fp.coef_maxN(res, lam, mu, None)
etaF, etaP = info['etaF'], info['etaP']
cF2 = cF.copy(); cF2[0:3] += etaF          # dF + etaF (s^2+x^2+z^2)
cP2 = cP.copy(); cP2[5] += etaP            # dP + etaP sigma
rng = np.random.default_rng(7)
n = 4_000_000
X = rng.uniform(0, lam, n); Z = rng.uniform(0, mu, n); T = rng.uniform(0, 1, n) ** rng.choice([1, 0.5, 2], n)
SM = np.maximum(mu + 1 - X, lam + 1 - Z); Sv = T * SM
dF = cF2 @ np.array([Sv*Sv, X*X, Z*Z, Sv*X*Z, Sv**4, Sv*Sv*X*X, Sv*Sv*Z*Z, X**4, Z**4, X*X*Z*Z])
print("   random Fourier points: min repaired reduced cost =", dF.min(), " (also boundary s=smax:",
      (cF2 @ np.array([SM*SM, X*X, Z*Z, SM*X*Z, SM**4, SM*SM*X*X, SM*SM*Z*Z, X**4, Z**4, X*X*Z*Z])).min(), ")")
for (fA, fB) in [(0,0), (1,0), (0,1), (1,1)]:
    al = rng.uniform(0, 1, n) * fA; be = rng.uniform(0, 1, n) * fB
    lo = np.where(fA + fB == 0, 0.0, np.maximum(np.where(fA, mu + 2*al, -1), np.where(fB, lam + 2*be, -1)))
    ok = lo <= sb
    sg = lo + rng.uniform(0, 1, n) * (sb - lo)
    sg = np.where(fA + fB == 0, np.maximum(sg, 1e-12), sg)
    d = cP2 @ np.array([1+0*sg, 1-4*fA+0*sg, 1-4*fB+0*sg, al, be, sg, sg*sg, sg*al, sg*be, al*al, be*be, al*be])
    print(f"   random physical points type fA={fA} fB={fB}: min repaired reduced cost = {d[ok].min():.3e}")
