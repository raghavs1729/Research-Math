import numpy as np, mpmath as mp, sys, lp2, fp2
mp.mp.dps = 40
lam, mu = 1.0, 2.0
variant = sys.argv[1]; lowA = lam if variant == 'weak' else None
grids = [int(v) for v in sys.argv[2].split(',')]
P = lp2.build_phys(lam, mu, 1/10, lowA=lowA); F = lp2.build_four(lam, mu, 1/10); base = (P.copy(), F.copy())
lo = 6.0; prevNm = 20.0
def check(res, P, F, U, label):
    x = res.x; nP = len(P); nuP = x[:nP]; om = x[nP:nP+len(F)]; Nv = mp.mpf(x[-1])
    L, M = mp.mpf(lam), mp.mpf(mu); S = L + M + 1; W = 3*(M-L+1)
    SP = [mp.mpf(0)]*12; SF = [mp.mpf(0)]*10
    neg = min(nuP.min(), om.min())
    for i in np.where(nuP != 0)[0]:
        s, a, b, fS, fA, fB = [mp.mpf(v) for v in P[i]]; w = mp.mpf(nuP[i])
        v = [1, fS-4*fA, fS-4*fB, a, b, s, s*s, s*a, s*b, a*a, b*b, a*b]
        SP = [SP[k] + w*v[k] for k in range(12)]
    for j in np.where(om != 0)[0]:
        s, X, z = [mp.mpf(v) for v in F[j]]; w = mp.mpf(om[j])
        v = [s*s, X*X, z*z, s*X*z, s**4, s*s*X*X, s*s*z*z, X**4, z**4, X*X*z*z]
        SF = [SF[k] + w*v[k] for k in range(10)]
    k0 = [S**4, S**2*L**2, S**2*M**2, L**4, M**4, L**2*M**2]
    viol = {
     'P1lin': SP[0] - mp.mpf(U)*Nv, 'P1true': SP[0] - Nv**2, 'P3a': SP[1] - W*Nv, 'P3b': SP[2] - W*Nv,
     'Ea': abs(SP[3] - L**2*Nv), 'Eb': abs(SP[4] - M**2*Nv), 'Es': abs(SP[5] - S**2*Nv),
     'Q1': SF[0] - (Nv*S - S**2), 'Q2': SF[1] - (Nv*L - L**2), 'Q3': SF[2] - (Nv*M - M**2), 'C': (Nv*L*M - L*M*S) - SF[3]}
    for i in range(6): viol[f'F{i+1}'] = abs(SF[4+i] + k0[i] - SP[6+i])
    worst = max((v, k) for k, v in viol.items() if k != 'P1true')
    print(f"  {label}: N={float(Nv):.8f} U={U:.8f}; max violation {mp.nstr(worst[0],3)} ({worst[1]}); P1true slack {mp.nstr(-viol['P1true'],4)}; min var {neg:.2e}; "
          f"max var {x[:-1].max():.3e}", flush=True)
for n in grids:
    try:
        Nm, res, P, F = fp2.maxN_noP1(lam, mu, 1/n, P, F, lowA=lowA); hi = Nm + 1e-6
        check(res, P, F, 1e9, f"1/{n} noP1 maxN")
    except AssertionError as e:
        Nm = float('nan'); hi = prevNm + 0.05; print(f"  1/{n}: noP1 failed")
    prevNm = Nm if Nm == Nm else prevNm
    r, P, F, info = fp2.nstar(lam, mu, 1/n, P, F, lo, hi, lowA=lowA, tol=1e-8, base=base)
    lo = r[0]
    f, res, P2, F2, g = fp2.cg_f(lam, mu, 1/n, P, F, lo, lowA)
    check(res, P2, F2, lo, f"1/{n} T-bisection lo")
