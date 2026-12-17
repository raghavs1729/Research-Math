import numpy as np, sys
from scipy.optimize import linprog
from fourier_lp2 import build
NAMES = ['a(alpha)','b(beta)','c(sigma)','P_s(s^2)','P_x(x^2)','P_z(z^2)','s4','s2x2','s2z2','x4','z4','x2z2','w','mass','cntA','cntB']
def matrices(lam, mu, N, g):
    S, P, F = build(lam, mu, N, g)
    sg, al, be = P.T; s, x, z, w = F.T
    W = 3*(mu - lam + 1)
    i_s, i_a, i_b = (sg > 0)*1.0, (al > 0)*1.0, (be > 0)*1.0
    Phys = np.column_stack([al, be, sg, 0*sg, 0*sg, 0*sg, -N*sg**2, -N*sg*al, -N*sg*be, -N*al**2, -N*be**2, -N*al*be, 0*sg,
                            np.ones_like(sg), i_s - 4*i_a, i_s - 4*i_b])
    Four = np.column_stack([0*s, 0*s, 0*s, s**2, x**2, z**2, s**4, s**2*x**2, s**2*z**2, x**4, z**4, x**2*z**2, w, 0*s, 0*s, 0*s])
    bvec = np.array([lam**2, mu**2, S**2, N*S - S**2, N*lam - lam**2, N*mu - mu**2, -S**4, -S**2*lam**2, -S**2*mu**2,
                     -lam**4, -mu**4, -lam**2*mu**2, N*lam*mu - lam*mu*S, N, W, W])
    return P, F, Phys, Four, bvec
def dual(lam, mu, N, g=12):
    P, F, Phys, Four, bvec = matrices(lam, mu, N, g)
    M = np.vstack([Phys, Four])
    bounds = [(-1, 1)]*13 + [(0, 1)]*3
    res = linprog(bvec, A_ub=-M, b_ub=np.zeros(len(M)), bounds=bounds, method='highs')
    return res, P, F, Phys, Four
if __name__ == '__main__':
    lam, mu, N, g = map(float, sys.argv[1:5])
    res, P, F, Phys, Four = dual(lam, mu, N, int(g))
    y = res.x
    print('status', res.status, 'objective', res.fun)
    for n, v in zip(NAMES, y): print(f'  {n:10s} {v: .6f}')
    sl = Phys @ y; print('  tight physical points (sigma,alpha,beta):', [tuple(np.round(P[i],3)) for i in np.argsort(sl)[:6]])
    sl = Four @ y; print('  tight Fourier points (s,x,z,w):', [tuple(np.round(F[i],3)) for i in np.argsort(sl)[:8]])
