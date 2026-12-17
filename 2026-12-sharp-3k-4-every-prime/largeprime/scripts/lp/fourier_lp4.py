"""Leading-order LP relaxation, v2: grids contain all boundary points of the constraint sets."""
import numpy as np, sys
from scipy.optimize import linprog

def uniq(v): return np.unique(np.round(np.array(v, dtype=float), 12))

def build(lam, mu, N, g=16, spec=True):
    S = lam + mu + 1.0
    lin = lambda a, b, n: list(np.linspace(a, b, n + 1))
    # physical points (sigma, alpha, beta), t != 0
    ag = uniq(lin(0, 1, g))
    P = set()
    for al in ag:
        for be in ag:
            lo = 0.0
            if al > 0: lo = max(lo, mu + 2*al)
            if be > 0: lo = max(lo, lam + 2*be)
            if lo > S + 1e-12: continue
            for sg in uniq(lin(lo, S, 2*g) + ([0.0] if (al == 0 and be == 0) else [])):
                P.add((sg, al, be))
    P = np.array(sorted(P))
    # Fourier points (s, x, z, w = +-sxz), k != 0
    xs = uniq(lin(0, lam, g)); zs = uniq(lin(0, mu, g) + lin(0, lam, g))
    ss = uniq(lin(0, mu + 1, 2*g) + lin(0, lam + 1, 2*g))
    F = set()
    for s in ss:
        # case B: s + x <= mu + 1
        xmax = min(lam, mu + 1 - s)
        if xmax >= -1e-12:
            for x in uniq([v for v in xs if v <= xmax + 1e-12] + [xmax]):
                for z in zs: F.add((s, x, z))
        # case A: s + z <= lam + 1
        zmax = min(mu, lam + 1 - s)
        if zmax >= -1e-12:
            for z in uniq([v for v in zs if v <= zmax + 1e-12] + [zmax]):
                for x in xs: F.add((s, x, z))
    F = np.array(sorted(F))
    if spec:
        t = mu/lam
        smax = min(mu + 1 - lam/16, S - lam*(1 + (t-1)**2/(t**2 + 2*(t-1))))
        F = F[F[:,0] <= smax + 1e-12]
        extra = []
        for x in xs:
            for z in zs:
                if (smax + x <= mu + 1 + 1e-12 or smax + z <= lam + 1 + 1e-12): extra.append((smax, x, z))
        if extra: F = np.unique(np.vstack([F, np.array(extra)]), axis=0)
    F = np.concatenate([np.column_stack([F, F[:,0]*F[:,1]*F[:,2]]), np.column_stack([F, -F[:,0]*F[:,1]*F[:,2]])])
    return S, P, F

def lp(lam, mu, N, g=16, spec=True):
    S, P, F = build(lam, mu, N, g, spec)
    nP, nF = len(P), len(F)
    sg, al, be = P.T; s, x, z, w = F.T
    zP, zF = np.zeros(nP), np.zeros(nF)
    Aeq, beq = [], []
    def row(pc, fc, rhs): Aeq.append(np.concatenate([pc, fc])); beq.append(rhs)
    row(al, zF, lam**2); row(be, zF, mu**2); row(sg, zF, S**2)
    row(zP, s**2, N*S - S**2); row(zP, x**2, N*lam - lam**2); row(zP, z**2, N*mu - mu**2)
    row(-N*sg**2, s**4, -S**4); row(-N*sg*al, s**2*x**2, -S**2*lam**2)
    row(-N*sg*be, s**2*z**2, -S**2*mu**2); row(-N*al**2, x**4, -lam**4)
    row(-N*be**2, z**4, -mu**4); row(-N*al*be, x**2*z**2, -lam**2*mu**2)
    row(zP, w, N*lam*mu - lam*mu*S)
    W = 3*(mu - lam + 1)
    i_s, i_a, i_b = (sg > 0)*1.0, (al > 0)*1.0, (be > 0)*1.0
    Aub = [np.concatenate([np.ones(nP), zF]), np.concatenate([i_s - 4*i_a, zF]), np.concatenate([i_s - 4*i_b, zF])]
    bub = [N, W, W]
    return linprog(np.zeros(nP+nF), A_ub=np.array(Aub), b_ub=bub, A_eq=np.array(Aeq), b_eq=beq, bounds=(0, None), method='highs')

def threshold(lam, mu, g=16, lo=4.0, hi=40.0, tol=0.005, spec=True):
    if lp(lam, mu, hi, g, spec).status == 0: return hi
    while hi - lo > tol:
        mid = (lo+hi)/2
        if lp(lam, mu, mid, g, spec).status == 0: lo = mid
        else: hi = mid
    return (lo+hi)/2

if __name__ == '__main__':
    lam, mu, g = float(sys.argv[1]), float(sys.argv[2]), int(sys.argv[3])
    print(lam, mu, g, round(threshold(lam, mu, g), 4), flush=True)
