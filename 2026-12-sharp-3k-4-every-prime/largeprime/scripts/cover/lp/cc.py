"""Constant-coefficient cell certificates (one coefficient vector per cell), designed for exact verification.
Cell = [l1,l2] x [m1,m2] in (lam, mu) = (a/R, b/R), restricted to mu >= lam (and mu <= min(2 lam, 3)).
 (F) Fourier form >= etaF*s^2 on D(l2, m2) = {0<=x<=l2, 0<=z<=m2, s>=0, s+x<=m2+1 or s+z<=l2+1}  (delta = 0: largest)
 (P) Phi <= physBound + (-etaP) on the union domain: sigma <= l2+m2+1, alpha,beta in [0,1],
     alpha>0 -> sigma >= m1 - 3 d0 + 2 alpha, beta>0 -> sigma >= l1 - 3 d0 + 2 beta
 (O) exact finite-R objective (delta = 1/R in [0, d0]) <= -margin at N in {N1, 230}, sampled on the cell.
y order: ya yb yc z0 zA zB Ps Px Pz s4 s2x2 s2z2 x4 z4 x2z2 w zD   (s4 = -1)."""
import numpy as np
from scipy.optimize import linprog
from physqp import phys_minimisers

def rows_four(F):
    s, x, z = F.T; out = []
    for sgn in (1.0, -1.0):
        out.append(np.column_stack([np.zeros((len(s), 6)), s**2, x**2, z**2, s**4, s**2*x**2, s**2*z**2, x**4, z**4,
                                    x**2*z**2, sgn*s*x*z, np.zeros(len(s))]))
    return np.vstack(out)

def rows_phys(P):
    sg, al, be, IA, IB = P.T; IS = (sg > 0)*1.0; ID = np.maximum(IA, IB)
    return np.column_stack([al, be, sg, np.ones_like(sg), IS - 4*IA, IS - 4*IB, np.zeros((len(sg), 3)),
                            -sg**2, -sg*al, -sg*be, -al**2, -be**2, -al*be, np.zeros(len(sg)), IS - 4*ID])

def obj_row(lam, mu, d, N):
    rho = 1 - 3*d; S = lam + mu + rho; Z = N*(3*(mu - lam + rho) + 3*d)
    return np.array([N*(lam**2 - d*lam), N*(mu**2 - d*mu), N*(S**2 - d*S), N*(N - d), Z, Z,
                     N*S - S**2, N*lam - lam**2, N*mu - mu**2,
                     d*N*S**2 - S**4, d*N*S*lam - S**2*lam**2, d*N*S*mu - S**2*mu**2,
                     d*N*lam**2 - lam**4, d*N*mu**2 - mu**4, d*N*lam*mu - lam**2*mu**2,
                     N*lam*mu - lam*mu*S, Z])

def four_samples(L, M, n, rng, rho=1.0):
    s = rng.random(n)*(M + rho); x = rng.random(n)*L; z = rng.random(n)*M
    pts = [np.column_stack([s, x, z])]
    k = max(n//6, 10)
    x2 = rng.random(k)*L; z2 = rng.random(k)*M
    pts += [np.column_stack([np.maximum(M + rho - x2, L + rho - z2), x2, z2]),            # outer boundary
            np.column_stack([M + rho - x2, x2, z2]), np.column_stack([L + rho - z2, x2, z2])]
    for (xx, zz) in [(np.full(k, L), rng.random(k)*M), (rng.random(k)*L, np.full(k, M)), (np.zeros(k), rng.random(k)*M),
                     (rng.random(k)*L, np.zeros(k))]:
        sm = np.maximum(M + rho - xx, L + rho - zz); pts.append(np.column_stack([rng.random(k)*sm, xx, zz]))
        pts.append(np.column_stack([sm, xx, zz]))
    t = rng.random(k)                                                                   # edges of the outer boundary
    for (xx, zz) in [(t*L, 0*t), (t*L, 0*t + M), (0*t, t*M), (0*t + L, t*M)]:
        pts.append(np.column_stack([np.maximum(M + rho - xx, L + rho - zz), xx, zz]))
    sm_ = lambda m, top: top*10**(-4*rng.random(m))                                     # near the origin
    pts.append(np.column_stack([sm_(k, M + rho), sm_(k, L), sm_(k, M)]))
    pts.append(np.column_stack([sm_(k, M + rho)**2, sm_(k, L), sm_(k, M)]))
    pts.append(np.column_stack([np.zeros(k), sm_(k, L), sm_(k, M)]))
    P = np.vstack(pts)
    ok = (P[:,0] >= 0) & ((P[:,0] + P[:,1] <= M + rho + 1e-12) | (P[:,0] + P[:,2] <= L + rho + 1e-12))
    return P[ok]

def phys_samples(la, lb, Smax, n, rng):
    """la = lower bound offset for alpha>0 (sigma >= la + 2 alpha), lb for beta>0."""
    out = []
    def piece(IA, IB, m):
        al = rng.random(m) if IA else np.zeros(m); be = rng.random(m) if IB else np.zeros(m)
        if IA: al[: m//5] = 1.0; al[m//5: 2*m//5] = 10**(-4*rng.random(m//5))
        if IB: be[2*m//5: 3*m//5] = 1.0; be[3*m//5: 4*m//5] = 10**(-4*rng.random(m//5))
        lo = np.zeros(m)
        if IA: lo = np.maximum(lo, la + 2*al)
        if IB: lo = np.maximum(lo, lb + 2*be)
        ok = lo <= Smax; al, be, lo = al[ok], be[ok], lo[ok]; m2 = len(lo)
        sg = lo + rng.random(m2)*(Smax - lo)
        sg[: m2//3] = lo[: m2//3]; sg[m2//3: m2//2] = Smax
        return np.column_stack([sg, al, be, np.full(m2, IA*1.0), np.full(m2, IB*1.0)])
    out += [piece(1, 1, n), piece(1, 0, n), piece(0, 1, n)]
    sg = rng.random(n)*Smax; sg[0] = Smax; sg[1:20] = 10**(-6*rng.random(19))
    out.append(np.column_stack([sg, 0*sg, 0*sg, 0*sg, 0*sg]))
    return np.vstack(out)

def cell_points(cell, k=5):
    l1, l2, m1, m2 = cell; pts = []
    for lam in np.linspace(l1, l2, k):
        for mu in np.linspace(m1, m2, k):
            mu_ = min(max(mu, lam), 2*lam, 3.0)
            if m1 - 1e-12 <= mu_ <= m2 + 1e-12: pts.append((lam, mu_))
    # also the diagonal / boundary points inside the cell
    for lam in np.linspace(l1, l2, k):
        for mu_ in (lam, min(2*lam, 3.0)):
            if m1 - 1e-12 <= mu_ <= m2 + 1e-12: pts.append((lam, mu_))
    return list({(round(a, 12), round(b, 12)) for a, b in pts})

def solve(F, P, OP, N1, d0, etaF, etaP, bound):
    RF = rows_four(F); RP = rows_phys(P)
    bF = etaF*np.concatenate([F[:,0]**2, F[:,0]**2])
    RO = np.array([obj_row(l, m, d, NN) for (l, m) in OP for d in (0.0, d0/2, d0) for NN in (N1, 230.0)])
    A = np.vstack([np.column_stack([-RF, np.zeros(len(RF))]), np.column_stack([-RP, np.zeros(len(RP))]),
                   np.column_stack([RO, np.ones(len(RO))])])
    b = np.concatenate([-bF, -etaP*np.ones(len(RP)), np.zeros(len(RO))])
    bounds = [(-bound, bound)]*3 + [(0, bound)]*3 + [(0, bound)]*3 + [(-bound, bound)]*7 + [(0, bound)] + [(None, 1.0)]
    bounds[9] = (-1, -1)
    c = np.zeros(18); c[-1] = -1.0
    return linprog(c, A_ub=A, b_ub=b, bounds=bounds, method='highs')

def certify_cell(cell, N1=15.75, d0=1/3000, etaF=1e-3, etaP=1e-3, iters=150, n=20000, bound=500.0, seed=0, verbose=False):
    l1, l2, m1, m2 = cell; rng = np.random.default_rng(seed)
    L, M, Smax, la, lb = l2, m2, l2 + m2 + 1, m1 - 3*d0, l1 - 3*d0
    F = four_samples(L, M, 3000, rng); P = phys_samples(la, lb, Smax, 600, rng); OP = cell_points(cell)
    if not OP: return True, None, None
    for it in range(iters):
        res = solve(F, P, OP, N1, d0, etaF, etaP, bound)
        if res.status != 0 or res.x[-1] <= 1e-9:
            return False, None, (res.x[-1] if res.status == 0 else None)
        y = res.x[:17]
        Fs = four_samples(L, M, n, rng); fv = rows_four(Fs) @ y - etaF*np.concatenate([Fs[:,0]**2]*2)
        Ps = np.vstack([phys_samples(la, lb, Smax, n//4, rng), phys_minimisers(y, la, lb, Smax)]); pv = rows_phys(Ps) @ y - etaP
        nF = (fv < -1e-9).sum(); nP = (pv < -1e-9).sum()
        if verbose: print(f'  it{it} margin={res.x[-1]:.4g} minF={fv.min():.2e} minP={pv.min():.2e} nF={nF} nP={nP}', flush=True)
        if nF == 0 and nP == 0: return True, y, res.x[-1]
        if nF: idx = np.argsort(fv)[:300] % len(Fs); F = np.vstack([F, Fs[idx]])
        if nP: P = np.vstack([P, Ps[np.argsort(pv)[:300]]])
    return False, None, None

if __name__ == '__main__':
    import sys, time
    cell = tuple(map(float, sys.argv[1:5])); t0 = time.time()
    ok, y, m = certify_cell(cell, verbose=True)
    print(cell, ok, m, f'{time.time()-t0:.0f}s', np.round(y, 4) if y is not None else None)
