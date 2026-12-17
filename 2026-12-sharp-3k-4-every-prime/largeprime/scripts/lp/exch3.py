"""Exchange (cutting-plane) method for the leading-order Fourier LP: certificate valid on the continuum
(up to the accuracy of dense sampling + local refinement)."""
import numpy as np, sys
from scipy.optimize import linprog, minimize

def fourier_f(y, F):
    Ps, Px, Pz, s4, s2x2, s2z2, x4, z4, x2z2, w = y[6:16]
    s, x, z = F[:,0], F[:,1], F[:,2]
    return (Ps*s**2 + Px*x**2 + Pz*z**2 + s4*s**4 + s2x2*s**2*x**2 + s2z2*s**2*z**2 + x4*x**4 + z4*z**4
            + x2z2*x**2*z**2 - abs(w)*s*x*z)

def phys_f(y, P, IA, IB, IS):
    ya, yb, yc, z0, zA, zB = y[:6]; s4, s2x2, s2z2, x4, z4, x2z2 = y[9:15]; zD = y[16]
    sg, al, be = P[:,0], P[:,1], P[:,2]
    ID = np.maximum(IA, IB)
    return (ya*al + yb*be + yc*sg + z0 + zA*(IS - 4*IA) + zB*(IS - 4*IB) + zD*(IS - 4*ID)
            - (s4*sg**2 + s2x2*sg*al + s2z2*sg*be + x4*al**2 + z4*be**2 + x2z2*al*be))

def four_sample(lam, mu, n):
    s = np.random.rand(n)*(mu + 1); x = np.random.rand(n)*lam; z = np.random.rand(n)*mu
    ok = (s + x <= mu + 1) | (s + z <= lam + 1)
    pts = np.column_stack([s, x, z])[ok]
    # boundary-heavy samples
    k = n//4
    x2 = np.random.rand(k)*lam; z2 = np.random.rand(k)*mu
    sB = np.clip(mu + 1 - x2, 0, None); sA = np.clip(lam + 1 - z2, 0, None)
    pts = np.vstack([pts, np.column_stack([sB, x2, z2]), np.column_stack([sA, x2, z2]),
                     np.column_stack([np.random.rand(k)*(mu+1), np.full(k, lam), np.random.rand(k)*mu]),
                     np.column_stack([np.random.rand(k)*(mu+1), np.random.rand(k)*lam, np.full(k, mu)]),
                     np.column_stack([np.zeros(k), np.random.rand(k)*lam, np.random.rand(k)*mu])])
    k2 = n//4
    small = lambda m, top: top*10**(-4*np.random.rand(m))
    pts = np.vstack([pts, np.column_stack([small(k2, mu+1)*(np.random.rand(k2) < 0.5), small(k2, lam), small(k2, mu)*(np.random.rand(k2) < 0.5)]),
                     np.column_stack([small(k2, mu+1), small(k2, lam)*(np.random.rand(k2) < 0.5), small(k2, mu)])])
    ok = (pts[:,0] + pts[:,1] <= mu + 1 + 1e-12) | (pts[:,0] + pts[:,2] <= lam + 1 + 1e-12)
    return pts[ok]

def phys_sample(lam, mu, n):
    S = lam + mu + 1; out = []
    # piece (al>0, be>0)
    al = np.random.rand(n); be = np.random.rand(n); lo = np.maximum(mu + 2*al, lam + 2*be)
    sg = lo + np.random.rand(n)*np.clip(S - lo, 0, None); ok = lo <= S
    out.append(np.column_stack([sg, al, be, np.ones(n), np.ones(n)])[ok])
    out.append(np.column_stack([lo, al, be, np.ones(n), np.ones(n)])[ok])
    # piece (al>0, be=0)
    al = np.random.rand(n); lo = mu + 2*al; sg = lo + np.random.rand(n)*np.clip(S - lo, 0, None); ok = lo <= S
    out.append(np.column_stack([sg, al, 0*al, np.ones(n), 0*al])[ok]); out.append(np.column_stack([lo, al, 0*al, np.ones(n), 0*al])[ok])
    # piece (al=0, be>0)
    be = np.random.rand(n); lo = lam + 2*be; sg = lo + np.random.rand(n)*np.clip(S - lo, 0, None); ok = lo <= S
    out.append(np.column_stack([sg, 0*be, be, 0*be, np.ones(n)])[ok]); out.append(np.column_stack([lo, 0*be, be, 0*be, np.ones(n)])[ok])
    # piece (al=be=0, sg>0) and sg=0
    sg = np.random.rand(n)*S
    out.append(np.column_stack([sg, 0*sg, 0*sg, 0*sg, 0*sg]))
    return np.vstack(out)

def solve(lam, mu, N, Fp, Pp, bound=200.0):
    S = lam + mu + 1; W = 3*(mu - lam + 1)
    # variables: y (16) and margin m;  maximize m
    s, x, z = Fp[:,0], Fp[:,1], Fp[:,2]
    rowsF = []
    for sgn in (1.0, -1.0):
        rowsF.append(np.column_stack([np.zeros((len(s), 6)), s**2, x**2, z**2, s**4, s**2*x**2, s**2*z**2, x**4, z**4, x**2*z**2, sgn*s*x*z, np.zeros(len(s))]))
    RF = np.vstack(rowsF)
    sg, al, be, IA, IB = Pp.T; IS = (sg > 0)*1.0
    ID = np.maximum(IA, IB)
    RP = np.column_stack([al, be, sg, np.ones_like(sg), IS - 4*IA, IS - 4*IB, np.zeros((len(sg), 3)),
                          -sg**2, -sg*al, -sg*be, -al**2, -be**2, -al*be, np.zeros(len(sg)), IS - 4*ID])
    obj = lambda N: np.array([N*lam**2, N*mu**2, N*S**2, N**2, N*W, N*W, N*S - S**2, N*lam - lam**2, N*mu - mu**2,
                              -S**4, -S**2*lam**2, -S**2*mu**2, -lam**4, -mu**4, -lam**2*mu**2, N*lam*mu - lam*mu*S, N*W])
    A = np.vstack([np.column_stack([-RF, np.zeros(len(RF))]), np.column_stack([-RP, np.zeros(len(RP))]),
                   np.concatenate([obj(N), [1.0]])[None, :], np.concatenate([obj(230.0), [1.0]])[None, :]])
    b = np.zeros(len(A))
    bounds = [(-bound, bound)]*3 + [(0, bound)]*3 + [(-bound, bound)]*10 + [(0, bound)] + [(None, 1.0)]
    bounds[9] = (-1, -1)
    bounds[6] = (0, bound); bounds[7] = (0, bound); bounds[8] = (0, bound)
    c = np.zeros(18); c[-1] = -1.0
    res = linprog(c, A_ub=A, b_ub=b, bounds=bounds, method='highs')
    return res

def certify(lam, mu, N, iters=80, n=40000, tol=1e-7, verbose=False):
    np.random.seed(0)
    Fp = four_sample(lam, mu, 4000); Pp = phys_sample(lam, mu, 2000)
    for it in range(iters):
        res = solve(lam, mu, N, Fp, Pp)
        if res.status != 0: return False, None, it
        y = res.x[:17]; m = res.x[17]
        if m <= 0: return False, y, it
        Fs = four_sample(lam, mu, n); fv = fourier_f(y, Fs)
        Ps_ = phys_sample(lam, mu, n//4); IS = (Ps_[:,0] > 0)*1.0
        pv = phys_f(y, Ps_[:, :3], Ps_[:,3], Ps_[:,4], IS)
        nf = Fs[fv < -tol]; npp = Ps_[pv < -tol]
        if verbose: print(f'  it{it} margin={m:.4g} minF={fv.min():.2e} minP={pv.min():.2e} add {len(nf)},{len(npp)}', flush=True)
        if len(nf) == 0 and len(npp) == 0: return True, y, it
        idxf = np.argsort(fourier_f(y, nf))[:400] if len(nf) else []
        idxp = np.argsort(phys_f(y, npp[:, :3], npp[:,3], npp[:,4], (npp[:,0]>0)*1.0))[:400] if len(npp) else []
        if len(nf): Fp = np.vstack([Fp, nf[idxf]])
        if len(npp): Pp = np.vstack([Pp, npp[idxp]])
    return False, y, iters

def threshold(lam, mu, lo=12.0, hi=17.0, tol=0.02):
    # largest N NOT certified (certificates exist above threshold)
    ok, _, _ = certify(lam, mu, hi)
    if not ok: return f'>{hi}'
    while hi - lo > tol:
        mid = (lo + hi)/2
        ok, _, _ = certify(lam, mu, mid)
        if ok: hi = mid
        else: lo = mid
    return hi

if __name__ == '__main__':
    lam, mu = float(sys.argv[1]), float(sys.argv[2])
    if len(sys.argv) > 3:
        ok, y, it = certify(lam, mu, float(sys.argv[3]), verbose=True); print(ok, it, np.round(y, 4) if y is not None else None)
    else:
        print(lam, mu, threshold(lam, mu), flush=True)
