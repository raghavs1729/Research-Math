"""Exact finite-R LP (no leading-order approximation), exchange method.  Units of R, d = 1/R.
lam = a/R, mu = b/R, rr = r/R = 1 - 3d, S = s/R = lam + mu + rr, N = p/R."""
import numpy as np, sys
from scipy.optimize import linprog

def four_sample(lam, mu, d, n):
    rr = 1 - 3*d; S = lam + mu + rr
    s = np.random.rand(n)*S; x = np.random.rand(n)*lam; z = np.random.rand(n)*mu
    k = n//4; x2 = np.random.rand(k)*lam; z2 = np.random.rand(k)*mu
    pts = np.vstack([np.column_stack([s, x, z]),
                     np.column_stack([np.clip(mu + rr - x2, 0, None), x2, z2]), np.column_stack([np.clip(lam + rr - z2, 0, None), x2, z2]),
                     np.column_stack([np.random.rand(k)*S, np.full(k, lam), np.random.rand(k)*mu]),
                     np.column_stack([np.random.rand(k)*S, np.random.rand(k)*lam, np.full(k, mu)]),
                     np.column_stack([np.zeros(k), np.random.rand(k)*lam, np.random.rand(k)*mu])])
    ok = (pts[:,0] + pts[:,1] <= mu + rr + 1e-12) | (pts[:,0] + pts[:,2] <= lam + rr + 1e-12)
    return pts[ok]

def phys_sample(lam, mu, d, n):
    S = lam + mu + 1 - 3*d; out = []
    for mode in range(3):
        al = np.random.rand(n) if mode != 2 else np.zeros(n)
        be = np.random.rand(n) if mode != 1 else np.zeros(n)
        lo = np.zeros(n)
        lo = np.where(al > 0, np.maximum(lo, mu - 3*d + 2*al), lo)
        lo = np.where(be > 0, np.maximum(lo, lam - 3*d + 2*be), lo)
        ok = lo <= S; sg = lo + np.random.rand(n)*np.clip(S - lo, 0, None)
        IA = (al > 0)*1.0; IB = (be > 0)*1.0
        out += [np.column_stack([sg, al, be, IA, IB])[ok], np.column_stack([lo, al, be, IA, IB])[ok]]
    sg = np.random.rand(n)*S; out.append(np.column_stack([sg, 0*sg, 0*sg, 0*sg, 0*sg]))
    return np.vstack(out)

def rows_phys(P):
    sg, al, be, IA, IB = P.T; IS = (sg > 0)*1.0; ID = np.maximum(IA, IB)
    return np.column_stack([al, be, sg, np.ones_like(sg), IS - 4*IA, IS - 4*IB, np.zeros((len(sg), 3)),
                            -sg**2, -sg*al, -sg*be, -al**2, -be**2, -al*be, np.zeros(len(sg)), IS - 4*ID])
def rows_four(F):
    s, x, z = F.T; out = []
    for sgn in (1.0, -1.0):
        out.append(np.column_stack([np.zeros((len(s), 6)), s**2, x**2, z**2, s**4, s**2*x**2, s**2*z**2, x**4, z**4,
                                    x**2*z**2, sgn*s*x*z, np.zeros(len(s))]))
    return np.vstack(out)
def row_obj(lam, mu, d, N):
    rr = 1 - 3*d; S = lam + mu + rr
    W = 3*(mu - lam + rr) + 3*d        # counting: mass(sigma>0) - 4 mass(alpha>0) <= (W_true + 3)/R, W_true = 3(b-a+r)
    # first moments with t != 0:  sum alpha = lam^2 - lam d, sum beta = mu^2 - mu d, sum sigma = S^2 - S d;  mass = N - d
    # linking: sum_{k!=0} s^4 = N (sum m sig^2 + d S^2) - S^4, etc.
    return np.array([N*(lam**2 - lam*d), N*(mu**2 - mu*d), N*(S**2 - S*d), N*(N - d), N*W, N*W,
                     N*S - S**2, N*lam - lam**2, N*mu - mu**2,
                     -(S**4 - N*d*S**2), -(S**2*lam**2 - N*d*S*lam), -(S**2*mu**2 - N*d*S*mu),
                     -(lam**4 - N*d*lam**2), -(mu**4 - N*d*mu**2), -(lam**2*mu**2 - N*d*lam*mu),
                     N*lam*mu - lam*mu*S, N*W])

def certify(lam, mu, d, N, iters=150, n=30000, tol=1e-7, bound=200.0, verbose=False):
    np.random.seed(0)
    F = four_sample(lam, mu, d, 3000); P = phys_sample(lam, mu, d, 1500)
    for it in range(iters):
        RF = rows_four(F); RP = rows_phys(P)
        RO = np.array([row_obj(lam, mu, d, NN) for NN in (N, 230.0)])
        A = np.vstack([np.column_stack([-RF, np.zeros(len(RF))]), np.column_stack([-RP, np.zeros(len(RP))]),
                       np.column_stack([RO, np.ones(len(RO))])])
        bounds = [(-bound, bound)]*3 + [(0, bound)]*3 + [(-bound, bound)]*10 + [(0, bound)] + [(None, 1.0)]
        bounds[9] = (-1, -1)
        c = np.zeros(18); c[-1] = -1.0
        res = linprog(c, A_ub=A, b_ub=np.zeros(len(A)), bounds=bounds, method='highs')
        if res.status != 0 or res.x[-1] <= 0: return False, None, it
        y = res.x[:17]
        Fs = four_sample(lam, mu, d, n); fv = rows_four(Fs) @ y
        Ps = phys_sample(lam, mu, d, n//4); pv = rows_phys(Ps) @ y
        if verbose: print(f'  it{it} m={res.x[-1]:.4f} minF={fv.min():.2e} minP={pv.min():.2e}', flush=True)
        if fv.min() >= -tol and pv.min() >= -tol: return True, y, it
        if fv.min() < -tol: F = np.vstack([F, Fs[np.argsort(fv)[:300] % len(Fs)]])
        if pv.min() < -tol: P = np.vstack([P, Ps[np.argsort(pv)[:300]]])
    return False, None, iters

def threshold(lam, mu, d, lo=14.0, hi=17.0, tol=0.01):
    if not certify(lam, mu, d, hi)[0]: return f'>{hi}'
    while hi - lo > tol:
        mid = (lo + hi)/2
        if certify(lam, mu, d, mid)[0]: hi = mid
        else: lo = mid
    return hi

if __name__ == '__main__':
    lam, mu, R = float(sys.argv[1]), float(sys.argv[2]), float(sys.argv[3])
    print(lam, mu, 'R =', R, 'threshold', threshold(lam, mu, 1.0/R), flush=True)
