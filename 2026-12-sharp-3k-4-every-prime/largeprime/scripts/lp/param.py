"""Parametric certificate: every multiplier y_j is a polynomial of degree <= d in (lam, mu).
Exchange method over (lam, mu, point).  Leading order."""
import numpy as np, sys
from scipy.optimize import linprog
from exch2 import four_sample, phys_sample

NY = 17   # ya yb yc z0 zA zB | Ps Px Pz s4 s2x2 s2z2 x4 z4 x2z2 w | zD
def monos(lam, mu, d):
    return np.array([lam**i * mu**j for i in range(d+1) for j in range(d+1-i)])
def nonneg_idx(): return [3, 4, 5, 16]   # z0 zA zB zD must be >= 0 (enforced at samples)

def rows_phys(lam, mu, P):
    sg, al, be, IA, IB = P.T; IS = (sg > 0)*1.0; ID = np.maximum(IA, IB)
    return np.column_stack([al, be, sg, np.ones_like(sg), IS - 4*IA, IS - 4*IB, np.zeros((len(sg), 3)),
                            -sg**2, -sg*al, -sg*be, -al**2, -be**2, -al*be, np.zeros(len(sg)), IS - 4*ID])
def rows_four(lam, mu, F):
    s, x, z = F.T; out = []
    for sgn in (1.0, -1.0):
        out.append(np.column_stack([np.zeros((len(s), 6)), s**2, x**2, z**2, s**4, s**2*x**2, s**2*z**2, x**4, z**4,
                                    x**2*z**2, sgn*s*x*z, np.zeros(len(s))]))
    return np.vstack(out)
def row_obj(lam, mu, N):
    S = lam + mu + 1; W = 3*(mu - lam + 1)
    return np.array([N*lam**2, N*mu**2, N*S**2, N**2, N*W, N*W, N*S - S**2, N*lam - lam**2, N*mu - mu**2,
                     -S**4, -S**2*lam**2, -S**2*mu**2, -lam**4, -mu**4, -lam**2*mu**2, N*lam*mu - lam*mu*S, N*W])

def expand(R, lam, mu, d):
    # R: rows in the 17 multiplier values; multiplier j = sum_m c[j,m] mono_m  -> columns j*nm + m
    m = monos(lam, mu, d); return np.kron(R, m[None, :]) if R.ndim == 2 else np.kron(R[None, :], m[None, :])[0]

def solve(samples, d, N=15.75, bound=200.0):
    nm = len(monos(1, 1, d)); nv = NY*nm
    A, b = [], []
    for (lam, mu, P, F) in samples:
        A.append(-expand(rows_phys(lam, mu, P), lam, mu, d)); b.append(np.zeros(len(P)))
        A.append(-expand(rows_four(lam, mu, F), lam, mu, d)); b.append(np.zeros(2*len(F)))
        for NN in (N, 230.0):
            A.append(np.concatenate([expand(row_obj(lam, mu, NN), lam, mu, d), [1.0]])[None, :-1] if False else None)
    # objective rows with margin variable
    A2 = [np.column_stack([a, np.zeros(len(a))]) for a in A if a is not None]
    for (lam, mu, P, F) in samples:
        for NN in (N, 230.0):
            A2.append(np.concatenate([expand(row_obj(lam, mu, NN), lam, mu, d), [1.0]])[None, :])
        # sign constraints for z's at this sample
        for j in nonneg_idx():
            r = np.zeros(nv + 1); r[j*nm:(j+1)*nm] = -monos(lam, mu, d); A2.append(r[None, :])
    A2 = np.vstack(A2); b2 = np.zeros(len(A2))
    bounds = [(-bound, bound)]*nv + [(None, 1.0)]
    # normalisation: s4 multiplier == -1 (constant polynomial)
    j = 9; bounds[j*nm] = (-1, -1)
    for k in range(1, nm): bounds[j*nm + k] = (0, 0)
    c = np.zeros(nv + 1); c[-1] = -1.0
    return linprog(c, A_ub=A2, b_ub=b2, bounds=bounds, method='highs'), nm

def evaluate(cvec, nm, lam, mu, d):
    C = cvec[:NY*nm].reshape(NY, nm); return C @ monos(lam, mu, d)

def region_sample(box, n):
    l1, l2, dm1, dm2 = box   # lam in [l1,l2], mu - lam in [dm1, dm2] (clipped to mu <= min(2 lam, 3))
    lam = l1 + np.random.rand(n)*(l2 - l1); mu = lam + dm1 + np.random.rand(n)*(dm2 - dm1)
    ok = mu <= np.minimum(2*lam, 3.0); return list(zip(lam[ok], mu[ok]))

def run(box, d, N=15.75, iters=60, verbose=True):
    np.random.seed(1)
    l1, l2, dm1, dm2 = box
    corners = [(l, l + dm) for l in (l1, l2) for dm in (dm1, dm2)] + region_sample(box, 6)
    samples = [(lam, mu, phys_sample(lam, mu, 300), four_sample(lam, mu, 600)) for lam, mu in corners]
    for it in range(iters):
        res, nm = solve(samples, d, N)
        if res.status != 0 or res.x[-1] <= 0:
            if verbose: print('  infeasible / no margin at iter', it, res.status); return False
        cvec = res.x; worst = 0; added = 0
        for lam, mu in region_sample(box, 24) + corners:
            y = evaluate(cvec, nm, lam, mu, d)
            Fs = four_sample(lam, mu, 6000); Ps = phys_sample(lam, mu, 1500)
            fv = rows_four(lam, mu, Fs) @ y; pv = rows_phys(lam, mu, Ps) @ y
            ob = max(row_obj(lam, mu, NN) @ y for NN in (N, 230.0))
            zmin = min(y[j] for j in nonneg_idx())
            bad = fv.min() < -1e-7 or pv.min() < -1e-7 or ob > 0 or zmin < -1e-9
            worst = min(worst, fv.min(), pv.min())
            if bad:
                Fs2 = np.vstack([Fs, Fs])[np.argsort(fv)[:200] % len(Fs)] if fv.min() < -1e-7 else Fs[:0]
                Ps2 = Ps[np.argsort(pv)[:200]] if pv.min() < -1e-7 else Ps[:0]
                samples.append((lam, mu, Ps2 if len(Ps2) else phys_sample(lam, mu, 50), Fs2 if len(Fs2) else four_sample(lam, mu, 50)))
                added += 1
        if verbose: print(f'  it{it} margin={res.x[-1]:.4f} worst={worst:.2e} added_params={added} nsamples={len(samples)}', flush=True)
        if added == 0: return True
    return False

if __name__ == '__main__':
    box = tuple(map(float, sys.argv[1:5])); d = int(sys.argv[5])
    print('box', box, 'degree', d, '->', run(box, d))
