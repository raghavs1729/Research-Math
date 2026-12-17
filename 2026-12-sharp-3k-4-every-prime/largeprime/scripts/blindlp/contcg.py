"""Continuum estimate of N*: column generation with off-grid (local-optimisation) pricing.
Lower bound: max N s.t. LP over generated columns + linearised P1 (nu'(all) <= N0 N with N0 <= result,
             which implies the true P1 nu'(all) <= N^2). Any such primal is feasible for the continuum LP.
Upper bound: dual of the max-N LP *without* P1 (a relaxation), repaired so that the reduced cost is >= 0
             at every point of the continuous supports (checked by dense grids + local optimisation,
             not by interval arithmetic)."""
import numpy as np, time, sys
from scipy.optimize import minimize
import lp2, cg as cgm


def coef_vectors(res, lam, mu, N0=None):
    cP, cF = lp2.reduced_costs_maxN(res, lam, mu, np.eye(12), np.eye(10), N0=N0)
    return cP, cF   # d(point) = cP . phys_rows(point),  d(point) = cF . four_rows(point)


def dF_fun(cF, s, x, z):
    m = np.array([s*s, x*x, z*z, s*x*z, s**4, s*s*x*x, s*s*z*z, x**4, z**4, x*x*z*z])
    return cF @ m


def four_minimise(cF, lam, mu, starts=60, h=1/200):
    """min of dF over K = region I (s<=mu+1-x) U region II (s<=lam+1-z); returns list of (d, point)."""
    found = []
    for reg in (1, 2):
        def pt(u):
            t, x, z = u
            sm = (mu + 1 - x) if reg == 1 else (lam + 1 - z)
            return t * sm, x, z
        def f(u):
            s, x, z = pt(u)
            return dF_fun(cF, s, x, z)
        # dense grid in (t,x,z)
        tg = np.linspace(0, 1, int(1/h)+1); xg = np.linspace(0, lam, int(lam/h)+1); zg = np.linspace(0, mu, int(mu/h)+1)
        best = []
        for x in xg:
            T, Z = np.meshgrid(tg, zg, indexing='ij'); T = T.ravel(); Z = Z.ravel()
            sm = (mu + 1 - x) + 0*T if reg == 1 else (lam + 1 - Z)
            S = T * sm
            d = dF_fun(cF, S, x + 0*S, Z)
            k = np.argsort(d)[:5]
            best += [(d[i], (T[i], x, Z[i])) for i in k]
        best.sort(key=lambda r: r[0])
        for d0, u0 in best[:starts]:
            r = minimize(f, np.array(u0), method='L-BFGS-B', bounds=[(0, 1), (0, lam), (0, mu)],
                         options=dict(ftol=1e-15, gtol=1e-12, maxiter=500))
            found.append((r.fun, np.array(pt(r.x))))
            found.append((d0, np.array(pt(u0))))
    found.sort(key=lambda r: r[0])
    return found


def phys_minimise(cP, lam, mu, lowA=None, lowB=None, h=1/400, starts=40):
    """min of dP over the four physical types (continuous). returns list of (d, point6)."""
    sbar = lam + mu + 1; lowA = mu if lowA is None else lowA; lowB = lam if lowB is None else lowB
    def dP(sg, al, be, fS, fA, fB):
        m = np.array([1 + 0*sg, fS - 4*fA, fS - 4*fB, al, be, sg, sg*sg, sg*al, sg*be, al*al, be*be, al*be])
        return cP @ m
    found = []
    # type S: 1-D, sigma in (0, sbar]
    sg = np.linspace(0, sbar, int(sbar/h)+1)[1:]
    d = dP(sg, 0*sg, 0*sg, 1+0*sg, 0*sg, 0*sg)
    i = np.argmin(d); found.append((d[i], np.array([sg[i], 0, 0, 1, 0, 0])))
    # vertex of parabola
    if cP[6] > 0:
        s0 = -cP[5] / (2*cP[6])
        if 0 < s0 <= sbar:
            found.append((dP(np.array([s0]), *[np.zeros(1)]*2, np.ones(1), *[np.zeros(1)]*2)[0], np.array([s0, 0, 0, 1, 0, 0])))
    found.append((cP[0] + cP[1] + cP[2], np.array([0, 0, 0, 1, 0, 0])))   # sigma -> 0+ limit (type S)
    # types A, B, AB via parametrisation sigma = lo + t (sbar - lo)
    for typ in ('A', 'B', 'AB'):
        fA = 1 if typ in ('A', 'AB') else 0; fB = 1 if typ in ('B', 'AB') else 0
        def pt(u):
            t, al, be = u
            al = al if fA else 0.0; be = be if fB else 0.0
            lo = max(lowA + 2*al if fA else -1, lowB + 2*be if fB else -1)
            return np.array([lo + t*(sbar - lo), al, be, 1, fA, fB])
        def f(u):
            p = pt(u); return dP(*[np.array([v]) for v in p])[0]
        g = np.linspace(0, 1, 101)
        if typ == 'A':
            U = [(t, a, 0) for t in g for a in g]
        elif typ == 'B':
            U = [(t, 0, b) for t in g for b in g]
        else:
            g2 = np.linspace(0, 1, 41)
            U = [(t, a, b) for t in g2 for a in g2 for b in g2]
        U = np.array(U)
        P = np.array([pt(u) for u in U])
        d = dP(*P.T)
        for i in np.argsort(d)[:starts]:
            r = minimize(f, U[i], method='L-BFGS-B', bounds=[(0, 1), (0, 1), (0, 1)],
                         options=dict(ftol=1e-15, gtol=1e-12))
            found.append((r.fun, pt(r.x))); found.append((d[i], P[i]))
    found.sort(key=lambda r: r[0])
    return found


def solve(lam, mu, P, F, N0=None):
    res, mats = lp2.solve_maxN(lam, mu, lp2.phys_rows(P), lp2.four_rows(F), N0=N0)
    assert res.status == 0, res.message
    return res


def cont_cg(lam, mu, P, F, lowA=None, N0=None, maxit=60, tol=1e-11, verbose=False):
    for it in range(maxit):
        res = solve(lam, mu, P, F, N0)
        cP, cF = coef_vectors(res, lam, mu, N0)
        fF = four_minimise(cF, lam, mu); fP = phys_minimise(cP, lam, mu, lowA)
        newF = [p for d, p in fF if d < -tol]; newP = [p for d, p in fP if d < -tol and p[0] > 0]
        if verbose:
            print(f"   it {it}: N={-res.fun:.9f} min dF={fF[0][0]:.2e} min dP={fP[0][0]:.2e} add {len(newF)}+{len(newP)}", flush=True)
        if not newF and not newP:
            break
        if newF: F = np.unique(np.round(np.vstack([F] + [np.array(newF)[:60]]), 13), axis=0)
        if newP: P = np.unique(np.round(np.vstack([P] + [np.array(newP)[:60]]), 13), axis=0)
    return res, P, F, fF[0][0], fP[0][0]


def upper_bound(res, lam, mu, lowA=None):
    """repaired dual of the max-N LP without P1 (res must be the N0=None solve)."""
    sbar = lam + mu + 1
    cP, cF = coef_vectors(res, lam, mu, None)
    # Fourier: eta_F = max(0, -min dF/(s^2+x^2+z^2))
    fF = four_minimise_ratio(cF, lam, mu)
    fP = phys_minimise_ratio(cP, lam, mu, lowA)
    etaF = max(0.0, -fF); etaP = max(0.0, -fP)
    Nopt = -res.fun
    # d_N at optimum ~ 0 ; check
    y_ub = res.ineqlin.marginals; y_eq = res.eqlin.marginals
    A_ub, b_ub, A_eq, b_eq = lp2.maxN_matrices(lam, mu, np.zeros((12, 1)), np.zeros((10, 1)))
    dN = -1 - (A_ub[:, -1] @ y_ub + A_eq[:, -1] @ y_eq)
    by = b_ub @ y_ub + b_eq @ y_eq
    # repaired: y_Q -= etaF ; y_Esig -= etaP
    y_ub2 = y_ub.copy(); y_eq2 = y_eq.copy()
    y_ub2[2:5] -= etaF          # rows Q1,Q2,Q3 (no P1 row in this LP)
    y_eq2[2] -= etaP            # row E_sigma
    by2 = b_ub @ y_ub2 + b_eq @ y_eq2
    negAN = -(A_ub[:, -1] @ y_ub2 + A_eq[:, -1] @ y_eq2)    # need theta*negAN >= 1
    theta = 1.0 / negAN
    assert np.all(y_ub2 <= 1e-12)
    return dict(N_lp=Nopt, dN=dN, minus_by=-by, etaF=etaF, etaP=etaP, theta=theta, UB=-theta * by2)


def four_minimise_ratio(cF, lam, mu):
    """min over K\{0} of dF/(s^2+x^2+z^2), via dense grid + local opt in each region (directional param)."""
    best = np.inf
    for reg in (1, 2):
        def pt(u):
            t, x, z = u
            sm = (mu + 1 - x) if reg == 1 else (lam + 1 - z)
            return t * sm, x, z
        def f(u):
            s, x, z = pt(u); q = s*s + x*x + z*z
            return dF_fun(cF, s, x, z) / max(q, 1e-300)
        h = 1/160
        tg = np.linspace(0, 1, int(1/h)+1); xg = np.linspace(0, lam, int(lam/h)+1); zg = np.linspace(0, mu, int(mu/h)+1)
        cand = []
        for x in xg:
            T, Z = np.meshgrid(tg, zg, indexing='ij'); T = T.ravel(); Z = Z.ravel()
            sm = (mu + 1 - x) + 0*T if reg == 1 else (lam + 1 - Z)
            S = T * sm; q = S*S + x*x + Z*Z
            ok = q > 0
            r = dF_fun(cF, S[ok], x + 0*S[ok], Z[ok]) / q[ok]
            k = np.argsort(r)[:3]
            cand += [(r[i], (T[ok][i], x, Z[ok][i])) for i in k]
        cand.sort(key=lambda r: r[0])
        for r0, u0 in cand[:40]:
            best = min(best, r0)
            rr = minimize(f, np.array(u0), method='L-BFGS-B', bounds=[(0, 1), (0, lam), (0, mu)])
            best = min(best, rr.fun)
    # small-|v| limit: quadratic part along axes/directions
    qform = np.array([cF[0], cF[1], cF[2]])
    best = min(best, qform.min())
    return best


def phys_minimise_ratio(cP, lam, mu, lowA=None):
    """min over physical continuum of dP/sigma (sigma>0 on all typed points except the S-limit)."""
    fP = phys_minimise_generic(cP, lam, mu, lowA, ratio=True)
    return fP


def phys_minimise_generic(cP, lam, mu, lowA=None, lowB=None, ratio=False):
    sbar = lam + mu + 1; lowA = mu if lowA is None else lowA; lowB = lam if lowB is None else lowB
    def dP(sg, al, be, fS, fA, fB):
        m = np.array([1 + 0*sg, fS - 4*fA, fS - 4*fB, al, be, sg, sg*sg, sg*al, sg*be, al*al, be*be, al*be])
        v = cP @ m
        return v / sg if ratio else v
    best = np.inf
    sg = np.linspace(0, sbar, 40001)[1:]
    best = min(best, dP(sg, 0*sg, 0*sg, 1+0*sg, 0*sg, 0*sg).min())
    if cP[0] + cP[1] + cP[2] < -1e-12:
        best = -np.inf     # type-S points at sigma -> 0 would be violated: repair impossible this way
    for typ in ('A', 'B', 'AB'):
        fA = 1 if typ in ('A', 'AB') else 0; fB = 1 if typ in ('B', 'AB') else 0
        def pt(u):
            t, al, be = u
            al = al if fA else 0.0; be = be if fB else 0.0
            lo = max(lowA + 2*al if fA else -1, lowB + 2*be if fB else -1)
            return np.array([lo + t*(sbar - lo), al, be, 1, fA, fB])
        def f(u):
            return dP(*[np.array([v]) for v in pt(u)])[0]
        g = np.linspace(0, 1, 201 if typ != 'AB' else 61)
        if typ == 'A': U = np.array([(t, a, 0) for t in g for a in g])
        elif typ == 'B': U = np.array([(t, 0, b) for t in g for b in g])
        else: U = np.array([(t, a, b) for t in g for a in g for b in g])
        Pts = np.array([pt(u) for u in U]); d = dP(*Pts.T)
        best = min(best, d.min())
        for i in np.argsort(d)[:30]:
            r = minimize(f, U[i], method='L-BFGS-B', bounds=[(0, 1)] * 3)
            best = min(best, r.fun)
    return best


if __name__ == '__main__':
    lam, mu, n = float(sys.argv[1]), float(sys.argv[2]), int(sys.argv[3])
    lowA = lam if (len(sys.argv) > 4 and sys.argv[4] == 'weak') else None
    t0 = time.time()
    Nm, res, P, F, T = cgm.cg(lam, mu, 1/10, 1/n, lowA=lowA)
    print(f"grid 1/{n} maxN = {Nm:.9f}", flush=True)
    # continuum CG without P1
    res, P, F, mF, mP = cont_cg(lam, mu, P, F, lowA=lowA, verbose=True)
    Nc = -res.fun
    ub = upper_bound(res, lam, mu, lowA)
    print(f"continuum CG (no P1): N = {Nc:.9f}; residual min dF={mF:.2e}, dP={mP:.2e}")
    print(f"repaired-dual upper bound: {ub}")
    # P1 check: linearised P1 with N0 slightly below Nc
    N0 = Nc - 1e-6
    res2, P2, F2, mF2, mP2 = cont_cg(lam, mu, P, F, lowA=lowA, N0=N0, verbose=False)
    print(f"with P1 linearised (nu'(all) <= {N0:.7f} N): N = {-res2.fun:.9f} (valid lower bound for the true LP iff >= N0)")
    print(f"[{time.time()-t0:.1f}s]")
