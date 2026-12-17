"""Continuum two-sided estimate of N*(lam,mu).
LOWER bound: a primal solution of the LP with off-grid support (column generation with continuous
  pricing); P1 enforced through nu'(all) <= N0 N with N0 <= N (=> nu'(all) <= N^2).
UPPER bound: dual of the max-N LP (no P1, or linearised P1 with N0 >= N*), repaired so that reduced
  costs are >= 0 on the whole continuous supports (min found by dense grids + local optimisation;
  floating point, not interval-certified)."""
import numpy as np, sys, time, json
from scipy.optimize import minimize
import lp2, fastprice as fp, fp2


# ---------- Fourier: analytic min over s for given (x,z) ----------
def four_min_s(cF, lam, mu, X, Z):
    X = np.atleast_1d(X).astype(float); Z = np.atleast_1d(Z).astype(float)
    SM = np.maximum(mu + 1 - X, lam + 1 - Z)
    a4 = cF[4] + 0 * X; a2 = cF[0] + cF[5] * X * X + cF[6] * Z * Z; a1 = cF[3] * X * Z
    a0 = cF[1] * X * X + cF[2] * Z * Z + cF[7] * X ** 4 + cF[8] * Z ** 4 + cF[9] * X * X * Z * Z
    cands = [0 * X, SM]
    if abs(cF[4]) > 1e-14:
        p = a2 / (2 * cF[4]); q = a1 / (4 * cF[4])
        disc = (q / 2) ** 2 + (p / 3) ** 3
        one = disc >= 0
        sq = np.sqrt(np.where(one, disc, 0))
        r0 = np.cbrt(-q / 2 + sq) + np.cbrt(-q / 2 - sq)
        cands.append(np.where(one, r0, 0))
        with np.errstate(invalid='ignore', divide='ignore'):
            m = 2 * np.sqrt(np.where(one, 0, -p / 3))
            arg = np.clip(np.where(one, 0, 3 * q / (p * m)), -1, 1)
        phi = np.arccos(arg) / 3
        for k in range(3):
            cands.append(np.where(one, 0, m * np.cos(phi - 2 * np.pi * k / 3)))
    C = np.vstack(cands).T
    C = np.clip(np.nan_to_num(C), 0, SM[:, None])
    d = a4[:, None] * C ** 4 + a2[:, None] * C ** 2 + a1[:, None] * C + a0[:, None]
    d = np.where((C == 0) & (X[:, None] == 0) & (Z[:, None] == 0), np.inf, d)
    j = np.argmin(d, 1)
    return d[np.arange(len(X)), j], C[np.arange(len(X)), j]


def four_price_cont(cF, lam, mu, hgrid=1/640, starts=40, extra=None):
    xg = np.linspace(0, lam, int(round(lam / hgrid)) + 1); zg = np.linspace(0, mu, int(round(mu / hgrid)) + 1)
    X, Z = np.meshgrid(xg, zg, indexing='ij'); X = X.ravel(); Z = Z.ravel()
    d, S = four_min_s(cF, lam, mu, X, Z)
    order = np.argsort(d)[:starts]
    st = [np.array([X[i], Z[i]]) for i in order]
    if extra is not None:
        st += [np.array(e) for e in extra]
    out = [(d[i], np.array([S[i], X[i], Z[i]])) for i in order]
    f = lambda u: four_min_s(cF, lam, mu, np.array([u[0]]), np.array([u[1]]))[0][0]
    for u0 in st:
        r = minimize(f, u0, method='Nelder-Mead', options=dict(xatol=1e-12, fatol=1e-16, maxiter=4000))
        u = np.clip(r.x, [0, 0], [lam, mu])
        dd, ss = four_min_s(cF, lam, mu, np.array([u[0]]), np.array([u[1]]))
        out.append((dd[0], np.array([ss[0], u[0], u[1]])))
    out.sort(key=lambda r: r[0])
    return out


# ---------- physical: analytic min over sigma for given (type, al, be) ----------
def phys_min_sig(cP, lam, mu, al, be, fA, fB, lowA, lowB):
    sbar = lam + mu + 1
    al = np.atleast_1d(al).astype(float); be = np.atleast_1d(be).astype(float)
    fA = np.atleast_1d(fA).astype(float) + 0 * al; fB = np.atleast_1d(fB).astype(float) + 0 * al
    lo = np.where(fA + fB == 0, 0.0, np.maximum(np.where(fA > 0, lowA + 2 * al, -1), np.where(fB > 0, lowB + 2 * be, -1)))
    fS = 1.0
    c2 = cP[6] + 0 * al; c1 = cP[5] + cP[7] * al + cP[8] * be
    c0 = cP[0] + cP[1] * (fS - 4 * fA) + cP[2] * (fS - 4 * fB) + cP[3] * al + cP[4] * be + cP[9] * al * al + cP[10] * be * be + cP[11] * al * be
    with np.errstate(divide='ignore', invalid='ignore'):
        v = np.where(np.abs(c2) > 1e-14, -c1 / (2 * c2), lo)
    C = np.vstack([lo, sbar + 0 * lo, np.clip(np.nan_to_num(v), lo, sbar)]).T
    d = c2[:, None] * C * C + c1[:, None] * C + c0[:, None]
    j = np.argmin(d, 1)
    return d[np.arange(len(al)), j], C[np.arange(len(al)), j], lo


def phys_price_cont(cP, lam, mu, lowA=None, lowB=None, n=401, starts=20):
    lowA = mu if lowA is None else lowA; lowB = lam if lowB is None else lowB
    out = []
    g = np.linspace(0, 1, n)
    # type S (sigma>0): include sigma->0 limit via tiny sigma
    d, S, _ = phys_min_sig(cP, lam, mu, np.zeros(1), np.zeros(1), 0, 0, lowA, lowB)
    s0 = max(S[0], 1e-9)
    out.append((d[0], np.array([s0, 0, 0, 1, 0, 0])))
    for (fA, fB) in [(1, 0), (0, 1), (1, 1)]:
        if (fA, fB) == (1, 1):
            A_, B_ = np.meshgrid(g, g, indexing='ij'); A_ = A_.ravel(); B_ = B_.ravel()
        elif fA:
            A_, B_ = g, 0 * g
        else:
            A_, B_ = 0 * g, g
        d, S, lo = phys_min_sig(cP, lam, mu, A_, B_, fA, fB, lowA, lowB)
        ok = lo <= lam + mu + 1 + 1e-12
        idx = np.where(ok)[0][np.argsort(d[ok])[:starts]]
        for i in idx:
            out.append((d[i], np.array([S[i], A_[i], B_[i], 1, fA, fB])))
            def f(u):
                a = np.clip(u[0], 0, 1) if fA else 0.0; b = np.clip(u[-1], 0, 1) if fB else 0.0
                return phys_min_sig(cP, lam, mu, np.array([a]), np.array([b]), fA, fB, lowA, lowB)[0][0]
            u0 = [A_[i], B_[i]] if (fA and fB) else ([A_[i]] if fA else [B_[i]])
            r = minimize(f, np.array(u0), method='Nelder-Mead', options=dict(xatol=1e-12, fatol=1e-16))
            a = np.clip(r.x[0], 0, 1) if fA else 0.0; b = np.clip(r.x[-1], 0, 1) if fB else 0.0
            dd, ss, lo2 = phys_min_sig(cP, lam, mu, np.array([a]), np.array([b]), fA, fB, lowA, lowB)
            if lo2[0] <= lam + mu + 1 + 1e-12:
                out.append((dd[0], np.array([ss[0], a, b, 1, fA, fB])))
    out.sort(key=lambda r: r[0])
    return out


def cont_cg(lam, mu, P, F, lowA=None, N0=None, maxit=25, tol=1e-9, verbose=False):
    for it in range(maxit):
        res = fp2.solve_maxN_scaled(lam, mu, lp2.phys_rows(P), lp2.four_rows(F), N0=N0)
        cP, cF = fp.coef_maxN(res, lam, mu, N0)
        # warm starts: current support (x,z) of omega
        xF = res.x[P.shape[0]:P.shape[0] + F.shape[0]]
        sup = F[xF > 1e-12][:, 1:3]
        oF = four_price_cont(cF, lam, mu, extra=list(sup))
        oP = phys_price_cont(cP, lam, mu, lowA)
        nF = [p for d, p in oF if d < -tol][:50]; nP = [p for d, p in oP if d < -tol][:50]
        if verbose:
            print(f"    it {it}: N={-res.fun:.10f} min dF={oF[0][0]:.2e} min dP={oP[0][0]:.2e} add {len(nF)}+{len(nP)}", flush=True)
        if (not nF and not nP) or it == maxit - 1:
            return -res.fun, res, P, F, oF[0][0], oP[0][0]
        if nF: F = np.unique(np.round(np.vstack([F, np.array(nF)]), 13), axis=0)
        if nP: P = np.unique(np.round(np.vstack([P, np.array(nP)]), 13), axis=0)


# ---------- dual repair ----------
def ratio_min_four(cF, lam, mu, h=1/320, ns=641, top=300):
    best = []
    sgrid = np.linspace(0, 1, ns)
    xg = np.linspace(0, lam, int(round(lam / h)) + 1); zg = np.linspace(0, mu, int(round(mu / h)) + 1)
    Z, T = np.meshgrid(zg, sgrid, indexing='ij'); Z = Z.ravel(); T = T.ravel()
    for x in xg:
        SM = np.maximum(mu + 1 - x, lam + 1 - Z)
        S = T * SM
        q = S * S + x * x + Z * Z
        ok = q > 1e-300
        m = np.array([S * S, x * x + 0 * S, Z * Z, S * x * Z, S ** 4, S * S * x * x, S * S * Z * Z, x ** 4 + 0 * S, Z ** 4, x * x * Z * Z])
        r = np.where(ok, (cF @ m) / np.where(ok, q, 1), np.inf)
        k = np.argsort(r)[:3]
        best += [(r[i], (T[i], x, Z[i])) for i in k]
    best.sort(key=lambda t: t[0])
    def f(u):
        t, x, z = np.clip(u, [0, 0, 0], [1, lam, mu])
        s = t * max(mu + 1 - x, lam + 1 - z)
        q = s * s + x * x + z * z
        m = np.array([s * s, x * x, z * z, s * x * z, s ** 4, s * s * x * x, s * s * z * z, x ** 4, z ** 4, x * x * z * z])
        return (cF @ m) / q if q > 0 else np.inf
    val = best[0][0]
    for r0, u0 in best[:top // 10]:
        rr = minimize(f, np.array(u0), method='Nelder-Mead', options=dict(xatol=1e-12, fatol=1e-16, maxiter=3000))
        val = min(val, rr.fun)
    val = min(val, cF[0], cF[1], cF[2])     # |v|->0 limit along the axes (quadratic form is diagonal)
    return val


def ratio_min_phys(cP, lam, mu, lowA=None, lowB=None, uniform=False):
    """min of dP (uniform) or dP/sigma over the continuous physical supports"""
    lowA = mu if lowA is None else lowA; lowB = lam if lowB is None else lowB
    sbar = lam + mu + 1
    vals = []
    def dP(sg, al, be, fA, fB):
        sg = np.asarray(sg, float); z0 = 0 * sg
        al = np.asarray(al, float) + z0; be = np.asarray(be, float) + z0
        fS = 1.0
        m = np.array([1 + z0, fS - 4 * fA + z0, fS - 4 * fB + z0, al, be, sg, sg * sg, sg * al, sg * be, al * al, be * be, al * be])
        v = np.tensordot(cP, m, axes=1)
        return v if uniform else v / sg
    sg = np.linspace(0, sbar, 200001)[1:]
    vals.append(dP(sg, 0 * sg, 0 * sg, 0, 0).min())
    if not uniform and cP[0] + cP[1] + cP[2] < 0:
        vals.append(-np.inf)
    g = np.linspace(0, 1, 201); g3 = np.linspace(0, 1, 81); tg = np.linspace(0, 1, 201)
    for (fA, fB) in [(1, 0), (0, 1), (1, 1)]:
        if (fA, fB) == (1, 1):
            A_, B_ = np.meshgrid(g3, g3, indexing='ij'); A_ = A_.ravel(); B_ = B_.ravel()
        elif fA: A_, B_ = g, 0 * g
        else: A_, B_ = 0 * g, g
        lo = np.maximum(np.where(fA, lowA + 2 * A_, -1), np.where(fB, lowB + 2 * B_, -1))
        ok = lo <= sbar
        A_, B_, lo = A_[ok], B_[ok], lo[ok]
        Sg = lo[:, None] + tg[None, :] * (sbar - lo)[:, None]
        v = dP(Sg, A_[:, None] + 0 * Sg, B_[:, None] + 0 * Sg, fA, fB)
        vals.append(v.min())
        # local refine from best
        k = np.argsort(v.min(1))[:20]
        for i in k:
            def f(u):
                t = np.clip(u[0], 0, 1); a = np.clip(u[1], 0, 1) if fA else 0.0; b = np.clip(u[2], 0, 1) if fB else 0.0
                l = max(lowA + 2 * a if fA else -1, lowB + 2 * b if fB else -1)
                if l > sbar: return np.inf
                s = l + t * (sbar - l)
                return dP(np.array([s]), np.array([a]), np.array([b]), fA, fB)[0]
            j = np.argmin(v[i])
            rr = minimize(f, np.array([tg[j], A_[i], B_[i]]), method='Nelder-Mead', options=dict(xatol=1e-12, fatol=1e-16))
            vals.append(rr.fun)
    return min(vals)


def repaired_upper_bound(res, lam, mu, lowA=None, N0=None):
    sbar = lam + mu + 1
    cP, cF = fp.coef_maxN(res, lam, mu, N0)
    rF = ratio_min_four(cF, lam, mu)
    rP = ratio_min_phys(cP, lam, mu, lowA, uniform=(N0 is not None))
    etaF = max(0.0, -rF); etaP = max(0.0, -rP)
    y_ub = res.ineqlin.marginals.copy(); y_eq = res.eqlin.marginals.copy()
    A_ub, b_ub, A_eq, b_eq = lp2.maxN_matrices(lam, mu, np.zeros((12, 1)), np.zeros((10, 1)), N0=N0)
    off = 0 if N0 is None else 1
    y_ub[off + 2: off + 5] -= etaF            # Q rows
    if N0 is None:
        y_eq[2] -= etaP                        # E_sigma row: + etaP*sigma on physical columns
    else:
        y_ub[0] -= etaP                        # P1-linearised row: + etaP on physical columns
    assert np.all(y_ub <= 1e-13), y_ub
    negAN = -(A_ub[:, -1] @ y_ub + A_eq[:, -1] @ y_eq)
    by = b_ub @ y_ub + b_eq @ y_eq
    assert negAN > 0
    return -by / negAN, dict(rF=rF, rP=rP, etaF=etaF, etaP=etaP, theta=1 / negAN)


def run(lam, mu, lowA=None, verbose=True, P=None, F=None):
    t0 = time.time()
    if P is None:
        P = lp2.build_phys(lam, mu, 1 / 40, lowA=lowA); F = lp2.build_four(lam, mu, 1 / 40)
    # 1. no-P1 continuum
    N1, res1, P, F, mF, mP = cont_cg(lam, mu, P, F, lowA, None, verbose=verbose)
    UB0, info0 = repaired_upper_bound(res1, lam, mu, lowA, None)
    nP = P.shape[0]
    mass = res1.x[:nP].sum() / N1
    if verbose:
        print(f"  no-P1 continuum: N={N1:.10f} (pricing residuals {mF:.1e},{mP:.1e}); repaired-dual UB={UB0:.10f} {info0}; phys mass={mass:.4f} vs N", flush=True)
    rec = dict(noP1=N1, UB_noP1=UB0, info0=info0, mass=mass)
    if mass <= N1 + 1e-9:
        rec.update(LB=N1, UB=UB0, P1_binding=False)
    else:
        # 2. linearised-P1 fixed-point iteration from N0 = UB0 (valid upper bounds all along)
        N0 = UB0
        for k in range(60):
            Nk, resk, P, F, mF, mP = cont_cg(lam, mu, P, F, lowA, N0, verbose=False)
            UBk, infok = repaired_upper_bound(resk, lam, mu, lowA, N0)
            if verbose:
                print(f"    P1-lin iter {k}: N0={N0:.10f} -> f(N0)={Nk:.10f}, repaired UB={UBk:.10f}", flush=True)
            if UBk >= N0 - 1e-10:      # no further progress (repair slack dominates)
                break
            N0 = UBk
        # lower bound: solve with N0' slightly below current value so that f(N0') >= N0'
        N0l = Nk - 1e-7
        NL, resL, P, F, _, _ = cont_cg(lam, mu, P, F, lowA, N0l, verbose=False)
        LB = NL if NL >= N0l else None
        rec.update(LB=LB, UB=N0, P1_binding=True, last=dict(f=Nk, UB=UBk, info=infok))
    rec['time'] = time.time() - t0
    return rec, P, F


if __name__ == '__main__':
    lam, mu = float(sys.argv[1]), float(sys.argv[2])
    variant = sys.argv[3] if len(sys.argv) > 3 else 'full'
    lowA = lam if variant == 'weak' else None
    tag = f"{lam}_{mu}_{variant}"
    P = F = None
    for pre in ("pool4_", "pool_"):
        try:
            P = np.load(f"{pre}{tag}_P.npy"); F = np.load(f"{pre}{tag}_F.npy"); print("loaded", pre, tag, flush=True); break
        except Exception:
            pass
    if P is not None:   # always add the 1/20 grid for robustness
        P = np.unique(np.round(np.vstack([P, lp2.build_phys(lam, mu, 1/20, lowA=lowA)]), 12), axis=0)
        F = np.unique(np.round(np.vstack([F, lp2.build_four(lam, mu, 1/20)]), 12), axis=0)
    rec, P, F = run(lam, mu, lowA, P=P, F=F)
    print(tag, "CONTINUUM:", json.dumps(rec, default=float))
    json.dump(rec, open(f"cont_{tag}.json", "w"), default=float, indent=1)
