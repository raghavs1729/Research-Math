"""Column generation for the max-N LP over a fine nested grid; then bisection (with P1) on the
generated columns.  maxN over generated columns == maxN over the whole fine grid once no fine-grid
column has negative reduced cost."""
import numpy as np, time, sys
import lp2


def price_four_chunked(res, lam, mu, hf, tol=1e-10, keep=400, smax=None):
    smax = smax or lp2.smax_default(lam, mu)
    xg = lp2.dedupe_sorted(np.concatenate([lp2.kgrid(0, lam, hf), [lam]]))
    zg = lp2.dedupe_sorted(np.concatenate([lp2.kgrid(0, mu, hf), [mu]]))
    best_d, best_pts = [], []
    gmin = np.inf
    for x in xg:
        Z = zg
        SM = smax(x + 0 * Z, Z)
        nmax = int(np.floor(SM.max() / hf + 1e-9))
        ks = np.arange(0, nmax + 1) * hf
        Sg = ks[None, :] + 0 * Z[:, None]
        mask = Sg < SM[:, None] - 1e-10
        S1 = Sg[mask]; Z1 = np.repeat(Z, mask.sum(1))
        S = np.concatenate([S1, SM]); Za = np.concatenate([Z1, Z]); Xa = x + 0 * S
        k = ~((S == 0) & (Xa == 0) & (Za == 0))
        F = np.column_stack([S[k], Xa[k], Za[k]])
        if len(F) == 0:
            continue
        _, dF = lp2.reduced_costs_maxN(res, lam, mu, np.zeros((12, 0)), lp2.four_rows(F))
        gmin = min(gmin, dF.min())
        sel = dF < -tol
        if sel.any():
            best_d.append(dF[sel]); best_pts.append(F[sel])
    if not best_d:
        return np.zeros((0, 3)), gmin
    d = np.concatenate(best_d); pts = np.vstack(best_pts)
    o = np.argsort(d)[:keep]
    return pts[o], gmin


def phys_chunks(lam, mu, hf, lowA=None, lowB=None):
    """yield physical candidate points of the hf grid in chunks (per alpha value)."""
    sbar = lam + mu + 1.0
    lowA = mu if lowA is None else lowA
    lowB = lam if lowB is None else lowB
    ag = lp2.kgrid(0.0, 1.0, hf)
    def sig_range(lo):
        g = lp2.kgrid(lo, sbar, hf)
        return lp2.dedupe_sorted(np.concatenate([g[(g > lo + 1e-10) & (g < sbar - 1e-10)], [lo, sbar]]))
    g = lp2.kgrid(0.0, sbar, hf); g = g[g > 1e-12]
    g = lp2.dedupe_sorted(np.concatenate([g[g < sbar - 1e-10], [sbar]]))
    yield np.column_stack([g, 0 * g, 0 * g, 1 + 0 * g, 0 * g, 0 * g])
    out = []
    for be in ag:
        sg = sig_range(lowB + 2 * be)
        out.append(np.column_stack([sg, 0 * sg, be + 0 * sg, 1 + 0 * sg, 0 * sg, 1 + 0 * sg]))
    yield np.vstack(out)
    for al in ag:
        out = []
        sg = sig_range(lowA + 2 * al)
        out.append(np.column_stack([sg, al + 0 * sg, 0 * sg, 1 + 0 * sg, 1 + 0 * sg, 0 * sg]))
        for be in ag:
            lo = max(lowA + 2 * al, lowB + 2 * be)
            if lo <= sbar + 1e-12:
                sg = sig_range(lo)
                out.append(np.column_stack([sg, al + 0 * sg, be + 0 * sg, 1 + 0 * sg, 1 + 0 * sg, 1 + 0 * sg]))
        yield np.vstack(out)


def price_phys(res, lam, mu, hf, lowA=None, tol=1e-10, keep=400):
    best_d, best_pts = [], []; gmin = np.inf
    for Pf in phys_chunks(lam, mu, hf, lowA):
        dP, _ = lp2.reduced_costs_maxN(res, lam, mu, lp2.phys_rows(Pf), np.zeros((10, 0)))
        gmin = min(gmin, dP.min())
        sel = dP < -tol
        if sel.any():
            best_d.append(dP[sel]); best_pts.append(Pf[sel])
    if not best_d:
        return np.zeros((0, 6)), gmin
    d = np.concatenate(best_d); pts = np.vstack(best_pts)
    o = np.argsort(d)[:keep]
    return pts[o], gmin


def cg(lam, mu, h0, hf, lowA=None, keep=400, maxit=200, verbose=False, dust=True):
    t0 = time.time()
    P = lp2.build_phys(lam, mu, h0, lowA=lowA); F = lp2.build_four(lam, mu, h0)
    it = 0
    while True:
        it += 1
        res, _ = lp2.solve_maxN(lam, mu, lp2.phys_rows(P), lp2.four_rows(F), dust=dust)
        assert res.status == 0, res.message
        newF, gF = price_four_chunked(res, lam, mu, hf, keep=keep)
        newP, gP = price_phys(res, lam, mu, hf, lowA=lowA, keep=keep)
        if verbose:
            print(f"  it {it}: N={-res.fun:.8f} nP={len(P)} nF={len(F)} minredF={gF:.2e} minredP={gP:.2e} "
                  f"add {len(newF)}+{len(newP)}  {time.time()-t0:.1f}s", flush=True)
        if len(newF) == 0 and len(newP) == 0:
            break
        if it >= maxit:
            print("  maxit reached"); break
        F = np.vstack([F, newF]); P = np.vstack([P, newP])
        # drop exact duplicates
        F = np.unique(np.round(F, 12), axis=0); P = np.unique(np.round(P, 12), axis=0)
    return -res.fun, res, P, F, time.time() - t0


if __name__ == '__main__':
    lam, mu = float(sys.argv[1]), float(sys.argv[2])
    nf = int(sys.argv[3])
    lowA = None
    if len(sys.argv) > 4 and sys.argv[4] == 'weak':
        lowA = lam
    N, res, P, F, T = cg(lam, mu, 1 / 10, 1 / nf, lowA=lowA, verbose=True)
    print(f"CG maxN over full 1/{nf} grid: {N:.8f}  ({T:.1f}s)")
    Pr, Fr = lp2.phys_rows(P), lp2.four_rows(F)
    t = time.time()
    br, err = lp2.bisect(lam, mu, Pr, Fr, N - 0.05, N + 0.01, tol=1e-7)
    print(f"bisection (with P1) on generated columns: {br} err={err}  ({time.time()-t:.1f}s)")
