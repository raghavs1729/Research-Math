"""
Blind leading-order LP relaxation for extremal failures (A,B,C) in Z/p.

Scaling: a = lam R, b = mu R, r = R (leading order), s = a+b+r -> sbar R with sbar = lam+mu+1, p = N R.

Physical measure nu = (1/R) sum_{t != 0} delta_{(sigma(t)/R, alpha(t)/R, beta(t)/R ; flags)}
  flags: fS = [sigma(t)>0], fA = [alpha(t)>0], fB = [beta(t)>0]  (types S, A, B, AB; type 0 is the slack of P1)
Fourier measure omega = sum_{k != 0} delta_{(|S^(k)|/R, |A^(k)|/R, |B^(k)|/R)}; w = Re(A^B^conj S^)/R^3
  eliminated: only constraint involving w is sum_k w = N lam mu, and |w|<= s x z, so it becomes
  int sxz domega >= N lam mu - lam mu sbar  (k=0 term w_0 = lam mu sbar).
"Dust" (frequencies with |.|/R -> 0, total mass ~ N R) can carry quadratic moments with zero
quartic/cubic moments, so the three Parseval constraints become <=.

Constraints for fixed N (variables nu_i >= 0, omega_j >= 0):
 P1  sum nu_i <= N                                  (|S-S|-1 <= p-1)
 P2  int alpha = lam^2, int beta = mu^2, int sigma = sbar^2   (sum_t rho = |X|^2, rho(0)=|X|)
 P3a nu(fS) - 4 nu(fA) <= W ;  P3b nu(fS) - 4 nu(fB) <= W ;  W = 3(mu-lam+1)
 Q   int s^2 <= N sbar - sbar^2 ; int x^2 <= N lam - lam^2 ; int z^2 <= N mu - mu^2
 C   int sxz >= N lam mu - lam mu sbar
 F   sbar^4 + int s^4 = N int sigma^2 ; sbar^2 lam^2 + int s^2x^2 = N int sigma alpha ;
     sbar^2 mu^2 + int s^2 z^2 = N int sigma beta ; lam^4 + int x^4 = N int alpha^2 ;
     mu^4 + int z^4 = N int beta^2 ; lam^2 mu^2 + int x^2 z^2 = N int alpha beta
Supports:
 type S : alpha=beta=0, 0<sigma<=sbar
 type A : beta=0, 0<=alpha<=1, mu+2alpha <= sigma <= sbar      (weak variant: lam+2alpha)
 type B : alpha=0, 0<=beta<=1, lam+2beta <= sigma <= sbar
 type AB: 0<=alpha,beta<=1, max(mu+2alpha, lam+2beta) <= sigma <= sbar
 Fourier: 0<=x<=lam, 0<=z<=mu, 0<=s<=max(mu+1-x, lam+1-z)   (union of s+x<=mu+1, s+z<=lam+1)
"""
import numpy as np
import scipy.sparse as sp
from scipy.optimize import linprog
import time

TOL = 1e-12


def _grid(lo, hi, h, include_lo=True, include_hi=True, strict_lo=False):
    """grid points k*h in [lo,hi] (k integer) plus endpoints."""
    k0 = int(np.ceil(lo / h - 1e-9))
    k1 = int(np.floor(hi / h + 1e-9))
    pts = [k * h for k in range(k0, k1 + 1)]
    if include_lo:
        pts.append(lo)
    if include_hi:
        pts.append(hi)
    pts = np.array(sorted(pts))
    pts = pts[(pts >= lo - 1e-12) & (pts <= hi + 1e-12)]
    if strict_lo:
        pts = pts[pts > lo + 1e-12]
    # dedupe
    out = [pts[0]] if len(pts) else []
    for v in pts[1:]:
        if v - out[-1] > 1e-10:
            out.append(v)
    return np.array(out)


def build_phys(lam, mu, h, weak=False, lowA=None, lowB=None):
    """physical candidate points. returns dict of arrays sig, alp, bet, fS, fA, fB."""
    sbar = lam + mu + 1.0
    if lowA is None:
        lowA = lam if weak else mu      # alpha>0 => sigma >= lowA + 2 alpha
    if lowB is None:
        lowB = lam                      # beta>0  => sigma >= lowB + 2 beta
    ag = _grid(0.0, 1.0, h)
    rows = []
    # type S
    for sg in _grid(0.0, sbar, h, strict_lo=True):
        rows.append((sg, 0.0, 0.0, 1, 0, 0))
    # type A
    for al in ag:
        lo = lowA + 2 * al
        if lo <= sbar + 1e-12:
            for sg in _grid(lo, sbar, h):
                rows.append((sg, al, 0.0, 1, 1, 0))
    # type B
    for be in ag:
        lo = lowB + 2 * be
        if lo <= sbar + 1e-12:
            for sg in _grid(lo, sbar, h):
                rows.append((sg, 0.0, be, 1, 0, 1))
    # type AB
    for al in ag:
        for be in ag:
            lo = max(lowA + 2 * al, lowB + 2 * be)
            if lo <= sbar + 1e-12:
                for sg in _grid(lo, sbar, h):
                    rows.append((sg, al, be, 1, 1, 1))
    a = np.array(rows)
    return dict(sig=a[:, 0], alp=a[:, 1], bet=a[:, 2], fS=a[:, 3], fA=a[:, 4], fB=a[:, 5])


def build_four(lam, mu, h, smax_fn=None):
    xg = _grid(0.0, lam, h)
    zg = _grid(0.0, mu, h)
    S, X, Z = [], [], []
    for x in xg:
        for z in zg:
            smax = max(mu + 1 - x, lam + 1 - z) if smax_fn is None else smax_fn(x, z)
            sg = _grid(0.0, smax, h)
            for s in sg:
                if s == 0 and x == 0 and z == 0:
                    continue
                S.append(s); X.append(x); Z.append(z)
    return dict(s=np.array(S), x=np.array(X), z=np.array(Z))


def phys_cols(P):
    """rows of the physical column (not multiplied by N): order
    [P1, P3a, P3b, P2a, P2b, P2c, sig^2, sig*al, sig*be, al^2, be^2, al*be]"""
    sg, al, be, fS, fA, fB = P['sig'], P['alp'], P['bet'], P['fS'], P['fA'], P['fB']
    return np.vstack([np.ones_like(sg), fS - 4 * fA, fS - 4 * fB, al, be, sg,
                      sg * sg, sg * al, sg * be, al * al, be * be, al * be])


def four_cols(F):
    """[s^2, x^2, z^2, sxz, s^4, s^2x^2, s^2z^2, x^4, z^4, x^2z^2]"""
    s, x, z = F['s'], F['x'], F['z']
    return np.vstack([s * s, x * x, z * z, s * x * z, s ** 4, s * s * x * x, s * s * z * z,
                      x ** 4, z ** 4, x * x * z * z])


def build_feas_lp(N, lam, mu, Pc, Fc, dust=True):
    """Feasibility LP at fixed N. Pc = phys_cols, Fc = four_cols.
    variable order: [nu (nP), omega (nF)].
    Returns c, A_ub, b_ub, A_eq, b_eq."""
    sbar = lam + mu + 1.0
    W = 3 * (mu - lam + 1)
    nP = Pc.shape[1]; nF = Fc.shape[1]
    Z_P = np.zeros(nP); Z_F = np.zeros(nF)
    ub_rows, ub_rhs, eq_rows, eq_rhs = [], [], [], []
    # P1
    ub_rows.append(np.concatenate([Pc[0], Z_F])); ub_rhs.append(N)
    # P3
    ub_rows.append(np.concatenate([Pc[1], Z_F])); ub_rhs.append(W)
    ub_rows.append(np.concatenate([Pc[2], Z_F])); ub_rhs.append(W)
    # P2
    eq_rows.append(np.concatenate([Pc[3], Z_F])); eq_rhs.append(lam ** 2)
    eq_rows.append(np.concatenate([Pc[4], Z_F])); eq_rhs.append(mu ** 2)
    eq_rows.append(np.concatenate([Pc[5], Z_F])); eq_rhs.append(sbar ** 2)
    # Q (Parseval)
    qrhs = [N * sbar - sbar ** 2, N * lam - lam ** 2, N * mu - mu ** 2]
    for i in range(3):
        row = np.concatenate([Z_P, Fc[i]])
        if dust:
            ub_rows.append(row); ub_rhs.append(qrhs[i])
        else:
            eq_rows.append(row); eq_rhs.append(qrhs[i])
    # C (cubic)  -int sxz <= -(N lam mu - lam mu sbar)
    ub_rows.append(np.concatenate([Z_P, -Fc[3]])); ub_rhs.append(-(N * lam * mu - lam * mu * sbar))
    # F (quartic links):  int four - N int phys = - k0 term
    k0 = [sbar ** 4, sbar ** 2 * lam ** 2, sbar ** 2 * mu ** 2, lam ** 4, mu ** 4, lam ** 2 * mu ** 2]
    for i in range(6):
        eq_rows.append(np.concatenate([-N * Pc[6 + i], Fc[4 + i]])); eq_rhs.append(-k0[i])
    A_ub = sp.csr_matrix(np.array(ub_rows)); A_eq = sp.csr_matrix(np.array(eq_rows))
    c = np.zeros(nP + nF)
    return c, A_ub, np.array(ub_rhs), A_eq, np.array(eq_rhs)


def feasible(N, lam, mu, Pc, Fc, dust=True, opts=None):
    c, A_ub, b_ub, A_eq, b_eq = build_feas_lp(N, lam, mu, Pc, Fc, dust)
    o = dict(presolve=True, primal_feasibility_tolerance=1e-9, dual_feasibility_tolerance=1e-9)
    if opts:
        o.update(opts)
    res = linprog(c, A_ub=A_ub, b_ub=b_ub, A_eq=A_eq, b_eq=b_eq, bounds=(0, None),
                  method='highs', options=o)
    return res.status == 0, res


def bisect(lam, mu, Pc, Fc, lo, hi, tol=1e-5, dust=True, verbose=False):
    """lo must be feasible, hi infeasible."""
    flo, _ = feasible(lo, lam, mu, Pc, Fc, dust)
    fhi, _ = feasible(hi, lam, mu, Pc, Fc, dust)
    assert flo and not fhi, (lo, flo, hi, fhi)
    while hi - lo > tol:
        m = 0.5 * (lo + hi)
        f, _ = feasible(m, lam, mu, Pc, Fc, dust)
        if verbose:
            print(f"   N={m:.7f} feasible={f}", flush=True)
        if f:
            lo = m
        else:
            hi = m
    return lo, hi


def build_maxN_lp(lam, mu, Pc, Fc, dust=True, with_P1_linear=None):
    """Direct LP with nu' = N nu: variables [nu' (nP), omega (nF), N]; maximize N.
    P1 (nu'(all) <= N^2) dropped unless with_P1_linear=N0 is given (then nu'(all) <= N0*N,
    valid when N <= N0... used only for checking)."""
    sbar = lam + mu + 1.0
    W = 3 * (mu - lam + 1)
    nP = Pc.shape[1]; nF = Fc.shape[1]
    Z_P = np.zeros(nP); Z_F = np.zeros(nF)
    ub_rows, ub_rhs, eq_rows, eq_rhs = [], [], [], []
    if with_P1_linear is not None:
        ub_rows.append(np.concatenate([Pc[0], Z_F, [-with_P1_linear]])); ub_rhs.append(0.0)
    ub_rows.append(np.concatenate([Pc[1], Z_F, [-W]])); ub_rhs.append(0.0)
    ub_rows.append(np.concatenate([Pc[2], Z_F, [-W]])); ub_rhs.append(0.0)
    eq_rows.append(np.concatenate([Pc[3], Z_F, [-lam ** 2]])); eq_rhs.append(0.0)
    eq_rows.append(np.concatenate([Pc[4], Z_F, [-mu ** 2]])); eq_rhs.append(0.0)
    eq_rows.append(np.concatenate([Pc[5], Z_F, [-sbar ** 2]])); eq_rhs.append(0.0)
    qN = [sbar, lam, mu]; qc = [-sbar ** 2, -lam ** 2, -mu ** 2]
    for i in range(3):
        row = np.concatenate([Z_P, Fc[i], [-qN[i]]])
        if dust:
            ub_rows.append(row); ub_rhs.append(qc[i])
        else:
            eq_rows.append(row); eq_rhs.append(qc[i])
    ub_rows.append(np.concatenate([Z_P, -Fc[3], [lam * mu]])); ub_rhs.append(lam * mu * sbar)
    k0 = [sbar ** 4, sbar ** 2 * lam ** 2, sbar ** 2 * mu ** 2, lam ** 4, mu ** 4, lam ** 2 * mu ** 2]
    for i in range(6):
        eq_rows.append(np.concatenate([-Pc[6 + i], Fc[4 + i], [0.0]])); eq_rhs.append(-k0[i])
    A_ub = sp.csr_matrix(np.array(ub_rows)); A_eq = sp.csr_matrix(np.array(eq_rows))
    c = np.zeros(nP + nF + 1); c[-1] = -1.0
    return c, A_ub, np.array(ub_rhs), A_eq, np.array(eq_rhs)


def maxN(lam, mu, Pc, Fc, dust=True, Nmax=1000.0):
    c, A_ub, b_ub, A_eq, b_eq = build_maxN_lp(lam, mu, Pc, Fc, dust)
    n = len(c)
    bounds = [(0, None)] * (n - 1) + [(0, Nmax)]
    res = linprog(c, A_ub=A_ub, b_ub=b_ub, A_eq=A_eq, b_eq=b_eq, bounds=bounds, method='highs',
                  options=dict(primal_feasibility_tolerance=1e-9, dual_feasibility_tolerance=1e-9))
    return res
