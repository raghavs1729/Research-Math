import os as _os
ROOT = _os.path.normpath(_os.path.join(_os.path.dirname(_os.path.abspath(__file__)), '../..'))  # the folder largeprime/
"""Banded cells: one parametric certificate (Theorem E form) valid for all R in [R1, R2] and all integer (a, b)
with (a/R, b/R) in the cell.  Differences from Theorem E (scripts/cover/lp/pipe2.py, exact/vpc2.py):
  delta = 1/R in [da, db] = [1/R2, 1/R1];  Fourier domain with rho = 1 - 3 da (largest);  physical offset -3 db;
  NEW: alpha/R >= da when alpha > 0 (alpha >= 1 is an integer), same for beta;  objective on delta in [da, db]."""
import sys, os, time, json, itertools
import numpy as np
from fractions import Fraction as Fr
sys.path.insert(0, (ROOT + '/scripts/cover/lp'))
sys.path.insert(0, (ROOT + '/scripts/cover/exact'))
_cwd = os.getcwd(); os.chdir((ROOT + '/scripts/cover/lp'))
import pcell2 as PC, pipe2, vpc2, cc, physqp
from pcell2 import Cell, rows_four17, rows_phys17, ORDER
from cc import obj_row, four_samples
from physqp import qpmin
from polyqp import qp_min_polytope
os.chdir(_cwd)

# fail fast in the exact Bernstein checks during the search (a failure only triggers another exchange round)
import mpoly as _mp
_cb0 = _mp.certify_box
def _cb(p, box, strict=True, maxdepth=18, maxboxes=4000, margin=Fr(0), keep=None, pt_ok=None):
    return _cb0(p, box, strict=strict, maxdepth=min(maxdepth, 18), maxboxes=min(maxboxes, 4000), margin=margin, keep=keep, pt_ok=pt_ok)
vpc2.certify_box = _cb
_qp0 = vpc2.qp_min_polytope
_qpmemo = {}
def _qpm(Q, c, c0, A, bb):
    key = (tuple(map(tuple, Q)), tuple(c), c0, tuple(map(tuple, A)), tuple(bb))
    if key not in _qpmemo:
        if len(_qpmemo) > 200000: _qpmemo.clear()
        _qpmemo[key] = _qp0(Q, c, c0, A, bb)
    return _qpmemo[key]
vpc2.qp_min_polytope = _qpm
BAND_TMIN = 2e-4

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import fastF

# optional: certificates with w = 0 (no AM-GM loss in the inner region); used as a fallback for edge cells
W_ZERO = False
_solve0 = PC.solve
def _solve_w(cell, Fs, Ps, Os, kO=10.0, bound=500.0, inner_in_D=True):
    if not W_ZERO: return _solve0(cell, Fs, Ps, Os, kO, bound, inner_in_D)
    import scipy.optimize as so
    _lp = so.linprog
    def lp_w(c, A_ub=None, b_ub=None, bounds=None, **kw):
        bounds = list(bounds); j = PC.iF['w']
        bounds[j] = (0.0, 0.0); bounds[j + 1] = (0.0, 0.0)
        return _lp(c, A_ub=A_ub, b_ub=b_ub, bounds=bounds, **kw)
    PC.linprog = lp_w
    try: return _solve0(cell, Fs, Ps, Os, kO, bound, inner_in_D)
    finally: PC.linprog = _lp
PC.solve = _solve_w

# optional: LP rows that make the AM-GM inner check of Lemma F pass (linear sufficient condition):
#   |w| <= AMGM_C * Ps  at mu in {m1, m2}, and on samples (S, X, Z) of the inner region
#   (1-k) Ps S + Px X + Pz Z - S^2 + s2x2 S X + s2z2 S Z + x4 X^2 + z4 Z^2 + (x2z2 + AMGM_C/(4k) w) X Z >= t * ETA_H (S + X + Z)
#   (this lower-bounds H_k of vpc2.check_F since w^2/(4 k Ps) <= AMGM_C |w| / (4 k) when |w| <= AMGM_C Ps).
AMGM_C = None; AMGM_K = 0.9; ETA_H = 1e-3
AMGM_PTS = {}     # mu -> list of extra (S, X, Z) points (exchange)
_solve1 = PC.solve
def _solve_amgm(cell, Fs, Ps, Os, kO=10.0, bound=500.0, inner_in_D=True):
    if AMGM_C is None: return _solve1(cell, Fs, Ps, Os, kO, bound, inner_in_D)
    import scipy.optimize as so
    _lp = so.linprog
    O = PC.ORDER; IT = PC.IT; NVv = PC.NV
    rows = []; rhs = []
    for mu in (cell.m1, cell.m2):
        T, c0 = cell.theta_map(cell.lc, mu)
        r = -(T[O.index('w')] + AMGM_C*T[O.index('Ps')]); r = r.copy(); r[IT] = 0.0
        rows.append(r); rhs.append(0.0)
        L2 = cell.l2**2; M2 = mu**2; k = AMGM_K
        pts = [(S, X, Z) for S in (0.0, 0.01, 0.03, 0.08, 0.15) for X in list(np.linspace(0, L2, 5)) + [0.01*L2, 0.05*L2]
               for Z in [0.0, 0.01, 0.03, 0.07, 0.15, 0.3, 0.6] + list(np.linspace(0, M2, 6))[1:]]
        pts += AMGM_PTS.get(round(mu, 12), [])
        for (S, X, Z) in pts:
                    h = np.zeros(17)
                    h[O.index('Ps')] = (1 - k)*S; h[O.index('Px')] = X; h[O.index('Pz')] = Z; h[O.index('s4')] = S*S
                    h[O.index('s2x2')] = S*X; h[O.index('s2z2')] = S*Z; h[O.index('x4')] = X*X; h[O.index('z4')] = Z*Z
                    h[O.index('x2z2')] = X*Z; h[O.index('w')] = AMGM_C/(4*k)*X*Z
                    row = -(h @ T); row = row.copy(); row[IT] = ETA_H*(S + X + Z)
                    rows.append(row); rhs.append(float(h @ c0))
    Ra = np.array(rows); Rb = np.array(rhs)
    sc = np.maximum(np.abs(Ra).max(axis=1), 1e-12); Ra = Ra/sc[:, None]; Rb = Rb/sc
    def lp_a(c, A_ub=None, b_ub=None, bounds=None, **kw):
        n = A_ub.shape[1]
        extra = np.hstack([Ra, np.zeros((Ra.shape[0], n - NVv))]) if n > NVv else Ra
        return _lp(c, A_ub=np.vstack([A_ub, extra]), b_ub=np.concatenate([b_ub, Rb]), bounds=bounds, **kw)
    PC.linprog = lp_a
    try: return _solve1(cell, Fs, Ps, Os, kO, bound, inner_in_D)
    finally: PC.linprog = _lp
PC.solve = _solve_amgm

ALPHA_CUT = True   # sigma/R >= mu - alpha/R when alpha >= 1 (since 3 <= 3 alpha); same for beta

def phys_samples_b(la, lb, Smax, n, rng, amin, mu=None, lam=None):
    out = []
    def piece(IA, IB, m):
        al = amin + rng.random(m)*(1 - amin) if IA else np.zeros(m); be = amin + rng.random(m)*(1 - amin) if IB else np.zeros(m)
        if IA: al[: m//5] = 1.0; al[m//5: 2*m//5] = amin*(1 + 10**(-3*rng.random(m//5)) - 10**(-3)) ; al[2*m//5 - 3: 2*m//5] = amin
        if IB: be[2*m//5: 3*m//5] = 1.0; be[3*m//5: 4*m//5] = amin*(1 + 10**(-3*rng.random(m//5)) - 10**(-3)); be[4*m//5 - 3: 4*m//5] = amin
        lo = np.zeros(m)
        if IA: lo = np.maximum(lo, la + 2*al)
        if IB: lo = np.maximum(lo, lb + 2*be)
        if ALPHA_CUT and IA and mu is not None: lo = np.maximum(lo, mu - al)
        if ALPHA_CUT and IB and lam is not None: lo = np.maximum(lo, lam - be)
        ok = lo <= Smax; al, be, lo = al[ok], be[ok], lo[ok]; m2 = len(lo)
        sg = lo + rng.random(m2)*(Smax - lo); sg[: m2//3] = lo[: m2//3]; sg[m2//3: m2//2] = Smax
        return np.column_stack([sg, al, be, np.full(m2, IA*1.0), np.full(m2, IB*1.0)])
    out += [piece(1, 1, n), piece(1, 0, n), piece(0, 1, n)]
    sg = rng.random(n)*Smax; sg[0] = Smax; sg[1:20] = 10**(-6*rng.random(19))
    out.append(np.column_stack([sg, 0*sg, 0*sg, 0*sg, 0*sg]))
    return np.vstack(out)

def phys_minimisers_b(y, la, lb, Smax, amin, mu=None, lam=None):
    ya, yb, yc, z0, zA, zB = y[:6]; s4, s2x2, s2z2, x4, z4, x2z2 = y[9:15]; zD = y[16]
    out = []
    v = qpmin(np.array([[-s4]]), np.array([yc]), z0 + zA + zB + zD, np.array([[1.0], [-1.0]]), np.array([0.0, Smax]))
    if v[1] is not None: out.append([max(v[1][0], 1e-12), 0, 0, 0, 0])
    A2 = np.array([[0, 1.0], [0, -1.0], [-1.0, 0], [1.0, -2.0], [1.0, 1.0]])
    cutA = -mu if (ALPHA_CUT and mu is not None) else 10.0
    cutB = -lam if (ALPHA_CUT and lam is not None) else 10.0
    v = qpmin(np.array([[-s4, -s2x2/2], [-s2x2/2, -x4]]), np.array([yc, ya]), z0 - 3*zA + zB - 3*zD, A2, np.array([-amin, 1.0, Smax, -la, cutA]))
    if v[1] is not None: out.append([v[1][0], v[1][1], 0, 1, 0])
    v = qpmin(np.array([[-s4, -s2z2/2], [-s2z2/2, -z4]]), np.array([yc, yb]), z0 + zA - 3*zB - 3*zD, A2, np.array([-amin, 1.0, Smax, -lb, cutB]))
    if v[1] is not None: out.append([v[1][0], 0, v[1][1], 0, 1])
    Q = np.array([[-s4, -s2x2/2, -s2z2/2], [-s2x2/2, -x4, -x2z2/2], [-s2z2/2, -x2z2/2, -z4]])
    A3 = np.array([[0, 1, 0], [0, -1, 0], [0, 0, 1], [0, 0, -1], [-1, 0, 0], [1, -2, 0], [1, 0, -2], [1, 1, 0], [1, 0, 1]], dtype=float)
    v = qpmin(Q, np.array([yc, ya, yb]), z0 - 3*zA - 3*zB - 3*zD, A3, np.array([-amin, 1, -amin, 1, Smax, -la, -lb, cutA, cutB]))
    if v[1] is not None: out.append([v[1][0], v[1][1], v[1][2], 1, 1])
    return np.array(out)

def check_P_b(C, d0, amin):
    """vpc2.check_P with alpha >= amin when IA and beta >= amin when IB (exact)."""
    l1, l2, m1, m2 = C.cell; Q = C.Q; rep = {}; Smax = l2 + m2 + C.rho; e = 3*d0; wit = {}
    s4, s2x2, s2z2, x4, z4, x2z2 = (Q[k] for k in ('s4', 's2x2', 's2z2', 'x4', 'z4', 'x2z2'))
    worst = {}
    for lam in (l1, l2):
        for mu in (m1, m2):
            z0, zA, zB, zD, yc = (C.p(k, lam, mu) for k in ('z0', 'zA', 'zB', 'zD', 'yc'))
            worst['P0'] = min(worst.get('P0', z0), z0, zA, zB, zD)
            v = qp_min_polytope([[-s4]], [yc], z0 + zA + zB + zD, [[Fr(1)], [Fr(-1)]], [Fr(0), Smax])
            worst['PS'] = min(worst.get('PS', v[0]), v[0])
            if v[0] < 0: wit.setdefault('PS', []).append((float(lam), float(mu), [float(v[1][0]), 0, 0, 0, 0]))
    def piece(IA, IB, name):
        cA = 1 - 4*IA; cB = 1 - 4*IB; cD = 1 - 4*max(IA, IB); w = None
        for lc_ in ['l1', 'l2'] + ((['var', 'var2'] if ALPHA_CUT else ['var']) if IB else []):
            for mc_ in ['m1', 'm2'] + ((['var', 'var2'] if ALPHA_CUT else ['var']) if IA else []):
                lam_aff = {'l1': (l1, (0, 0, 0)), 'l2': (l2, (0, 0, 0)), 'var': (e, (1, 0, -2)), 'var2': (0, (1, 0, 1))}[lc_]
                mu_aff = {'m1': (m1, (0, 0, 0)), 'm2': (m2, (0, 0, 0)), 'var': (e, (1, -2, 0)), 'var2': (0, (1, 1, 0))}[mc_]
                def mult(k):
                    a, bl, bm = C.P[k]
                    return a + bl*lam_aff[0] + bm*mu_aff[0], [bl*Fr(lam_aff[1][i]) + bm*Fr(mu_aff[1][i]) for i in range(3)]
                Qm = [[Fr(0)]*3 for _ in range(3)]; c = [Fr(0)]*3; c0 = Fr(0)
                for k, idx in (('ya', 1), ('yb', 2), ('yc', 0)):
                    if (k == 'ya' and not IA) or (k == 'yb' and not IB): continue
                    const, lin = mult(k); c[idx] += const
                    for i in range(3): Qm[i][idx] += lin[i]/2; Qm[idx][i] += lin[i]/2
                for k, coef in (('z0', 1), ('zA', cA), ('zB', cB), ('zD', cD)):
                    const, lin = mult(k); c0 += coef*const
                    for i in range(3): c[i] += coef*lin[i]
                Qm[0][0] -= s4; Qm[0][1] -= s2x2/2; Qm[1][0] -= s2x2/2; Qm[0][2] -= s2z2/2; Qm[2][0] -= s2z2/2
                Qm[1][1] -= x4; Qm[2][2] -= z4; Qm[1][2] -= x2z2/2; Qm[2][1] -= x2z2/2
                A = []; b = []
                def add(row, rhs): A.append([Fr(r) for r in row]); b.append(Fr(rhs))
                add((0, 1, 0), -amin if IA else 0); add((0, -1, 0), 1 if IA else 0)
                add((0, 0, 1), -amin if IB else 0); add((0, 0, -1), 1 if IB else 0)
                add((-1, 0, 0), Smax); add((1, 0, 0), 0)
                for (aff, lo, hi) in ((lam_aff, l1, l2), (mu_aff, m1, m2)):
                    g = aff[1]
                    if any(g): add(tuple(Fr(t) for t in g), aff[0] - lo); add(tuple(-Fr(t) for t in g), hi - aff[0])
                if IA: g = mu_aff[1]; add((1 - g[0], -2 - g[1], -g[2]), -mu_aff[0] + e)
                if IB: g = lam_aff[1]; add((1 - g[0], -g[1], -2 - g[2]), -lam_aff[0] + e)
                if ALPHA_CUT and IA: g = mu_aff[1]; add((1 - g[0], 1 - g[1], -g[2]), -mu_aff[0])      # sigma >= mu - alpha
                if ALPHA_CUT and IB: g = lam_aff[1]; add((1 - g[0], -g[1], 1 - g[2]), -lam_aff[0])    # sigma >= lam - beta
                v = qp_min_polytope(Qm, c, c0, A, b)
                if v is None: continue
                if w is None or v[0] < w: w = v[0]
                if v[0] < 0:
                    sg, al, be = (float(t) for t in v[1])
                    lam = float(lam_aff[0]) + sum(lam_aff[1][i]*[sg, al, be][i] for i in range(3))
                    mu = float(mu_aff[0]) + sum(mu_aff[1][i]*[sg, al, be][i] for i in range(3))
                    wit.setdefault(name, []).append((lam, mu, [sg, al, be, IA, IB]))
        return w
    worst['PA'] = piece(1, 0, 'PA'); worst['PB'] = piece(0, 1, 'PB'); worst['PAB'] = piece(1, 1, 'PAB')
    rep.update({k: v for k, v in worst.items()}); rep['P_ok'] = all(v is None or v >= 0 for v in worst.values()); rep['witness'] = wit
    return rep

def lp_loop_b(cell, Fs, Ps, Os, d0, N1, kO, bound, rng, amin, iters=80):
    v = t = None
    for it in range(iters):
        res = PC.solve(cell, Fs, Ps, Os, kO, bound)
        if res.status != 0: return None, None
        v = res.x; t = v[PC.IT]
        if t <= 0: return v, t
        cell.Psmax = max(cell.y(v, cell.lc, mu)[ORDER.index('Ps')] for mu in (cell.m1, cell.m2))
        nadd = 0
        for mu in list(rng.uniform(cell.m1, cell.m2, 6)) + [cell.m1, cell.m2]:
            y = cell.y(v, cell.lc, mu)
            F = np.vstack([four_samples(cell.l2, mu, 6000, rng, cell.rho), pipe2.inner_samples(cell, y, mu, 3000, rng)])
            fv = rows_four17(F) @ y - t/2*PC.fmargin(F)
            if fv.min() < 0: Fs.append((mu, F[np.argsort(fv)[:100] % len(F)])); nadd += 1
        for lam in list(rng.uniform(cell.l1, cell.l2, 4)) + [cell.l1, cell.l2]:
            for mu in list(rng.uniform(cell.m1, cell.m2, 3)) + [cell.m1, cell.m2]:
                y = cell.y(v, lam, mu); la, lb, Sm = mu - 3*d0, lam - 3*d0, cell.l2 + cell.m2 + cell.rho
                P = np.vstack([phys_samples_b(la, lb, Sm, 800, rng, amin, mu, lam), phys_minimisers_b(y, la, lb, Sm, amin, mu, lam)])
                pv = rows_phys17(P) @ y - t/2
                if pv.min() < 0: Ps.append((lam, mu, P[np.argsort(pv)[:60]])); nadd += 1
        for lam in np.linspace(cell.l1, cell.l2, 9):
            for mu in np.linspace(cell.m1, cell.m2, 13):
                if not pipe2.inregion(lam, mu): continue
                y = cell.y(v, lam, mu)
                for d in (cell.da, d0):
                    for N in (N1, 230.0):
                        if obj_row(lam, mu, d, N) @ y > -kO*t/2: Os.append((lam, mu, d, N)); nadd += 1
        if AMGM_C is not None:
            Psmax = max(cell.y(v, cell.lc, mu)[ORDER.index('Ps')] for mu in (cell.m1, cell.m2))
            for mu in (cell.m1, cell.m2):
                y = cell.y(v, cell.lc, mu); g = lambda k: y[ORDER.index(k)]
                k_ = AMGM_K; xz = g('x2z2') + AMGM_C/(4*k_)*g('w')
                M = np.array([[-1.0, g('s2x2')/2, g('s2z2')/2], [g('s2x2')/2, g('x4'), xz/2], [g('s2z2')/2, xz/2, g('z4')]])
                lin = np.array([(1 - k_)*g('Ps'), g('Px'), g('Pz')])
                L2 = cell.l2**2; M2 = mu**2
                A = np.array([[1.0, 0, 0], [0, 1.0, 0], [0, -1.0, 0], [0, 0, 1.0], [0, 0, -1.0], [-6.0, g('s2x2'), g('s2z2')]])
                bb = np.array([0.0, 0.0, L2, 0.0, M2, Psmax + 6*PC.SIG0**2])
                val, arg = qpmin(M, lin, 0.0, A, bb)
                if arg is not None and val < t/2*ETA_H*(abs(arg[0]) + abs(arg[1]) + abs(arg[2])) - 1e-12:
                    lst = AMGM_PTS.setdefault(round(mu, 12), [])
                    S0, X0, Z0 = (max(float(a), 0.0) for a in arg)
                    for dS in (0.0, 0.002):
                        for fz in (1.0, 0.8, 1.25):
                            lst.append((S0 + dS, min(X0, L2), min(Z0*fz, M2)))
                    nadd += 1
        if nadd == 0: return v, t
    return v, t

def run_band(cell_t, R1, R2, kO=10.0, bound=500.0, seed=0, rounds=8, verbose=False, N1=15.75):
    da, d0 = 1.0/R2, 1.0/R1; amin = da
    daF, d0F = Fr(1, R2), Fr(1, R1)
    AMGM_PTS.clear()
    cell = Cell(*cell_t); rng = np.random.default_rng(seed)
    cell.rho = 1 - 3*da; cell.da = da
    mus = list(np.linspace(cell.m1, cell.m2, 5)); lams = list(np.linspace(cell.l1, cell.l2, 4))
    Fs = [(mu, four_samples(cell.l2, mu, 1500, rng, cell.rho)) for mu in mus]
    Ps = [(lam, mu, phys_samples_b(mu - 3*d0, lam - 3*d0, cell.l2 + cell.m2 + cell.rho, 300, rng, amin, mu, lam)) for lam in lams for mu in mus]
    Os = [(lam, mu, d, N) for lam in np.linspace(cell.l1, cell.l2, 5) for mu in np.linspace(cell.m1, cell.m2, 7)
          for d in (da, d0) for N in (N1, 230.0) if pipe2.inregion(lam, mu)]
    hist = []
    for r in range(rounds):
        v, t = lp_loop_b(cell, Fs, Ps, Os, d0, N1, kO, bound, rng, amin)
        if v is None or t is None or t <= 0: return {'cell': cell_t, 'band': (R1, R2), 'ok': False, 'stage': 'lp', 't': t, 'hist': hist}
        if t < BAND_TMIN: return {'cell': cell_t, 'band': (R1, R2), 'ok': False, 'stage': 'lp-small', 't': t, 'hist': hist}
        C = vpc2.Cert(cell_t, v); C.rho = 1 - 3*daF
        F = fastF.check_F_fast(C); P = check_P_b(C, d0F, daF); O = vpc2.check_O(C, d0F, daF)
        ok = bool(F.get('F_ok') and P.get('P_ok') and O.get('O_ok'))
        hist.append({'t': t, 'F_ok': F.get('F_ok'), 'P_ok': P.get('P_ok'), 'O_ok': O.get('O_ok')})
        if verbose: print(f'  round {r}: t={t:.4g} F_ok={F.get("F_ok")} P_ok={P.get("P_ok")} O_ok={O.get("O_ok")}', flush=True)
        if ok: return {'cell': cell_t, 'band': (R1, R2), 'ok': True, 't': t, 'hist': hist, 'cert': C.export()}
        aF, aP, aO = pipe2.witnesses(C, F, P, O)
        Fs += aF; Ps += aP; Os += aO
    return {'cell': cell_t, 'band': (R1, R2), 'ok': False, 'stage': 'verify', 'hist': hist}
