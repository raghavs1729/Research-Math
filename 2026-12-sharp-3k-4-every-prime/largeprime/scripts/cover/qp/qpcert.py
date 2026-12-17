import os as _os
ROOT = _os.path.normpath(_os.path.join(_os.path.dirname(_os.path.abspath(__file__)), '../../..'))  # the folder largeprime/
"""Exact degree-2 Positivstellensatz certificates for the QP facts of a cell (for Lean: ring + positivity).
q(v) = sum_{i<=j} lam_ij g_i g_j + sum_i lam_i g_i + lam_0 + sum_k mu_k (u_k . (v,1))^2,  all coefficients >= 0, exact.
g_i(v) = A_i . v + b_i >= 0 are the polytope constraints."""
import sys, itertools, json
import numpy as np
from fractions import Fraction as Fr
from scipy.optimize import linprog
sys.path.insert(0, (ROOT + '/scripts/cover/exact'))
sys.path.insert(0, (ROOT + '/scripts/cover/lp'))
import vpc2
from mpoly import solve_lin

def monos(n):   # quadratic monomial basis of n vars: (), (i,), (i,j) i<=j
    return [()] + [(i,) for i in range(n)] + [(i, j) for i in range(n) for j in range(i, n)]
def quad_coeffs(Q, c, c0, n):
    """dict mono -> coeff of v^T Q v + c.v + c0"""
    d = {(): Fr(c0)}
    for i in range(n): d[(i,)] = Fr(c[i])
    for i in range(n):
        for j in range(i, n): d[(i, j)] = Fr(Q[i][j]) * (1 if i == j else 2)
    return d
def lin_times(a1, b1, a2, b2, n):
    """(a1.v + b1)(a2.v + b2) as mono dict"""
    d = {(): b1*b2}
    for i in range(n): d[(i,)] = a1[i]*b2 + a2[i]*b1
    for i in range(n):
        for j in range(i, n): d[(i, j)] = a1[i]*a2[j] + (a1[j]*a2[i] if i != j else 0)
    return d

def certificate(Q, c, c0, A, b, use_dsos=True, center=None):
    n = len(c); M = monos(n); m = len(A)
    A = [[Fr(x) for x in r] for r in A]; b = [Fr(x) for x in b]
    cols, names = [], []
    for i in range(m):
        for j in range(i, m): cols.append(lin_times(A[i], b[i], A[j], b[j], n)); names.append(('gg', i, j))
    for i in range(m): cols.append(lin_times(A[i], b[i], [Fr(0)]*n, Fr(1), n)); names.append(('g', i))
    cols.append({(): Fr(1)}); names.append(('c',))
    if use_dsos:
        us = []
        for i in range(n + 1):
            e = [Fr(0)]*(n + 1); e[i] = Fr(1); us.append(e)
        for i in range(n + 1):
            for j in range(i + 1, n + 1):
                for sg in (1, -1):
                    e = [Fr(0)]*(n + 1); e[i] = Fr(1); e[j] = Fr(sg); us.append(e)
        for u in us:
            a_ = u[:n]; b_ = u[n]; cols.append(lin_times(a_, b_, a_, b_, n)); names.append(('sq', tuple(u)))
        if center is not None:      # squares centred at the exact minimiser: (u . (v - v*))^2
            vs = [Fr(x) for x in center]
            dirs = []
            for i in range(n):
                e = [Fr(0)]*n; e[i] = Fr(1); dirs.append(e)
            for i in range(n):
                for j in range(i + 1, n):
                    for sg in (1, -1):
                        e = [Fr(0)]*n; e[i] = Fr(1); e[j] = Fr(sg); dirs.append(e)
                        for k2 in (2, Fr(1, 2)):
                            e2 = [Fr(0)]*n; e2[i] = Fr(1); e2[j] = Fr(sg)*k2; dirs.append(e2)
            # rich directions: ratio grid on coordinate pairs + rationalised eigenvectors (full and 2x2 blocks)
            ratios = [Fr(a, b) for a in range(1, 9) for b in range(1, 9)]
            for i in range(n):
                for j in range(i + 1, n):
                    for r in ratios:
                        for sg in (1, -1):
                            e = [Fr(0)]*n; e[i] = Fr(1); e[j] = sg*r; dirs.append(e)
            Qf = np.array([[float(Q[i][j]) for j in range(n)] for i in range(n)])
            blocks = [list(range(n))] + [[i, j] for i in range(n) for j in range(i + 1, n)]
            for blk in blocks:
                sub = Qf[np.ix_(blk, blk)]; w_, V = np.linalg.eigh(sub)
                for k in range(len(blk)):
                    for den in (8, 64, 512, 4096):
                        vec = V[:, k]; jmax = int(np.argmax(np.abs(vec))); vec = vec/vec[jmax]
                        for bump in (0, 1, -1):
                            e = [Fr(0)]*n
                            for t, idx in enumerate(blk):
                                e[idx] = Fr(round(vec[t]*den) + (bump if t != jmax else 0), den)
                            if any(e): dirs.append(e)
            # exact LDL^T rows of every positive-definite principal sub-block of Q (exact rational directions)
            for size in range(1, n + 1):
                for blk in itertools.combinations(range(n), size):
                    sub = [[Fr(Q[i][j]) for j in blk] for i in blk]
                    Lrows = ldl_rows(sub)
                    if Lrows is None: continue
                    for row in Lrows:
                        e = [Fr(0)]*n
                        for t, idx in enumerate(blk): e[idx] = row[t]
                        dirs.append(e)
            seen = set(); dd = []
            for u in dirs:
                key = tuple(u)
                if key not in seen: seen.add(key); dd.append(u)
            for u in dd:
                b_ = -sum(u[i]*vs[i] for i in range(n)); cols.append(lin_times(u, b_, u, b_, n)); names.append(('sqc', tuple(u), b_))
    target = quad_coeffs(Q, c, c0, n)
    Aeq = np.array([[float(col.get(mo, 0)) for col in cols] for mo in M]); beq = np.array([float(target.get(mo, 0)) for mo in M])
    res = linprog(np.zeros(len(cols)) + 1e-6, A_eq=Aeq, b_eq=beq, bounds=[(0, None)]*len(cols), method='highs')
    if res.status != 0: return None
    ab = absorb_certificate(cols, names, target, M, A, b, n, Aeq, beq)
    if ab is not None: return ab
    # exact reconstruction on the support
    supp = [k for k in range(len(cols)) if res.x[k] > 1e-12]
    # least-squares-free: pick a maximal independent subset of support columns, solve exactly
    Msup = [[col.get(mo, Fr(0)) for k in supp for col in [cols[k]]] for mo in M]
    # gaussian elimination to find independent columns
    rows = len(M); sel = []; R = [list(r) for r in Msup]
    # choose columns greedily by rank
    basis = []
    for kk in range(len(supp)):
        cand = basis + [kk]
        sub = [[Msup[r][c_] for c_ in cand] for r in range(rows)]
        if rank(sub) == len(cand): basis = cand
    sub = [[Msup[r][c_] for c_ in basis] for r in range(rows)]
    sol = solve_ls_exact(sub, [target.get(mo, Fr(0)) for mo in M])
    if sol is None: return None
    if any(x < 0 for x in sol): return None
    return [(names[supp[k]], sol[i]) for i, k in enumerate(basis) if sol[i] != 0]

def rank(Mx):
    M = [list(r) for r in Mx]; rk = 0; rows = len(M); cols = len(M[0]) if M else 0
    for c in range(cols):
        piv = next((r for r in range(rk, rows) if M[r][c] != 0), None)
        if piv is None: continue
        M[rk], M[piv] = M[piv], M[rk]
        for r in range(rows):
            if r != rk and M[r][c] != 0:
                f = M[r][c]/M[rk][c]; M[r] = [M[r][k] - f*M[rk][k] for k in range(cols)]
        rk += 1
    return rk
def solve_ls_exact(Mx, y):
    """solve Mx sol = y exactly (consistent overdetermined system with independent columns)"""
    rows = len(Mx); cols = len(Mx[0])
    M = [list(Mx[r]) + [y[r]] for r in range(rows)]; rk = 0; pivc = []
    for c in range(cols):
        piv = next((r for r in range(rk, rows) if M[r][c] != 0), None)
        if piv is None: return None
        M[rk], M[piv] = M[piv], M[rk]
        for r in range(rows):
            if r != rk and M[r][c] != 0:
                f = M[r][c]/M[rk][c]; M[r] = [M[r][k] - f*M[rk][k] for k in range(cols + 1)]
        pivc.append(c); rk += 1
    if any(M[r][cols] != 0 for r in range(rk, rows)): return None   # inconsistent
    return [M[i][cols]/M[i][i] for i in range(cols)]

def ldl_rows(M):
    """exact LDL^T of a symmetric rational matrix; returns the rows of L^T (directions u with M = sum d_k u_k u_k^T)
    if M is positive definite, else None"""
    n = len(M); A = [list(r) for r in M]; rows = []
    for k in range(n):
        if A[k][k] <= 0: return None
        piv = A[k][k]; u = [Fr(0)]*n
        for j in range(k, n): u[j] = A[k][j]/piv
        rows.append(u)
        for i in range(k + 1, n):
            for j in range(k + 1, n):
                A[i][j] -= A[i][k]*A[k][j]/piv
    return rows

def absorb_certificate(cols, names, target, M, A, b, n, Aeq, beq):
    """maximise the constant term, round, absorb the exact residual into box-constraint products (needs a positive constant)."""
    ic = names.index(('c',))
    cobj = np.zeros(len(cols)); cobj[ic] = -1.0
    res = linprog(cobj, A_eq=Aeq, b_eq=beq, bounds=[(0, None)]*len(cols), method='highs')
    if res.status != 0 or res.x[ic] <= 1e-9: return None
    lam0 = res.x[ic]
    x = [Fr(round(max(v, 0.0)*2**44), 2**44) for v in res.x]
    # exact residual r = target - sum x_k col_k (as mono dict)
    r = dict(target)
    for k, col in enumerate(cols):
        if x[k] == 0: continue
        for mo, v in col.items(): r[mo] = r.get(mo, Fr(0)) - x[k]*v
    # box bounds from single-variable constraints
    lo = [None]*n; hi = [None]*n
    for row, bb in zip(A, b):
        nz = [i for i in range(n) if row[i] != 0]
        if len(nz) == 1:
            i = nz[0]; a = row[i]
            if a > 0: v = -bb/a; lo[i] = v if lo[i] is None else max(lo[i], v)
            else: v = -bb/a; hi[i] = v if hi[i] is None else min(hi[i], v)
    if any(v is None for v in lo + hi): return None
    extra = []   # (description, coefficient) of absorbing terms; descriptions: ('bb', i, si, j, sj) products of box constraints
    lin = [r.get((i,), Fr(0)) for i in range(n)]; const = r.get((), Fr(0))
    for i in range(n):
        for j in range(i, n):
            t = r.get((i, j), Fr(0))
            if t == 0: continue
            if i == j:
                if t > 0:   # t v^2 = t (v-lo)^2 + 2 t lo v - t lo^2
                    extra.append((('bb', i, 'lo', i, 'lo'), t)); lin[i] += 2*t*lo[i]; const -= t*lo[i]**2
                else:       # t v^2 = |t| (v-lo)(hi-v) + t (hi+lo) v - t lo hi   [since -v^2 = (v-lo)(hi-v) - (hi+lo) v + lo hi]
                    extra.append((('bb', i, 'lo', i, 'hi'), -t)); lin[i] += t*(hi[i] + lo[i]); const -= t*lo[i]*hi[i]
            else:
                if t > 0:   # t v_i v_j = t (v_i-lo_i)(v_j-lo_j) + t lo_j v_i + t lo_i v_j - t lo_i lo_j
                    extra.append((('bb', i, 'lo', j, 'lo'), t)); lin[i] += t*lo[j]; lin[j] += t*lo[i]; const -= t*lo[i]*lo[j]
                else:       # t v_i v_j = |t| (v_i-lo_i)(hi_j-v_j) + t hi_j v_i + t lo_i v_j - t lo_i hi_j
                    extra.append((('bb', i, 'lo', j, 'hi'), -t)); lin[i] += t*hi[j]; lin[j] += t*lo[i]; const -= t*lo[i]*hi[j]
    for i in range(n):
        a = lin[i]
        if a > 0: extra.append((('b1', i, 'lo'), a)); const += a*lo[i]
        elif a < 0: extra.append((('b1', i, 'hi'), -a)); const -= -a*hi[i]
    # target = sum x_k col_k + sum extra + const: net the leftover constant against the constant column
    x[ic] = x[ic] + const
    if x[ic] < 0: return None
    out = [(names[k], x[k]) for k in range(len(cols)) if x[k] != 0] + [(e, cf) for e, cf in extra]
    return ('absorbed', lo, hi, out)
