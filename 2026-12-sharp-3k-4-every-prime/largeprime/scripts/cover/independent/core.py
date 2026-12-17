# Independent exact-arithmetic tools (referee).  All numbers are gmpy2.mpq (exact rationals).
import json, itertools
from math import comb
import numpy as np
import sympy as sp
from gmpy2 import mpq

import os
CELLS = os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', '..', '..', 'cover', 'cells.json')
HALF = mpq(1, 2)
ZERO = mpq(0)


def q(sv):
    """Parse a rational given as a string 'a/b' (or int) exactly."""
    return mpq(str(sv))


def load_cells(path=CELLS):
    d = json.load(open(path))
    out = []
    for i, c in enumerate(d['cells']):
        ct = c['cert']
        cell = dict(idx=i,
                    grid=tuple(q(v) for v in c['grid_cell']),
                    box=tuple(q(v) for v in ct['cell']),
                    Q={k: q(v) for k, v in ct['Q'].items()},
                    F={k: (q(v[0]), q(v[1])) for k, v in ct['F'].items()},
                    P={k: (q(v[0]), q(v[1]), q(v[2])) for k, v in ct['P'].items()},
                    sig0=q(ct['sig0']),
                    lp_t=c.get('lp_margin_t'))
        out.append(cell)
    return d, out


def sprat(v):
    v = mpq(v)
    return sp.Rational(int(v.numerator), int(v.denominator))


def poly_terms(expr, gens):
    """sympy expression -> list of (exponent tuple, mpq) ; exact."""
    P = sp.Poly(sp.expand(expr), *gens)
    out = []
    for exps, c in P.terms():
        c = sp.Rational(c)
        out.append((tuple(int(e) for e in exps), mpq(int(c.p), int(c.q))))
    return out


def degrees(terms, n):
    return [max([e[i] for e, _ in terms] + [0]) for i in range(n)]


def to_bernstein(terms, box, degs):
    """Bernstein coefficients (tensor, degrees degs) of the polynomial on the box (exact)."""
    n = len(box)
    shape = tuple(d + 1 for d in degs)
    C = np.empty(shape, dtype=object)
    for idx in np.ndindex(shape):
        C[idx] = ZERO
    expand_cache = {}
    for exps, coef in terms:
        lists = []
        for i, e in enumerate(exps):
            key = (i, e)
            if key not in expand_cache:
                a, b = box[i]
                h = b - a
                expand_cache[key] = [(k, comb(e, k) * (a ** (e - k)) * (h ** k)) for k in range(e + 1)]
            lists.append(expand_cache[key])
        for combo in itertools.product(*lists):
            idx = tuple(k for k, _ in combo)
            val = coef
            for _, v in combo:
                val = val * v
            C[idx] = C[idx] + val
    for ax in range(n):
        d = degs[ax]
        Cm = np.moveaxis(C, ax, 0)
        newC = np.empty_like(Cm)
        for j in range(d + 1):
            acc = Cm[0] * mpq(1)
            for k in range(1, j + 1):
                acc = acc + Cm[k] * mpq(comb(j, k), comb(d, k))
            newC[j] = acc
        C = np.moveaxis(newC, 0, ax)
    return np.ascontiguousarray(C)


def split(C, ax):
    """de Casteljau midpoint subdivision along axis ax (exact)."""
    Cm = np.moveaxis(C, ax, 0)
    d = Cm.shape[0] - 1
    b = [Cm[i] for i in range(d + 1)]
    left = [b[0]]
    right = [b[d]]
    for r in range(1, d + 1):
        b = [(b[k] + b[k + 1]) * HALF for k in range(d + 1 - r)]
        left.append(b[0])
        right.append(b[-1])
    right = right[::-1]
    if Cm.ndim == 1:
        L = np.empty(d + 1, dtype=object); Rr = np.empty(d + 1, dtype=object)
        for i in range(d + 1):
            L[i] = left[i]; Rr[i] = right[i]
    else:
        L = np.stack(left, axis=0)
        Rr = np.stack(right, axis=0)
    return np.ascontiguousarray(np.moveaxis(L, 0, ax)), np.ascontiguousarray(np.moveaxis(Rr, 0, ax))


def eval_terms(terms, pt):
    tot = ZERO
    for exps, c in terms:
        v = c
        for xi, e in zip(pt, exps):
            if e:
                v = v * xi ** e
        tot = tot + v
    return tot


def all_ge0(C):
    for v in C.flat:
        if v < 0:
            return False
    return True


def all_lt0(C):
    for v in C.flat:
        if v >= 0:
            return False
    return True


def cmin(C):
    m = None
    for v in C.flat:
        if m is None or v < m:
            m = v
    return m


def cmax(C):
    m = None
    for v in C.flat:
        if m is None or v > m:
            m = v
    return m


def corners(C, box):
    """Yield (vertex point, exact value) -- Bernstein corner coefficients equal the vertex values."""
    n = C.ndim
    for sel in itertools.product((0, 1), repeat=n):
        idx = tuple(0 if s == 0 else C.shape[i] - 1 for i, s in enumerate(sel))
        pt = tuple(box[i][s] for i, s in enumerate(sel))
        yield pt, C[idx]


def choose_axis(C, box, widths0):
    """Split the axis with the largest coefficient variation (ties: widest relative width)."""
    best, bax = None, 0
    for ax in range(C.ndim):
        if C.shape[ax] == 1:
            continue
        Dd = np.diff(C, axis=ax)
        m = ZERO
        for v in Dd.flat:
            if v < 0:
                v = -v
            if v > m:
                m = v
        rel = (box[ax][1] - box[ax][0]) / widths0[ax]
        key = (m, rel)
        if best is None or key > best:
            best, bax = key, ax
    return bax


def bnb(terms, box0, mode, skip=None, in_domain=None, max_boxes=2_000_000, degs=None, log=None):
    """Branch and bound with Bernstein bounds.
    mode 'ge0': prove poly >= 0 on box0 (minus skipped boxes);  mode 'lt0': prove poly < 0.
    skip(box)->True if the box needs no check; in_domain(pt)->True if the vertex is a genuine point
    (a violating genuine vertex is a counterexample).  Returns dict."""
    n = len(box0)
    if degs is None:
        degs = degrees(terms, n)
    C0 = to_bernstein(terms, box0, degs)
    widths0 = [b - a for a, b in box0]
    stack = [(tuple(box0), C0, 0)]
    nboxes = 0
    maxdepth = 0
    worst = None
    accept = all_ge0 if mode == 'ge0' else all_lt0
    while stack:
        box, C, depth = stack.pop()
        if skip is not None and skip(box):
            continue
        nboxes += 1
        maxdepth = max(maxdepth, depth)
        if nboxes > max_boxes:
            return dict(ok=False, reason='max_boxes', boxes=nboxes, depth=maxdepth)
        if accept(C):
            continue
        for pt, val in corners(C, box):
            bad = (val < 0) if mode == 'ge0' else (val >= 0)
            if bad and (in_domain is None or in_domain(pt)):
                return dict(ok=False, reason='counterexample', point=pt, value=val, boxes=nboxes)
        ax = choose_axis(C, box, widths0)
        L, Rr = split(C, ax)
        mid = (box[ax][0] + box[ax][1]) * HALF
        bl = list(box); bl[ax] = (box[ax][0], mid)
        br = list(box); br[ax] = (mid, box[ax][1])
        stack.append((tuple(br), Rr, depth + 1))
        stack.append((tuple(bl), L, depth + 1))
    return dict(ok=True, boxes=nboxes, depth=maxdepth)


# ---------- exact linear algebra ----------
def solve_exact(M, rhs):
    """Solve M v = rhs exactly (square). Return list or None if singular."""
    n = len(M)
    A = [list(M[i]) + [rhs[i]] for i in range(n)]
    for col in range(n):
        piv = None
        for r in range(col, n):
            if A[r][col] != 0:
                piv = r
                break
        if piv is None:
            return None
        A[col], A[piv] = A[piv], A[col]
        pv = A[col][col]
        for r in range(n):
            if r != col and A[r][col] != 0:
                f = A[r][col] / pv
                Ar, Ac = A[r], A[col]
                for k in range(col, n + 1):
                    Ar[k] = Ar[k] - f * Ac[k]
    return [A[i][n] / A[i][i] for i in range(n)]


def rank_exact(rows):
    A = [list(r) for r in rows]
    if not A:
        return 0
    m, n = len(A), len(A[0])
    rk = 0
    for col in range(n):
        piv = None
        for r in range(rk, m):
            if A[r][col] != 0:
                piv = r
                break
        if piv is None:
            continue
        A[rk], A[piv] = A[piv], A[rk]
        for r in range(m):
            if r != rk and A[r][col] != 0:
                f = A[r][col] / A[rk][col]
                for k in range(col, n):
                    A[r][k] = A[r][k] - f * A[rk][k]
        rk += 1
        if rk == m:
            break
    return rk
