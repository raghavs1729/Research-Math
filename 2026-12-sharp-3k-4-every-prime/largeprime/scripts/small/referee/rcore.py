"""Referee core: exact rational tools written from scratch (gmpy2.mpq only).

Contents
  * Q(v)                    exact parse of 'n/d' strings / ints
  * class Poly              sparse multivariate polynomials over Q with operator overloading
  * lean_* functions        literal transcriptions of the Lean definitions in
                            lean/LowDensity/LargePrime/Adaptive.lean (fourier, phys, physBound, objective);
                            they work on ints, mpq and Poly alike
  * bern / split / prove    Bernstein coefficients on boxes, de Casteljau bisection, branch and bound
  * qp_min                  exact global minimum of a quadratic over a bounded polytope (face enumeration)
Nothing here imports the authors' modules (ptcert, band, vpc2, mpoly, polyqp, pcell2, cc)."""
import itertools
from math import comb
import numpy as np
from gmpy2 import mpq

ZERO = mpq(0)
ONE = mpq(1)
HALF = mpq(1, 2)


def Q(v):
    return mpq(str(v))


# ------------------------------------------------------------------ polynomials
class Poly:
    __slots__ = ('n', 't')

    def __init__(self, n, t=None):
        self.n = n
        self.t = t if t is not None else {}

    @staticmethod
    def const(c, n):
        c = mpq(c)
        return Poly(n, {(0,) * n: c} if c != 0 else {})

    @staticmethod
    def var(i, n):
        return Poly(n, {tuple(1 if j == i else 0 for j in range(n)): ONE})

    def _co(self, o):
        return o if isinstance(o, Poly) else Poly.const(o, self.n)

    def __add__(self, o):
        o = self._co(o)
        t = dict(self.t)
        for k, v in o.t.items():
            nv = t.get(k, ZERO) + v
            if nv == 0:
                t.pop(k, None)
            else:
                t[k] = nv
        return Poly(self.n, t)

    __radd__ = __add__

    def __neg__(self):
        return Poly(self.n, {k: -v for k, v in self.t.items()})

    def __sub__(self, o):
        return self + (-self._co(o))

    def __rsub__(self, o):
        return self._co(o) - self

    def __mul__(self, o):
        if not isinstance(o, Poly):
            c = mpq(o)
            if c == 0:
                return Poly(self.n, {})
            return Poly(self.n, {k: v * c for k, v in self.t.items()})
        t = {}
        for k1, v1 in self.t.items():
            for k2, v2 in o.t.items():
                k = tuple(a + b for a, b in zip(k1, k2))
                t[k] = t.get(k, ZERO) + v1 * v2
        return Poly(self.n, {k: v for k, v in t.items() if v != 0})

    __rmul__ = __mul__

    def __pow__(self, e):
        r = Poly.const(1, self.n)
        for _ in range(e):
            r = r * self
        return r

    def __truediv__(self, c):
        return self * (ONE / mpq(c))

    def is_zero(self):
        return not self.t

    def ev(self, pt):
        s = ZERO
        for e, c in self.t.items():
            v = c
            for x, k in zip(pt, e):
                if k:
                    v = v * mpq(x) ** k
            s += v
        return s

    def subst(self, polys):
        """self(polys[0], ..., polys[n-1]); polys are Poly in a common new ring (or numbers)."""
        m = next(p.n for p in polys if isinstance(p, Poly))
        polys = [p if isinstance(p, Poly) else Poly.const(p, m) for p in polys]
        cache = {}
        r = Poly(m, {})
        for e, c in self.t.items():
            term = Poly.const(c, m)
            for i, k in enumerate(e):
                if k:
                    if (i, k) not in cache:
                        cache[(i, k)] = polys[i] ** k
                    term = term * cache[(i, k)]
            r = r + term
        return r

    def degs(self):
        return [max([e[i] for e in self.t] + [0]) for i in range(self.n)]

    def total_degree(self):
        return max([sum(e) for e in self.t] + [0])

    def __repr__(self):
        return 'Poly(%d, %d terms)' % (self.n, len(self.t))


# ------------------------------------------------------------------ Lean definitions (literal)
KEYS = ['ya', 'yb', 'yc', 'z0', 'zA', 'zB', 'zD', 'Ps', 'Px', 'Pz', 's4', 's2x2', 's2z2', 'x4', 'z4', 'x2z2', 'w']


def lean_fourier(T, s, x, z, w):
    return (T['Ps'] * s ** 2 + T['Px'] * x ** 2 + T['Pz'] * z ** 2 + T['s4'] * s ** 4 + T['s2x2'] * s ** 2 * x ** 2
            + T['s2z2'] * s ** 2 * z ** 2 + T['x4'] * x ** 4 + T['z4'] * z ** 4 + T['x2z2'] * x ** 2 * z ** 2 + T['w'] * w)


def lean_phys(T, sg, al, be):
    return (T['s4'] * sg ** 2 + T['s2x2'] * sg * al + T['s2z2'] * sg * be + T['x4'] * al ** 2 + T['z4'] * be ** 2
            + T['x2z2'] * al * be)


def lean_physBound(T, sg, al, be, iS, iA, iB):
    return (T['ya'] * al + T['yb'] * be + T['yc'] * sg + T['z0'] + T['zA'] * (iS - 4 * iA) + T['zB'] * (iS - 4 * iB)
            + T['zD'] * (iS - 4 * max(iA, iB)))


def lean_objective(T, a, b, r, p):
    s = a + b + r
    return (T['Ps'] * (p * s - s ** 2) + T['Px'] * (p * a - a ** 2) + T['Pz'] * (p * b - b ** 2)
            + p * (lean_phys(T, s, a, b) + T['ya'] * (a ** 2 - a) + T['yb'] * (b ** 2 - b)
                   + T['yc'] * (s ** 2 - s) + T['z0'] * (p - 1)
                   + (T['zA'] + T['zB'] + T['zD']) * (3 * (b - a + r) + 3))
            - (T['s4'] * s ** 4 + T['s2x2'] * s ** 2 * a ** 2 + T['s2z2'] * s ** 2 * b ** 2
               + T['x4'] * a ** 4 + T['z4'] * b ** 4 + T['x2z2'] * a ** 2 * b ** 2)
            + T['w'] * (p * a * b - a * b * s))


def lcm_den(vals):
    from math import lcm
    d = 1
    for v in vals:
        d = lcm(d, int(mpq(v).denominator))
    return d


def integerise(T):
    """(D, Ti) with D > 0 and Ti = D*T integral (all Lean expressions above are linear in T)."""
    D = lcm_den(T.values())
    Ti = {k: int(mpq(v) * D) for k, v in T.items()}
    assert all(mpq(Ti[k], D) == T[k] for k in T)
    return D, Ti


# ------------------------------------------------------------------ Bernstein
def _zeros(shape):
    A = np.empty(shape, dtype=object)
    for idx in np.ndindex(shape):
        A[idx] = ZERO
    return A


def bern(poly, box, degs=None):
    """Bernstein coefficient tensor of poly on box (list of (lo, hi)), degrees degs (default: poly degrees)."""
    n = poly.n
    if degs is None:
        degs = poly.degs()
    shape = tuple(d + 1 for d in degs)
    A = _zeros(shape)
    cache = {}
    for e, c in poly.t.items():
        lists = []
        for i, ei in enumerate(e):
            if (i, ei) not in cache:
                lo, hi = box[i]
                w = hi - lo
                cache[(i, ei)] = [(k, comb(ei, k) * lo ** (ei - k) * w ** k) for k in range(ei + 1)]
            lists.append(cache[(i, ei)])
        for combo in itertools.product(*lists):
            idx = tuple(k for k, _ in combo)
            v = c
            for _, f in combo:
                v = v * f
            A[idx] = A[idx] + v
    for ax in range(n):
        d = degs[ax]
        Am = np.moveaxis(A, ax, 0)
        B = np.empty_like(Am)
        for j in range(d + 1):
            acc = Am[0] * ONE
            for k in range(1, j + 1):
                acc = acc + Am[k] * mpq(comb(j, k), comb(d, k))
            B[j] = acc
        A = np.ascontiguousarray(np.moveaxis(B, 0, ax))
    return A


def split(C, ax):
    """de Casteljau bisection of the coefficient tensor along axis ax."""
    Cm = np.moveaxis(C, ax, 0)
    d = Cm.shape[0] - 1
    b = [Cm[i] for i in range(d + 1)]
    L, R = [b[0]], [b[d]]
    for r in range(1, d + 1):
        b = [(b[k] + b[k + 1]) * HALF for k in range(d + 1 - r)]
        L.append(b[0])
        R.append(b[-1])
    R = R[::-1]
    if Cm.ndim == 1:
        Ln = np.empty(d + 1, dtype=object)
        Rn = np.empty(d + 1, dtype=object)
        for i in range(d + 1):
            Ln[i] = L[i]
            Rn[i] = R[i]
    else:
        Ln = np.stack(L, axis=0)
        Rn = np.stack(R, axis=0)
    return np.ascontiguousarray(np.moveaxis(Ln, 0, ax)), np.ascontiguousarray(np.moveaxis(Rn, 0, ax))


def _corners(C, box):
    n = C.ndim
    for sel in itertools.product((0, 1), repeat=n):
        idx = tuple(0 if s == 0 else C.shape[i] - 1 for i, s in enumerate(sel))
        yield tuple(box[i][s] for i, s in enumerate(sel)), C[idx]


def _axis(C, box, w0):
    best, bax = None, None
    for ax in range(C.ndim):
        if C.shape[ax] == 1 or box[ax][1] == box[ax][0]:
            continue
        D = np.diff(C, axis=ax)
        m = ZERO
        for v in D.flat:
            if abs(v) > m:
                m = abs(v)
        rel = (box[ax][1] - box[ax][0]) / w0[ax]
        key = m * rel
        if best is None or key > best or (key == best and rel > brel):
            best, bax, brel = key, ax, rel
    if bax is None:   # all coefficient differences vanish along nonsplittable axes: split widest
        bax = max(range(C.ndim), key=lambda i: (box[i][1] - box[i][0]) / w0[i] if w0[i] else -1)
    return bax


def prove(poly, box0, mode, skip=None, genuine=None, max_boxes=400000, degs=None):
    """Branch and bound.  mode 'ge0' (poly >= 0), 'gt0' (> 0) or 'lt0' (< 0) on box0, except on boxes with
    skip(box) True (handled elsewhere).  genuine(pt) says whether a box vertex is a real point of the domain;
    a violating genuine vertex is an exact counterexample.  Returns dict(ok, boxes, depth, minc, reason, point)."""
    if degs is None:
        degs = poly.degs()
    w0 = [(b - a) if b != a else ONE for a, b in box0]
    if mode == 'ge0':
        acc = lambda v: v >= 0
    elif mode == 'gt0':
        acc = lambda v: v > 0
    else:
        acc = lambda v: v < 0
    stack = [(tuple(box0), bern(poly, box0, degs), 0)]
    nb = 0
    dmax = 0
    while stack:
        box, C, dep = stack.pop()
        if skip is not None and skip(box):
            continue
        nb += 1
        dmax = max(dmax, dep)
        if nb > max_boxes:
            return dict(ok=False, reason='max_boxes', boxes=nb, depth=dmax, box=box)
        if all(acc(v) for v in C.flat):
            continue
        for pt, v in _corners(C, box):
            if not acc(v) and (genuine is None or genuine(pt)):
                return dict(ok=False, reason='counterexample', point=pt, value=v, boxes=nb, depth=dmax)
        ax = _axis(C, box, w0)
        L, Rr = split(C, ax)
        mid = (box[ax][0] + box[ax][1]) * HALF
        bl = list(box); bl[ax] = (box[ax][0], mid)
        br = list(box); br[ax] = (mid, box[ax][1])
        stack.append((tuple(br), Rr, dep + 1))
        stack.append((tuple(bl), L, dep + 1))
    return dict(ok=True, boxes=nb, depth=dmax)


# ------------------------------------------------------------------ exact linear algebra and QP
def solve(M, rhs):
    n = len(M)
    A = [list(M[i]) + [rhs[i]] for i in range(n)]
    for c in range(n):
        piv = next((r for r in range(c, n) if A[r][c] != 0), None)
        if piv is None:
            return None
        A[c], A[piv] = A[piv], A[c]
        pv = A[c][c]
        for r in range(n):
            if r != c and A[r][c] != 0:
                f = A[r][c] / pv
                Ar, Ac = A[r], A[c]
                for k in range(c, n + 1):
                    Ar[k] = Ar[k] - f * Ac[k]
    return [A[i][n] / A[i][i] for i in range(n)]


def quad_parts(p):
    """Poly of total degree <= 2 -> (H, g, c) with p(v) = 1/2 v'Hv + g'v + c."""
    assert p.total_degree() <= 2
    n = p.n
    H = [[ZERO] * n for _ in range(n)]
    g = [ZERO] * n
    c = ZERO
    for e, v in p.t.items():
        if sum(e) == 0:
            c += v
        elif sum(e) == 1:
            g[e.index(1)] += v
        else:
            idx = [i for i in range(n) for _ in range(e[i])]
            i, j = idx
            if i == j:
                H[i][i] += 2 * v
            else:
                H[i][j] += v
                H[j][i] += v
    return H, g, c


def qp_min(p, A, b):
    """Exact global minimum of the quadratic Poly p over the BOUNDED polytope {v : A v <= b}.
    Every active set I with |I| <= n is tried: the KKT system  H v + A_I' nu = -g,  A_I v = b_I  is solved
    exactly; feasible solutions are evaluated.  (A minimiser lies in the relative interior of a face on which it
    is the unique stationary point of the restricted quadratic, or on a smaller face -- see REPORT.md.)
    Returns (value, argmin) or (None, None) if the polytope is empty."""
    H, g, c = quad_parts(p)
    n = p.n
    m = len(A)
    best = (None, None)
    for k in range(0, n + 1):
        for I in itertools.combinations(range(m), k):
            M = [[H[i][j] for j in range(n)] + [A[r][i] for r in I] for i in range(n)]
            M += [[A[r][j] for j in range(n)] + [ZERO] * k for r in I]
            rhs = [-g[i] for i in range(n)] + [b[r] for r in I]
            sol = solve(M, rhs)
            if sol is None:
                continue
            v = sol[:n]
            if any(sum(A[r][j] * v[j] for j in range(n)) > b[r] for r in range(m)):
                continue
            val = p.ev(v)
            if best[0] is None or val < best[0]:
                best = (val, v)
    return best
