"""Exact multivariate polynomials (dict: exponent tuple -> Fraction) and n-D Bernstein subdivision."""
from fractions import Fraction as Fr
from math import comb
import itertools

def padd(p, q, c=1):
    r = dict(p)
    for k, v in q.items(): r[k] = r.get(k, Fr(0)) + c*v
    return {k: v for k, v in r.items() if v != 0}
def pmul(p, q):
    r = {}
    for a, x in p.items():
        for b, y in q.items():
            k = tuple(i + j for i, j in zip(a, b)); r[k] = r.get(k, Fr(0)) + x*y
    return {k: v for k, v in r.items() if v != 0}
def pconst(c, n): return {(0,)*n: Fr(c)} if c != 0 else {}
def pvar(i, n): return {tuple(1 if j == i else 0 for j in range(n)): Fr(1)}
def ppow(p, k, n):
    r = pconst(1, n)
    for _ in range(k): r = pmul(r, p)
    return r
def pscale(p, c): return {k: c*v for k, v in p.items() if c*v != 0}
def lin(coefs, n, const=0):
    """const + sum coefs[i] * var_i"""
    p = pconst(const, n)
    for i, c in enumerate(coefs):
        if c: p = padd(p, pscale(pvar(i, n), Fr(c)))
    return p
def subst(p, polys, n_new):
    """p(polys[0], ..., polys[k-1])"""
    r = {}; cache = {}
    for e, c in p.items():
        t = pconst(c, n_new)
        for i, k in enumerate(e):
            if k:
                key = (i, k)
                if key not in cache: cache[key] = ppow(polys[i], k, n_new)
                t = pmul(t, cache[key])
        r = padd(r, t)
    return r
def peval(p, pt):
    s = Fr(0)
    for e, c in p.items():
        t = c
        for x, k in zip(pt, e): t *= Fr(x)**k
        s += t
    return s
def degs(p, n): return [max((e[i] for e in p), default=0) for i in range(n)]

def bern1(cs, lo, hi, d):
    """power coefficients cs (len d+1) in t on [lo,hi] -> Bernstein coefficients of degree d"""
    w = hi - lo; cu = [Fr(0)]*(d+1)
    for k, ck in enumerate(cs):
        if ck == 0: continue
        for m in range(k+1): cu[m] += ck*comb(k, m)*lo**(k-m)*w**m
    return [sum(Fr(comb(i, m), comb(d, m))*cu[m] for m in range(i+1)) for i in range(d+1)]

def bernstein(p, box, ds):
    """Bernstein coefficients of p on box (list of (lo,hi)) with degrees ds: dict multiindex -> Fraction"""
    n = len(box)
    arr = {}
    for e, c in p.items(): arr[e] = c
    # transform one variable at a time
    for v in range(n):
        lo, hi = box[v]; d = ds[v]; new = {}
        groups = {}
        for e, c in arr.items():
            key = e[:v] + e[v+1:]; groups.setdefault(key, [Fr(0)]*(d+1))[e[v]] += c
        for key, cs in groups.items():
            bs = bern1(cs, lo, hi, d)
            for i, b in enumerate(bs):
                if b != 0: new[key[:v] + (i,) + key[v:]] = b
        arr = new
    return arr

def certify_box(p, box, strict=True, maxdepth=30, maxboxes=200000, margin=Fr(0), keep=None, pt_ok=None):
    """Subdivide until every box has all Bernstein coefficients > margin (strict) / >= margin.
    Returns (ok, list_of_boxes or failure info)."""
    n = len(box); ds = [max(d, 1) for d in degs(p, n)]
    stack = [(tuple(box), 0)]; done = []
    while stack:
        bx, dep = stack.pop()
        if keep is not None and not keep(bx): continue     # box disjoint from the region of interest
        B = bernstein(p, bx, ds)
        allidx = list(itertools.product(*[range(d+1) for d in ds]))
        vals = [B.get(i, Fr(0)) for i in allidx]
        m = min(vals)
        if m > margin or (not strict and m >= margin):
            done.append(bx); continue
        corner = [B.get(tuple(0 if b == 0 else ds[k] for k, b in enumerate(c)), Fr(0)) for c in itertools.product([0, 1], repeat=n)
                  if pt_ok is None or pt_ok(tuple(bx[k][b] for k, b in enumerate(c)))]
        if corner and (min(corner) < margin or (strict and min(corner) <= margin)):
            return False, ('corner', bx, float(min(corner)))
        if dep >= maxdepth or len(done) > maxboxes: return False, ('depth', bx, float(m))
        # split along the widest (relative) dimension
        k = max(range(n), key=lambda i: (bx[i][1] - bx[i][0])/(box[i][1] - box[i][0] if box[i][1] > box[i][0] else 1))
        lo, hi = bx[k]; mid = (lo + hi)/2
        stack.append((bx[:k] + ((lo, mid),) + bx[k+1:], dep+1)); stack.append((bx[:k] + ((mid, hi),) + bx[k+1:], dep+1))
    return True, done

def qp_min_box_poly(Q, lin_c, const, bounds):
    """exact min of x^T Q x + lin_c.x + const over a box (list of (lo,hi)); Q symmetric (list of lists of Fr).
    Enumerates faces.  Returns (min, argmin)."""
    n = len(bounds); best = None
    for assign in itertools.product([0, 1, 2], repeat=n):   # 0 lo, 1 hi, 2 free
        fixed = {i: bounds[i][a] for i, a in enumerate(assign) if a < 2}
        free = [i for i in range(n) if assign[i] == 2]
        if free:
            # grad_free: 2 Q_ff x_f + 2 Q_fF x_F + c_f = 0
            A = [[2*Q[i][j] for j in free] for i in free]
            b = [-(lin_c[i] + 2*sum(Q[i][j]*fixed[j] for j in fixed)) for i in free]
            sol = solve_lin(A, b)
            if sol is None: continue
            x = dict(fixed); x.update(zip(free, sol))
            if any(not (bounds[i][0] <= x[i] <= bounds[i][1]) for i in free): continue
        else: x = fixed
        xv = [x[i] for i in range(n)]
        val = const + sum(lin_c[i]*xv[i] for i in range(n)) + sum(Q[i][j]*xv[i]*xv[j] for i in range(n) for j in range(n))
        if best is None or val < best[0]: best = (val, xv)
    return best

def solve_lin(A, b):
    n = len(A); M = [list(map(Fr, A[i])) + [Fr(b[i])] for i in range(n)]
    for c in range(n):
        piv = next((r for r in range(c, n) if M[r][c] != 0), None)
        if piv is None: return None
        M[c], M[piv] = M[piv], M[c]
        for r in range(n):
            if r != c and M[r][c] != 0:
                f = M[r][c]/M[c][c]; M[r] = [M[r][k] - f*M[c][k] for k in range(n+1)]
    return [M[i][n]/M[i][i] for i in range(n)]
