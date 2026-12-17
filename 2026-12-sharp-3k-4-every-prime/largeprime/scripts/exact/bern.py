"""Exact 2D Bernstein machinery over Fractions.  A polynomial is a dict {(i, j): Fraction} in (x, z)."""
from fractions import Fraction as Fr
from math import comb

def padd(p, q, c=1):
    r = dict(p)
    for k, v in q.items(): r[k] = r.get(k, Fr(0)) + c*v
    return {k: v for k, v in r.items() if v != 0}
def pmul(p, q):
    r = {}
    for (i, j), a in p.items():
        for (k, l), b in q.items():
            r[(i+k, j+l)] = r.get((i+k, j+l), Fr(0)) + a*b
    return {k: v for k, v in r.items() if v != 0}
def pconst(c): return {(0, 0): Fr(c)} if c != 0 else {}
X = {(1, 0): Fr(1)}; Z = {(0, 1): Fr(1)}
def ppow(p, n):
    r = pconst(1)
    for _ in range(n): r = pmul(r, p)
    return r
def degs(p):
    return (max((i for i, j in p), default=0), max((j for i, j in p), default=0))

def bern1d(coefs, lo, hi, n):
    """power coefficients c_k (k <= n) of q(t), t in [lo, hi] -> Bernstein coefficients of degree n."""
    w = hi - lo; cu = [Fr(0)]*(n+1)
    for k, ck in enumerate(coefs):
        if ck == 0: continue
        for m in range(k+1):
            cu[m] += ck*comb(k, m)*lo**(k-m)*w**m
    return [sum(Fr(comb(i, m), comb(n, m))*cu[m] for m in range(i+1)) for i in range(n+1)]

def bern2d(p, x0, x1, z0, z1, nx, nz):
    # rows: for each z-power j, polynomial in x
    rows = []
    for j in range(nz+1):
        rows.append(bern1d([p.get((i, j), Fr(0)) for i in range(nx+1)], x0, x1, nx))
    return [bern1d([rows[j][i] for j in range(nz+1)], z0, z1, nz) for i in range(nx+1)]

def certify_nonneg(p, x0, x1, z0, z1, maxdepth=22, strict=False, stats=None):
    """True iff all Bernstein coefficients >= 0 (or > 0 if strict) after adaptive subdivision."""
    nx, nz = degs(p); nx = max(nx, 1); nz = max(nz, 1)
    stack = [(x0, x1, z0, z1, 0)]; nb = 0
    while stack:
        a, b, c, d, dep = stack.pop()
        B = bern2d(p, a, b, c, d, nx, nz)
        m = min(min(r) for r in B)
        if (m > 0) or (m >= 0 and not strict):
            nb += 1; continue
        corners = [B[0][0], B[0][nz], B[nx][0], B[nx][nz]]
        if min(corners) < 0 or (strict and min(corners) <= 0):
            if stats is not None: stats['fail'] = ('corner', a, b, c, d, float(min(corners)))
            return False
        if dep >= maxdepth:
            if stats is not None: stats['fail'] = ('depth', a, b, c, d, float(m))
            return False
        xm = (a+b)/2; zm = (c+d)/2
        stack += [(a, xm, c, zm, dep+1), (xm, b, c, zm, dep+1), (a, xm, zm, d, dep+1), (xm, b, zm, d, dep+1)]
    if stats is not None: stats['boxes'] = stats.get('boxes', 0) + nb
    return True
