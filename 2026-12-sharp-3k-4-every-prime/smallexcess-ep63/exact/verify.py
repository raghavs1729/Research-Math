"""Exact rational verification of a fixed-size adaptive certificate (r, a, b, theta).

theta: 17 rationals, UNSCALED (the coefficient vector of Lean's `AdaptiveCert`, field order
ya yb yc z0 zA zB zD Ps Px Pz s4 s2x2 s2z2 x4 z4 x2z2 w).  Checks, all in exact arithmetic:
  (Z) z0, zA, zB, zD >= 0;
  (O) objective(a, b, r, p) < 0 at p = 63R/4 and p = 230R (convex in p since z0 >= 0, so < 0 on
      the whole window);
  (P) hP at every integer point allowed by its hypotheses;
  (F) hF: G(s,x,z) = fourier(s,x,z, -sgn(w) s x z) >= 0 on the domain, via the two charts
      s = u (b + r - x) and s = u (a + r - z), (u, x, z) in [0,1] x [0,a] x [0,b];
      Bernstein subdivision (all coefficients > 0 on a box) plus the origin lemma on the box
      containing (0,0,0).
Origin lemma (box s <= s0, x <= x0, z <= z0; needs s4 = -1, Px, Pz, x4, z4 >= 0):
  with e0 = s0^2 + max(0,-s2x2) x0^2 + max(0,-s2z2) z0^2, m >= 0, m^2 <= x4 z4:
  G >= (Ps - e0) s^2 - |w| s (xz) + (x2z2 + 2m)(xz)^2 >= 0  if Ps > e0 and
  w^2 <= 4 (Ps - e0)(x2z2 + 2m)."""
from fractions import Fraction as Fr
from math import comb, isqrt
import sys, json

YA, YB, YC, Z0, ZA, ZB, ZD, PS, PX, PZ, S4, S2X2, S2Z2, X4, Z4, X2Z2, W = range(17)


def phys(t, sg, al, be):
    return t[S4]*sg*sg + t[S2X2]*sg*al + t[S2Z2]*sg*be + t[X4]*al*al + t[Z4]*be*be + t[X2Z2]*al*be


def physBound(t, sg, al, be, iS, iA, iB):
    return (t[YA]*al + t[YB]*be + t[YC]*sg + t[Z0] + t[ZA]*(iS - 4*iA) + t[ZB]*(iS - 4*iB)
            + t[ZD]*(iS - 4*max(iA, iB)))


def objective(t, a, b, r, p):
    s = a + b + r
    return (t[PS]*(p*s - s**2) + t[PX]*(p*a - a**2) + t[PZ]*(p*b - b**2)
            + p*(phys(t, s, a, b) + t[YA]*(a**2 - a) + t[YB]*(b**2 - b) + t[YC]*(s**2 - s)
                 + t[Z0]*(p - 1) + (t[ZA] + t[ZB] + t[ZD])*(3*(b - a + r) + 3))
            - (t[S4]*s**4 + t[S2X2]*s**2*a**2 + t[S2Z2]*s**2*b**2 + t[X4]*a**4 + t[Z4]*b**4
               + t[X2Z2]*a**2*b**2)
            + t[W]*(p*a*b - a*b*s))


def check_P(t, r, a, b):
    R = r + 3; s = a + b + r; n = 0; worst = None
    for al in range(R + 1):
        for be in range(R + 1):
            for sg in range(s + 1):
                if al > 0 and sg < b - 3 + 2*al: continue
                if be > 0 and sg < a - 3 + 2*be: continue
                if sg == 0 and (al > 0 or be > 0): continue
                v = physBound(t, sg, al, be, int(sg > 0), int(al > 0), int(be > 0)) - phys(t, sg, al, be)
                n += 1
                if worst is None or v < worst: worst = v
    return worst >= 0, n, worst


# ---------- polynomials in (u, x, z): dict {(i,j,k): Fraction} ----------
def pmul(p, q):
    out = {}
    for (i, j, k), c in p.items():
        for (i2, j2, k2), d in q.items():
            key = (i + i2, j + j2, k + k2); out[key] = out.get(key, 0) + c*d
    return {k: v for k, v in out.items() if v != 0}


def padd(*ps):
    out = {}
    for p in ps:
        for k, v in p.items(): out[k] = out.get(k, 0) + v
    return {k: v for k, v in out.items() if v != 0}


def pscale(c, p): return {k: c*v for k, v in p.items()} if c != 0 else {}


def ppow(p, n):
    out = {(0, 0, 0): Fr(1)}
    for _ in range(n): out = pmul(out, p)
    return out


def chart_poly(t, L, which):
    """G(s, x, z) with s = u*(L - x) (which='B') or s = u*(L - z) (which='A')."""
    U = {(1, 0, 0): Fr(1)}; X = {(0, 1, 0): Fr(1)}; Z = {(0, 0, 1): Fr(1)}
    base = padd({(0, 0, 0): Fr(L)}, pscale(-1, X if which == 'B' else Z))
    S = pmul(U, base)
    S2, X2, Z2 = pmul(S, S), pmul(X, X), pmul(Z, Z)
    aw = abs(t[W])
    return padd(pscale(t[PS], S2), pscale(t[PX], X2), pscale(t[PZ], Z2), pscale(t[S4], pmul(S2, S2)),
                pscale(t[S2X2], pmul(S2, X2)), pscale(t[S2Z2], pmul(S2, Z2)), pscale(t[X4], pmul(X2, X2)),
                pscale(t[Z4], pmul(Z2, Z2)), pscale(t[X2Z2], pmul(X2, Z2)),
                pscale(-aw, pmul(pmul(S, X), Z)))


def to_array(p, n=(4, 4, 4)):
    A = [[[Fr(0)]*(n[2] + 1) for _ in range(n[1] + 1)] for _ in range(n[0] + 1)]
    for (i, j, k), c in p.items():
        A[i][j][k] += c
    return A


def bern1(c, lo, h):
    """power coefficients c (degree n) -> Bernstein coefficients on [lo, lo+h]."""
    n = len(c) - 1
    d = [sum(c[k]*comb(k, j)*lo**(k - j) for k in range(j, n + 1))*h**j for j in range(n + 1)]
    return [sum(Fr(comb(i, j), comb(n, j))*d[j] for j in range(i + 1)) for i in range(n + 1)]


def bern3(A, box):
    (u0, hu), (x0, hx), (z0, hz) = box
    n0, n1, n2 = len(A) - 1, len(A[0]) - 1, len(A[0][0]) - 1
    B = [[bern1(A[i][j], z0, hz) for j in range(n1 + 1)] for i in range(n0 + 1)]
    B = [[[v for v in col] for col in zip(*[bern1([B[i][j][k] for j in range(n1 + 1)], x0, hx)
                                             for k in range(n2 + 1)])] for i in range(n0 + 1)]
    out = [[[None]*(n2 + 1) for _ in range(n1 + 1)] for _ in range(n0 + 1)]
    for j in range(n1 + 1):
        for k in range(n2 + 1):
            col = bern1([B[i][j][k] for i in range(n0 + 1)], u0, hu)
            for i in range(n0 + 1): out[i][j][k] = col[i]
    return out


def sqrt_floor_frac(q, k=40):
    """largest m = M/2^k with m^2 <= q (q >= 0)."""
    if q <= 0: return Fr(0)
    M = isqrt(q.numerator * 4**k // q.denominator)
    return Fr(M, 2**k)


def origin_ok(t, s0, x0, z0):
    if t[S4] != -1 or min(t[PX], t[PZ], t[X4], t[Z4]) < 0: return False
    e0 = s0**2 + max(0, -t[S2X2])*x0**2 + max(0, -t[S2Z2])*z0**2
    m = sqrt_floor_frac(t[X4]*t[Z4])
    c1, c2 = t[PS] - e0, t[X2Z2] + 2*m
    return c1 > 0 and c2 >= 0 and t[W]**2 <= 4*c1*c2


def check_F_chart(t, a, b, r, which, maxdepth=40, maxleaves=20000):
    L = (b + r) if which == 'B' else (a + r)
    A = to_array(chart_poly(t, L, which))
    stack = [((Fr(0), Fr(1)), (Fr(0), Fr(a)), (Fr(0), Fr(b)), 0, 0)]
    leaves = nbox = norigin = 0
    while stack:
        bu, bx, bz, ax, depth = stack.pop()
        nbox += 1
        corner = bu[0] == 0 and bx[0] == 0 and bz[0] == 0
        if corner and origin_ok(t, (bu[0] + bu[1])*L, bx[0] + bx[1], bz[0] + bz[1]):
            leaves += 1; norigin += 1; continue
        Bc = bern3(A, (bu, bx, bz))
        mn = min(v for P in Bc for row in P for v in row)
        if mn > 0:
            leaves += 1; continue
        n0, n1, n2 = len(Bc) - 1, len(Bc[0]) - 1, len(Bc[0][0]) - 1
        for i in (0, n0):
            for j in (0, n1):
                for k in (0, n2):
                    if Bc[i][j][k] < 0 or (Bc[i][j][k] == 0 and not (corner and i == 0 and j == 0 and k == 0)):
                        uu = bu[0] + (bu[1] if i else 0); xx = bx[0] + (bx[1] if j else 0)
                        zz = bz[0] + (bz[1] if k else 0)
                        ss = uu*(L - (xx if which == 'B' else zz))
                        return dict(ok=False, why='corner value <= 0', box=str((bu, bx, bz)),
                                    witness=[float(ss), float(xx), float(zz)], value=float(Bc[i][j][k]))
        if depth >= maxdepth or nbox > maxleaves:
            return dict(ok=False, why='depth/leaf cap', box=str((bu, bx, bz)), nbox=nbox)
        for half in (0, 1):
            nb = [bu, bx, bz]
            lo, h = nb[ax]; h2 = h/2
            nb[ax] = (lo + half*h2, h2)
            stack.append((nb[0], nb[1], nb[2], (ax + 1) % 3, depth + 1))
    return dict(ok=True, leaves=leaves, boxes=nbox, origin=norigin)


def verify(r, a, b, t, p1=None, p2=None):
    R = r + 3
    p1 = Fr(63*R, 4) if p1 is None else Fr(p1); p2 = Fr(230*R) if p2 is None else Fr(p2)
    res = {}
    res['Z'] = min(t[Z0], t[ZA], t[ZB], t[ZD]) >= 0
    o1, o2 = objective(t, a, b, r, p1), objective(t, a, b, r, p2)
    res['O'] = o1 < 0 and o2 < 0
    res['O_vals'] = [float(o1/R**4), float(o2/R**4)]
    okP, nP, worstP = check_P(t, r, a, b)
    res['P'] = okP; res['P_points'] = nP; res['P_worst'] = float(worstP/R**2)
    fb = check_F_chart(t, a, b, r, 'B'); fa = check_F_chart(t, a, b, r, 'A')
    res['F'] = fb['ok'] and fa['ok']; res['F_B'] = fb; res['F_A'] = fa
    res['ok'] = res['Z'] and res['O'] and res['P'] and res['F']
    return res
