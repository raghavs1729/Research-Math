"""Integer form of the certificates and an exact simulator of the Lean checks in
LowDensity/EP63/Fixed.lean (`ICert`, `coverC` with `originB`/`originA`, BernZ `checkBox`,
`physOK`, `objOK`, `zOK`).  Used to plan the Lean files (tree sizes, slicing)."""
from fractions import Fraction as Fr
from math import comb, isqrt
import json

NAMES = ['ya', 'yb', 'yc', 'z0', 'zA', 'zB', 'zD', 'Ps', 'Px', 'Pz', 's4', 's2x2', 's2z2', 'x4', 'z4',
         'x2z2', 'w']


def icert(theta_scaled, R):
    """theta' (strings) -> (k list of 17 ints, D) with theta_L = k / D."""
    S = [R, R, R, R*R, R*R, R*R, R*R, R*R, R*R, R*R, 1, 1, 1, 1, 1, 1, R]
    q = [Fr(x)*s for x, s in zip(theta_scaled, S)]
    D = 1
    for v in q:
        D = D*v.denominator//__import__('math').gcd(D, v.denominator)
    k = [int(v*D) for v in q]
    assert all(Fr(kk, D) == v for kk, v in zip(k, q))
    return k, D


def chartB(k, L):
    Ps, Px, Pz, s4, s2x2, s2z2, x4, z4, x2z2, w = [k[i] for i in range(7, 17)]
    W = abs(w)
    return [[[0, 0, Pz, 0, z4], [], [Px, 0, x2z2], [], [x4]],
            [[], [0, -W*L], [0, W]],
            [[Ps*L**2, 0, s2z2*L**2], [-2*Ps*L, 0, -2*s2z2*L], [Ps + s2x2*L**2, 0, s2z2], [-2*s2x2*L], [s2x2]],
            [],
            [[s4*L**4], [-4*s4*L**3], [6*s4*L**2], [-4*s4*L], [s4]]]


def chartA(k, L):
    Ps, Px, Pz, s4, s2x2, s2z2, x4, z4, x2z2, w = [k[i] for i in range(7, 17)]
    W = abs(w)
    return [[[0, 0, Pz, 0, z4], [], [Px, 0, x2z2], [], [x4]],
            [[], [0, -W*L, W]],
            [[Ps*L**2, -2*Ps*L, Ps + s2z2*L**2, -2*s2z2*L, s2z2], [], [s2x2*L**2, -2*s2x2*L, s2x2]],
            [],
            [[s4*L**4, -4*s4*L**3, 6*s4*L**2, -4*s4*L, s4]]]


def rect(p):
    n0 = len(p); n1 = max(len(P) for P in p); n2 = max((len(r) for P in p for r in P), default=0)
    return [[(P[j] if j < len(P) else []) + [0]*(n2 - len(P[j] if j < len(P) else [])) for j in range(n1)] for P in p] + [], (n0 - 1, n1 - 1, n2 - 1)


def bern1(c, lo, h):
    n = len(c) - 1
    d = [sum(c[kk]*comb(kk, j)*lo**(kk - j) for kk in range(j, n + 1))*h**j for j in range(n + 1)]
    return [sum(Fr(comb(i, j), comb(n, j))*d[j] for j in range(i + 1)) for i in range(n + 1)]


def bern3_min(A, box):
    """min Bernstein coefficient of A (rect, dims n) on box = ((u0,hu),(x0,hx),(z0,hz)) (Fractions)."""
    (u0, hu), (x0, hx), (z0, hz) = box
    n0, n1, n2 = len(A) - 1, len(A[0]) - 1, len(A[0][0]) - 1
    B = [[bern1(A[i][j], z0, hz) for j in range(n1 + 1)] for i in range(n0 + 1)]
    B2 = [[[None]*(n2 + 1) for _ in range(n1 + 1)] for _ in range(n0 + 1)]
    for i in range(n0 + 1):
        for kk in range(n2 + 1):
            col = bern1([B[i][j][kk] for j in range(n1 + 1)], x0, hx)
            for j in range(n1 + 1): B2[i][j][kk] = col[j]
    mn = None
    for j in range(n1 + 1):
        for kk in range(n2 + 1):
            col = bern1([B2[i][j][kk] for i in range(n0 + 1)], u0, hu)
            m = min(col); mn = m if mn is None or m < mn else mn
    return mn


def C1(k, L, b):
    a0, h0, a1, h1, a2, h2, D = b
    Ps, s4, s2x2, s2z2 = k[7], k[10], k[11], k[12]
    return Ps*D**2 + min(s4, 0)*(h0*L)**2 + min(s2x2, 0)*h1**2 + min(s2z2, 0)*h2**2


def originCoef(k, M, L, b):
    Px, Pz, x4, z4, x2z2, w = k[8], k[9], k[13], k[14], k[15], k[16]
    c1 = C1(k, L, b); D = b[6]
    return (0 <= Px and 0 <= Pz and 0 <= x4 and 0 <= z4 and 0 <= M and M*M <= x4*z4 and 0 <= c1
            and 0 <= x2z2 + 2*M and abs(w)**2*D**2 <= 4*c1*(x2z2 + 2*M))


def origin(k, M, L, b, which):
    a0, h0, a1, h1, a2, h2, D = b
    lim = h1 if which == 'B' else h2
    return (a0 == 0 and a1 == 0 and a2 == 0 and 0 < D and 0 <= h0 and 0 <= h1 and 0 <= h2 and 0 <= L
            and lim <= L*D and originCoef(k, M, L, b))


def split(b, ax):
    a0, h0, a1, h1, a2, h2, D = b
    m = ax % 3
    if m == 0:
        return ((2*a0, h0, 2*a1, 2*h1, 2*a2, 2*h2, 2*D), (2*a0 + h0, h0, 2*a1, 2*h1, 2*a2, 2*h2, 2*D))
    if m == 1:
        return ((2*a0, 2*h0, 2*a1, h1, 2*a2, 2*h2, 2*D), (2*a0, 2*h0, 2*a1 + h1, h1, 2*a2, 2*h2, 2*D))
    return ((2*a0, 2*h0, 2*a1, 2*h1, 2*a2, h2, 2*D), (2*a0, 2*h0, 2*a1, 2*h1, 2*a2 + h2, h2, 2*D))


def checkBox(A, b):
    a0, h0, a1, h1, a2, h2, D = b
    return bern3_min(A, ((Fr(a0, D), Fr(h0, D)), (Fr(a1, D), Fr(h1, D)), (Fr(a2, D), Fr(h2, D)))) > 0


def coverC(A, okC, n, ax, b, stats):
    """mirror of Lean `coverC`; stats counts okC calls, checkBox calls, leaves."""
    if okC(b):
        stats['ok'] += 1; stats['leaves'] += 1; return True
    stats['cb'] += 1
    if checkBox(A, b):
        stats['leaves'] += 1; return True
    if n == 0: return False
    l, r = split(b, ax)
    return coverC(A, okC, n - 1, ax + 1, l, stats) and coverC(A, okC, n - 1, ax + 1, r, stats)


def tree(A, okC, n, ax, b):
    """the accepted tree as nested tuples, with checkBox counts per subtree (for slicing)."""
    if okC(b): return ('O', 0)
    if checkBox(A, b): return ('C', 1)
    if n == 0: return ('F', 1)
    l, r = split(b, ax)
    tl = tree(A, okC, n - 1, ax + 1, l); tr = tree(A, okC, n - 1, ax + 1, r)
    return (('S', tl, tr), 1 + tl[-1] + tr[-1])


def physZ(k, sg, al, be):
    return k[10]*sg*sg + k[11]*sg*al + k[12]*sg*be + k[13]*al*al + k[14]*be*be + k[15]*al*be


def physOK(k, a, b, r):
    for sg in range(a + b + r + 1):
        for al in range(r + 4):
            for be in range(r + 4):
                prem = (al == 0 or b - 3 + 2*al <= sg) and (be == 0 or a - 3 + 2*be <= sg) and (sg != 0 or (al == 0 and be == 0))
                if not prem: continue
                iS, iA, iB = int(sg > 0), int(al > 0), int(be > 0)
                bd = (k[0]*al + k[1]*be + k[2]*sg + k[3] + k[4]*(iS - 4*iA) + k[5]*(iS - 4*iB)
                      + k[6]*(iS - 4*max(iA, iB)))
                if not physZ(k, sg, al, be) <= bd: return False
    return True


def objZ(k, a, b, r, P):
    s = a + b + r
    return (k[7]*(4*P*s - 16*s**2) + k[8]*(4*P*a - 16*a**2) + k[9]*(4*P*b - 16*b**2)
            + 4*P*(physZ(k, s, a, b) + k[0]*(a**2 - a) + k[1]*(b**2 - b) + k[2]*(s**2 - s)
                   + (k[4] + k[5] + k[6])*(3*(b - a + r) + 3))
            + k[3]*P*(P - 4)
            - 16*(k[10]*s**4 + k[11]*s**2*a**2 + k[12]*s**2*b**2 + k[13]*a**4 + k[14]*b**4
                  + k[15]*a**2*b**2)
            + k[16]*(4*P*a*b - 16*a*b*s))


def objOK(k, a, b, r):
    return objZ(k, a, b, r, 63*(r + 3)) < 0 and objZ(k, a, b, r, 920*(r + 3)) < 0 and k[3] >= 0


def zOK(k, D):
    return D > 0 and all(k[i] >= 0 for i in (3, 4, 5, 6))
