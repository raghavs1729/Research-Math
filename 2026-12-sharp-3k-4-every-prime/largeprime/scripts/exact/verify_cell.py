"""Exact (rational) verification of a leading-order affine certificate on a cell (lam in [l1,l2],
v = mu - lam in [v1,v2]).  Checks (F) Fourier, (P) physical, (O) objective as described in ADAPTIVE.md."""
import json, sys
from fractions import Fraction as Fr
from bern import *

IDX = dict(ya=0, yb=1, yc=2, z0=3, zA=4, zB=5, Ps=6, Px=7, Pz=8, s4=9, s2x2=10, s2z2=11, x4=12, z4=13, x2z2=14, w=15, zD=16)
def rat(v, den=10**9): return Fr(round(v*den), den)

class Cert:
    def __init__(self, C, CELL):
        self.C = [[rat(c) for c in row] for row in C]          # 17 x 3, basis [1, vn, un]
        self.CELL = [Fr(c).limit_denominator(10**12) for c in CELL]
    def y(self, lam, mu, slack):
        lc, hl, mc, hm = self.CELL
        un = (lam - lc)/hl; vn = (mu - mc)/hm
        y = [row[0] + row[1]*vn + row[2]*un for row in self.C]
        y[IDX['s4']] = Fr(-1)
        for k, e in slack.items(): y[IDX[k]] += e
        return y

def fourier_checks(y, lmax, mmax, st):
    g = lambda k: y[IDX[k]]
    if g('s4') != -1: return False, 's4'
    B = padd(padd(pconst(g('Ps')), pmul(pconst(g('s2x2')), pmul(X, X))), pmul(pconst(g('s2z2')), pmul(Z, Z)))
    Cc = pmul(pconst(abs(g('w'))), pmul(X, Z))
    E = {}
    for coef, mono in [(g('Px'), pmul(X, X)), (g('Pz'), pmul(Z, Z)), (g('x4'), ppow(X, 4)), (g('z4'), ppow(Z, 4)),
                       (g('x2z2'), pmul(pmul(X, X), pmul(Z, Z)))]:
        E = padd(E, pmul(pconst(coef), mono))
    def F_at(sp):   # F(s) = -s^4 + B s^2 - Cc s + E with s = sp(x,z)
        return padd(padd(padd(pmul(pconst(-1), ppow(sp, 4)), pmul(B, ppow(sp, 2))), pmul(Cc, sp), -1), E)
    sB = padd(pconst(mmax + 1), X, -1); sA = padd(pconst(lmax + 1), Z, -1)
    if not certify_nonneg(E, Fr(0), lmax, Fr(0), mmax, stats=st): return False, 'F1 E>=0'
    if not certify_nonneg(F_at(sB), Fr(0), lmax, Fr(0), mmax, stats=st): return False, 'F2 at s=mu+1-x'
    if not certify_nonneg(F_at(sA), Fr(0), lmax, Fr(0), mmax, stats=st): return False, 'F2 at s=lam+1-z'
    Q = padd(pmul(pconst(10), pmul(B, E)), pmul(pconst(3), pmul(Cc, Cc)), -1)
    # (F3): on every box either B <= 0 or Q >= 0
    stack = [(Fr(0), lmax, Fr(0), mmax, 0)]
    nb, nq = degs(B), degs(Q)
    while stack:
        a, b, c, d, dep = stack.pop()
        BB = bern2d(B, a, b, c, d, max(nb[0], 1), max(nb[1], 1))
        if max(max(r) for r in BB) <= 0: continue
        QB = bern2d(Q, a, b, c, d, max(nq[0], 1), max(nq[1], 1))
        if min(min(r) for r in QB) >= 0: continue
        if dep > 20: return False, ('F3', float(a), float(b), float(c), float(d))
        xm, zm = (a+b)/2, (c+d)/2
        stack += [(a, xm, c, zm, dep+1), (xm, b, c, zm, dep+1), (a, xm, zm, d, dep+1), (xm, b, zm, d, dep+1)]
    return True, 'ok'

def cvxq_nonneg_1d(bpoly, cpoly, lopoly, hi, t0, t1, depth=0):
    """G(sig) = sig^2 + b(t) sig + c(t) >= 0 for sig in [lo(t), hi], t in [t0,t1]; b, c, lo polynomials in t
    (dicts over (i,0)).  Exact sufficient check with subdivision."""
    def nonneg(p):  # p(t) >= 0 on [t0,t1]
        n = max(degs(p)[0], 1)
        return min(bern1d([p.get((i, 0), Fr(0)) for i in range(n+1)], t0, t1, n)) >= 0
    T = X
    disc = padd(pmul(pconst(4), cpoly), pmul(bpoly, bpoly), -1)          # 4c - b^2 >= 0  => G >= 0 everywhere
    if nonneg(disc): return True
    G_lo = padd(padd(pmul(lopoly, lopoly), pmul(bpoly, lopoly)), cpoly)
    G_hi = padd(padd(pconst(hi*hi), pmul(bpoly, pconst(hi))), cpoly)
    vtx_le_lo = padd(pmul(pconst(2), lopoly), bpoly)                      # 2 lo + b >= 0  <=> vertex -b/2 <= lo
    vtx_ge_hi = padd(pmul(pconst(-2), pconst(hi)), pmul(pconst(-1), bpoly))  # -b - 2 hi >= 0 <=> vertex >= hi
    if nonneg(G_lo) and nonneg(G_hi) and (nonneg(vtx_le_lo) or nonneg(vtx_ge_hi)): return True
    if depth > 18: return False
    tm = (t0 + t1)/2
    return cvxq_nonneg_1d(bpoly, cpoly, lopoly, hi, t0, tm, depth+1) and cvxq_nonneg_1d(bpoly, cpoly, lopoly, hi, tm, t1, depth+1)

def physical_checks(y, lmin, mmin, Smax):
    g = lambda k: y[IDX[k]]
    if g('s4') != -1: return False, 's4'
    zs = g('z0'); zA, zB, zD = g('zA'), g('zB'), g('zD')
    if min(zs, zA, zB, zD) < 0: return False, 'z<0'
    # piece S: G = sig^2 + yc sig + (z0 + zA + zB + zD), sig in [0, Smax]
    if not cvxq_nonneg_1d(pconst(g('yc')), pconst(zs + zA + zB + zD), pconst(0), Smax, Fr(0), Fr(1)): return False, 'P piece S'
    # piece A: beta = 0, t = alpha in [0,1]: G = sig^2 + (yc - s2x2 a) sig + (-x4 a^2 + ya a + z0 - 3zA + zB - 3zD), sig >= mmin + 2a
    bA = padd(pconst(g('yc')), pmul(pconst(-g('s2x2')), X)); cA = padd(padd(pmul(pconst(-g('x4')), pmul(X, X)), pmul(pconst(g('ya')), X)), pconst(zs - 3*zA + zB - 3*zD))
    if not cvxq_nonneg_1d(bA, cA, padd(pconst(mmin), pmul(pconst(2), X)), Smax, Fr(0), Fr(1)): return False, 'P piece A'
    # piece B: alpha = 0, t = beta: G = sig^2 + (yc - s2z2 b) sig + (-z4 b^2 + yb b + z0 + zA - 3zB - 3zD), sig >= lmin + 2b
    bB = padd(pconst(g('yc')), pmul(pconst(-g('s2z2')), X)); cB = padd(padd(pmul(pconst(-g('z4')), pmul(X, X)), pmul(pconst(g('yb')), X)), pconst(zs + zA - 3*zB - 3*zD))
    if not cvxq_nonneg_1d(bB, cB, padd(pconst(lmin), pmul(pconst(2), X)), Smax, Fr(0), Fr(1)): return False, 'P piece B'
    # piece AB: 2D in (alpha, beta): handled by gridding alpha into intervals and treating beta as the 1D variable
    #   G = sig^2 + (yc - s2x2 a - s2z2 b) sig + (-x4 a^2 - z4 b^2 - x2z2 a b + ya a + yb b + z0 - 3zA - 3zB - 3zD)
    #   sig >= max(mmin + 2a, lmin + 2b).  For a in [a0,a1] use the conservative lower bound
    #   lo(b) = min over a of max(...) >= max(mmin + 2a0, lmin + 2b), and bound a-dependence by checking both ends
    #   (G is affine in each of the a-terms' coefficients only through polynomial terms; we subdivide a finely).
    K = zs - 3*zA - 3*zB - 3*zD
    def ok_a_interval(a0, a1, dep=0):
        # for a in [a0,a1], b in [0,1]: require G(sig; a, b) >= 0 for sig in [max(mmin+2a, lmin+2b), Smax].
        # Since G is convex in sig and polynomial in a, check at a = a0 and a = a1 with lower bound using a0 (domain union)
        # and control the a-variation by subdivision: here we use the exact 2D Bernstein on (a, b) of three
        # sufficient conditions per box (disc>=0, or endpoint conditions), see cvx2d below.
        return cvx2d(a0, a1, Fr(0), Fr(1), dep)
    def poly_ab(coef_a2, coef_b2, coef_ab, coef_a, coef_b, const):
        p = {}
        for c, m in [(coef_a2, (2, 0)), (coef_b2, (0, 2)), (coef_ab, (1, 1)), (coef_a, (1, 0)), (coef_b, (0, 1)), (const, (0, 0))]:
            if c != 0: p[m] = p.get(m, Fr(0)) + c
        return p
    b2 = poly_ab(0, 0, 0, -g('s2x2'), -g('s2z2'), g('yc'))
    c2 = poly_ab(-g('x4'), -g('z4'), -g('x2z2'), g('ya'), g('yb'), K)
    disc2 = padd(pmul(pconst(4), c2), pmul(b2, b2), -1)
    def nn2(p, a0, a1, b0, b1):
        n = degs(p); return min(min(r) for r in bern2d(p, a0, a1, b0, b1, max(n[0], 1), max(n[1], 1))) >= 0
    def cvx2d(a0, a1, b0, b1, dep):
        if nn2(disc2, a0, a1, b0, b1): return True
        # lower bound for sig on this box: lo = max(mmin + 2 a, lmin + 2 b) >= L := max(mmin + 2 a0, lmin + 2 b0) (constant)
        L = max(mmin + 2*a0, lmin + 2*b0)
        if L > Smax: return True                      # empty
        G_L = padd(padd(pconst(L*L), pmul(b2, pconst(L))), c2)
        G_H = padd(padd(pconst(Smax*Smax), pmul(b2, pconst(Smax))), c2)
        v_le = padd(pconst(2*L), b2)                  # vertex <= L
        v_ge = padd(pconst(-2*Smax), pmul(pconst(-1), b2))
        if nn2(G_L, a0, a1, b0, b1) and nn2(G_H, a0, a1, b0, b1) and (nn2(v_le, a0, a1, b0, b1) or nn2(v_ge, a0, a1, b0, b1)):
            return True
        if dep > 14: return False
        am, bm = (a0 + a1)/2, (b0 + b1)/2
        return all(cvx2d(*bx, dep+1) for bx in [(a0, am, b0, bm), (am, a1, b0, bm), (a0, am, bm, b1), (am, a1, bm, b1)])
    if not cvx2d(Fr(0), Fr(1), Fr(0), Fr(1), 0): return False, 'P piece AB'
    return True, 'ok'

def objective_poly(cert, slack, N, l1, l2, v1, v2):
    """obj(lam, v) as an exact polynomial in (lam, v) [dict over (i,j) with X=lam, Z=v], leading order."""
    lc, hl, mc, hm = cert.CELL
    lam = X; mu = padd(X, Z)
    un = pmul(padd(lam, pconst(lc), -1), pconst(1/hl)); vn = pmul(padd(mu, pconst(mc), -1), pconst(1/hm))
    y = []
    for k in range(17):
        row = cert.C[k]
        p = padd(padd(pconst(row[0]), pmul(pconst(row[1]), vn)), pmul(pconst(row[2]), un))
        y.append(p)
    y[IDX['s4']] = pconst(-1)
    for k, e in slack.items(): y[IDX[k]] = padd(y[IDX[k]], pconst(e))
    S = padd(padd(lam, mu), pconst(1)); W = pmul(pconst(3), padd(padd(mu, lam, -1), pconst(1)))
    Nn = pconst(N)
    row = [pmul(Nn, pmul(lam, lam)), pmul(Nn, pmul(mu, mu)), pmul(Nn, pmul(S, S)), pconst(N*N), pmul(Nn, W), pmul(Nn, W),
           padd(pmul(Nn, S), pmul(S, S), -1), padd(pmul(Nn, lam), pmul(lam, lam), -1), padd(pmul(Nn, mu), pmul(mu, mu), -1),
           pmul(pconst(-1), ppow(S, 4)), pmul(pconst(-1), pmul(pmul(S, S), pmul(lam, lam))), pmul(pconst(-1), pmul(pmul(S, S), pmul(mu, mu))),
           pmul(pconst(-1), ppow(lam, 4)), pmul(pconst(-1), ppow(mu, 4)), pmul(pconst(-1), pmul(pmul(lam, lam), pmul(mu, mu))),
           padd(pmul(Nn, pmul(lam, mu)), pmul(pmul(lam, mu), S), -1), pmul(Nn, W)]
    obj = {}
    for k in range(17): obj = padd(obj, pmul(row[k], y[k]))
    return obj

def verify(cellfile, sub=4, eps=Fr(1, 10**4)):
    D = json.load(open(cellfile)); l1, l2, v1, v2 = [Fr(c).limit_denominator(10**9) for c in D['cell']]
    cert = Cert(D['C'], D['CELL']); slack = dict(Px=eps, Pz=eps, z0=eps)
    st = {}
    # (O) objective < 0 on the cell for N = 15.75, 230 ; and sign conditions at parallelogram vertices
    for N in (Fr(63, 4), Fr(230)):
        obj = objective_poly(cert, slack, N, l1, l2, v1, v2)
        neg = {k: -v for k, v in obj.items()}
        ok = certify_nonneg(neg, l1, l2, v1, v2, strict=True)
        print('  (O) N =', N, 'objective < 0 on cell:', ok, flush=True)
        if not ok: return False
    # (F), (P) on sub-boxes
    for i in range(sub):
        for j in range(sub):
            la, lb = l1 + (l2 - l1)*i/sub, l1 + (l2 - l1)*(i+1)/sub
            va, vb = v1 + (v2 - v1)*j/sub, v1 + (v2 - v1)*(j+1)/sub
            ma, mb = la + va, min(lb + vb, 2*lb, Fr(3))
            if ma > mb: continue
            for lam in (la, lb):
                for mu in (ma, mb):
                    y = cert.y(lam, mu, slack)
                    okF, why = fourier_checks(y, lb, mb, st)
                    okP, whyP = physical_checks(y, la, ma, lb + mb + 1)
                    if not (okF and okP):
                        print('  FAIL sub-box', (float(la), float(lb), float(va), float(vb)), 'corner', (float(lam), float(mu)), why, whyP, flush=True)
                        return False
            print('  sub-box', (i, j), 'ok', flush=True)
    print('CELL VERIFIED (leading order)', flush=True)
    return True

if __name__ == '__main__':
    verify(sys.argv[1], sub=int(sys.argv[2]) if len(sys.argv) > 2 else 4)
