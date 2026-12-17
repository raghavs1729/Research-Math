#!/usr/bin/env python3
"""Exact certificate for the quantitative polynomial inequality (Lemma 9 of T63-fourier.md).

Claim:  for 0<=x,z<=1 and 0<=s<=2-x,
   L(s,x,z) := s^4 + 2 s^2 (x^2+z^2) - 6 (x^4+z^4) - 3 (x^2-z^2)^2 + (13/2) s x z
            <=  (9/2 - c0) s^2,          c0 = 1/50.

Steps certified here (all in exact rational arithmetic, fractions.Fraction):
 (i)   P_c(x,z) := 2*((9/2-c0) s^2 - L)|_{s=2-x} is recomputed symbolically (sympy, exact) and
       shown >= 0 on [0,1]^2 by adaptive subdivision: on each box the tensor Bernstein
       coefficients (degree (4,4)) are computed exactly and are all >= 0.
 (ii)  the constants of the case s<=1:  1 + (21/4)^2/12 = 633/192 <= 9/2 - c0.
 (iii) convexity constant: 12 + 2*c0 - 9 > 0.
Prints the number of boxes, the least Bernstein coefficient, and a control: the same procedure
FAILS for c0 = 21/1000 (true minimum of the ratio is about 0.0209).
"""
from fractions import Fraction as F
from math import comb
import sympy as sp
import sys

def build(c0):
    s, x, z = sp.symbols('s x z')
    L = s**4 + 2*s**2*(x**2+z**2) - 6*(x**4+z**4) - 3*(x**2-z**2)**2 + sp.Rational(13,2)*s*x*z
    c0s = sp.Rational(c0.numerator, c0.denominator)
    Pc = sp.expand(2*((sp.Rational(9,2)-c0s)*s**2 - L).subs(s, 2-x))
    poly = sp.Poly(Pc, x, z)
    co = {}
    for (i, j), v in poly.terms():
        co[(i, j)] = F(int(v.p), int(v.q))
    return Pc, co

def bern_1d(coefs, lo, hi):
    """power-basis coefs (list, degree 4) of q(t) on [lo,hi] -> Bernstein coefficients (exact)."""
    n = 4
    # substitute t = lo + (hi-lo) u
    w = hi - lo
    # coefficients in u
    cu = [F(0)]*(n+1)
    for k, ck in enumerate(coefs):
        if ck == 0: continue
        for m in range(k+1):
            cu[m] += ck*comb(k, m)*lo**(k-m)*w**m
    # power -> Bernstein: b_i = sum_{m<=i} C(i,m)/C(n,m) cu[m]
    return [sum(F(comb(i, m), comb(n, m))*cu[m] for m in range(i+1)) for i in range(n+1)]

def bern_2d(co, x0, x1, z0, z1):
    # co: dict (i,j)->coef.  First transform in x for each power j of z.
    rows = []
    for j in range(5):
        rows.append(bern_1d([co.get((i, j), F(0)) for i in range(5)], x0, x1))  # rows[j][i]
    out = []
    for i in range(5):
        out.append(bern_1d([rows[j][i] for j in range(5)], z0, z1))            # out[i][j]
    return out

def certify(co, maxdepth=12):
    boxes = [(F(0), F(1), F(0), F(1), 0)]
    nb = 0; least = None
    while boxes:
        x0, x1, z0, z1, d = boxes.pop()
        B = bern_2d(co, x0, x1, z0, z1)
        m = min(min(r) for r in B)
        if m >= 0:
            nb += 1
            least = m if least is None else min(least, m)
            continue
        # a vertex value is a Bernstein coefficient; if a vertex value is negative the claim is false
        corners = [B[0][0], B[0][4], B[4][0], B[4][4]]
        if min(corners) < 0:
            return False, nb, ('negative value at a corner of', x0, x1, z0, z1)
        if d >= maxdepth:
            return False, nb, ('depth exceeded at', x0, x1, z0, z1)
        xm = (x0+x1)/2; zm = (z0+z1)/2
        for (a, b) in ((x0, xm), (xm, x1)):
            for (c, e) in ((z0, zm), (zm, z1)):
                boxes.append((a, b, c, e, d+1))
    return True, nb, least

def selftest_bernstein(co):
    # the Bernstein form must reproduce the polynomial: check at rational points of a box
    x0, x1, z0, z1 = F(1,3), F(5,7), F(1,5), F(9,10)
    B = bern_2d(co, x0, x1, z0, z1)
    for (u, v) in ((F(0), F(0)), (F(1), F(1)), (F(1,2), F(1,3)), (F(2,7), F(5,6))):
        val = sum(B[i][j]*comb(4, i)*u**i*(1-u)**(4-i)*comb(4, j)*v**j*(1-v)**(4-j)
                  for i in range(5) for j in range(5))
        xx = x0+(x1-x0)*u; zz = z0+(z1-z0)*v
        direct = sum(c*xx**i*zz**j for (i, j), c in co.items())
        assert val == direct, (val, direct)

if __name__ == '__main__':
    c0 = F(1, 50)
    Pc, co = build(c0)
    print('c0 =', c0)
    print('P_c(x,z) = 2*((9/2-c0)(2-x)^2 - L(2-x,x,z)) =', Pc)
    P0, co0 = build(F(0))
    print('P_0(x,z) (for comparison with VARIANCE.md) =', P0)
    selftest_bernstein(co)
    ok, nb, least = certify(co)
    print('certificate for c0 = 1/50:', ok, '; boxes:', nb, '; least Bernstein coefficient:', least,
          '~', float(least) if ok else None)
    assert ok
    # (ii), (iii)
    lhs = 1 + F(21, 4)**2/12
    print('case s<=1: 1+(21/4)^2/12 =', lhs, '<= 9/2 - c0 =', F(9, 2)-c0, ':', lhs <= F(9, 2)-c0,
          '; margin', F(9, 2)-c0-lhs)
    assert lhs <= F(9, 2)-c0
    print('convexity: 12 + 2*c0 - 9 =', 12+2*c0-9, '> 0')
    # control
    Pb, cob = build(F(21, 1000))
    okb, nbb, why = certify(cob)
    print('control c0 = 21/1000:', okb, why)
    assert not okb
    # brute-force exact grid check of the full 3-variable claim (independent of the proof)
    n = 40; worst = None
    for i in range(n+1):
        x = F(i, n)
        for j in range(n+1):
            z = F(j, n)
            for k in range(1, 2*n-i+1):
                s = F(k, n)
                L = s**4+2*s**2*(x**2+z**2)-6*(x**4+z**4)-3*(x**2-z**2)**2+F(13, 2)*s*x*z
                ratio = (L-F(9, 2)*s**2)/s**2
                if worst is None or ratio > worst[0]:
                    worst = (ratio, s, x, z)
    print('grid 1/40: max of (L - 9/2 s^2)/s^2 =', float(worst[0]), 'at (s,x,z) =', worst[1:])
    assert worst[0] <= -c0
    print('ALL CERTIFICATE CHECKS PASSED')
