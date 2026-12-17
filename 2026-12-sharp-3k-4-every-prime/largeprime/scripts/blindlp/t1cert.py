"""Theorem-1 argument rewritten as a dual certificate of MY LP (leading order), for 1<=lam<=mu.
Fourier pointwise: gF = P + 13/2 mu sxz - (9/2-c0) mu^2 s^2 <= 0 on K  (Lemma 10 at scale M=mu)
Physical pointwise: gP = Phi - 10lam/3 (al+be) - (2lam/3) sig + (lam^2/9)(fS-4fA) >= 0 (Lemma 4)
=> N <= NT1 = [P(sbar,lam,mu) + 13/2 lam mu^2 sbar - (9/2-c0) mu^2 sbar^2] / [Lbar + 13/2 lam mu^2 - (9/2-c0) mu^2 sbar]
"""
import numpy as np, sys
from fractions import Fraction as Fr
import lp2
def NT1(lam, mu, c0=Fr(1,50)):
    sb = lam+mu+1
    Pb = sb**4 + 2*sb**2*(lam**2+mu**2) - 6*(lam**4+mu**4) - 3*(lam**2-mu**2)**2
    Lb = Fr(2,3)*lam*sb**2 + Fr(10,3)*lam*(lam**2+mu**2) - lam**2*(mu-lam+1)/3
    k = Lb + Fr(13,2)*lam*mu**2 - (Fr(9,2)-c0)*mu**2*sb
    q = Pb + Fr(13,2)*lam*mu**2*sb - (Fr(9,2)-c0)*mu**2*sb**2
    return q/k, k, q
for (l, m) in [(1,1),(1,Fr(105,100)),(1,Fr(12,10)),(Fr(5,4),Fr(5,4)),(1,2),(1,Fr(101,100)),(Fr(12,10),Fr(12,10))]:
    v, k, q = NT1(Fr(l), Fr(m))
    print(f"lam={float(l):.3f} mu={float(m):.3f}: K-limit={float(k):.5f}  NT1 = {float(v):.6f}" + ("  (exact %s)" % v if (l,m)==(1,1) else ""))
# check the pointwise inequalities on the LP columns (grid 1/40) for each pair
c0 = 1/50
for (lam, mu) in [(1,1),(1,1.05),(1,1.2),(1.25,1.25),(1,2)]:
    h = 1/40
    P = lp2.build_phys(lam, mu, h); F = lp2.build_four(lam, mu, h)
    s,x,z = F.T
    PP = s**4 + 2*s*s*(x*x+z*z) - 6*(x**4+z**4) - 3*(x*x-z*z)**2
    gF = PP + 6.5*mu*s*x*z - (4.5-c0)*mu**2*s*s
    sg, al, be, fS, fA, fB = P.T
    Phi = sg**2 + 2*sg*(al+be) - 6*(al**2+be**2) - 3*(al-be)**2
    gP = Phi - (10*lam/3)*(al+be) - (2*lam/3)*sg + (lam**2/9)*(fS-4*fA)
    print(f"({lam},{mu}): max gF on Fourier columns = {gF.max():.3e} (must be <=0); min gP on phys columns = {gP.min():.3e} (must be >=0)")
