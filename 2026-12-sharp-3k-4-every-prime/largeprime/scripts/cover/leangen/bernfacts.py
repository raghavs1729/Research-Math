import os as _os
ROOT = _os.path.normpath(_os.path.join(_os.path.dirname(_os.path.abspath(__file__)), '../../..'))  # the folder largeprime/
"""The Bernstein facts of a cell as exact polynomials + boxes (BernZ variable order and conventions)."""
import sys, json
from fractions import Fraction as Fr
sys.path.insert(0, (ROOT + '/scripts/cover/exact'))
from mpoly import *
import vpc2
from gen_inner import exactC, SIG0
from gen_misc import sqrt_up

def bern_facts(cert, d0=Fr(1, 3000)):
    C = exactC(cert); l1, l2, m1, m2 = C.cell; L = l2; Q = C.Q
    Psmax = max(C.f('Ps', m1), C.f('Ps', m2))
    top = max(Psmax + Q['s2x2']*X + Q['s2z2']*Z for X in (0, L*L) for Z in (m1*m1, m2*m2))/6 + SIG0**2
    s1z = sqrt_up(max(top, Fr(0)))
    n = 3; v0, v1, v2 = pvar(0, n), pvar(1, n), pvar(2, n); one = pconst(1, n)
    F = {}
    # Fz: G_z(s, x, z) on [0,s1z] x [0,L] x [m1,m2]   (vars s, x, z)
    F['Fz'] = (vpc2.Gpoly_mu(C, n, v0, v1, v2, v2, -1), [(Fr(0), s1z), (Fr(0), L), (m1, m2)])
    # FB: G_m(m+1-x, x, m*zh) on [0,L] x [0,1] x [m1,m2]   (vars x, zh, m)
    F['FB'] = (vpc2.Gpoly_mu(C, n, padd(padd(v2, one), v0, -1), v0, pmul(v2, v1), v2, -1), [(Fr(0), L), (Fr(0), Fr(1)), (m1, m2)])
    # FA (2D, vars x, z): G_mu(L+1-z, x, z)
    n2 = 2; x2, z2 = pvar(0, n2), pvar(1, n2); sA = padd(pconst(L + 1, n2), z2, -1)
    F['FA1'] = (vpc2.Gpoly_mu(C, n2, sA, x2, z2, pconst(m1, n2), -1), [(Fr(0), L), (Fr(0), m1)])
    F['FA2'] = (vpc2.Gpoly_mu(C, n2, sA, x2, z2, pconst(m2, n2), -1), [(Fr(0), L), (Fr(0), m2)])
    F['FA3'] = (vpc2.Gpoly_mu(C, n2, sA, x2, z2, z2, -1), [(Fr(0), L), (m1, m2)])
    # objective: -obj(l, m, delta, N) on [l1,l2] x [m1,m2] x [0,d0]
    for N, nm in ((Fr(63, 4), 'O1'), (Fr(230), 'O2')):
        F[nm] = (pscale(vpc2.objective_poly_param(C, N), Fr(-1)), [(l1, l2), (m1, m2), (Fr(0), d0)])
    return F, s1z
