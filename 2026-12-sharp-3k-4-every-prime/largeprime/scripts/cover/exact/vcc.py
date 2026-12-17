"""Exact verification of a constant-coefficient cell certificate (see lp/cc.py for the conditions)."""
from fractions import Fraction as Fr
import math, json, sys
from mpoly import *
from polyqp import qp_min_polytope
NAMES = 'ya yb yc z0 zA zB Ps Px Pz s4 s2x2 s2z2 x4 z4 x2z2 w zD'.split()

def rationalize(y, D=10000):
    q = {k: Fr(round(v*D), D) for k, v in zip(NAMES, y)}
    q['s4'] = Fr(-1)
    for k in ('z0', 'zA', 'zB', 'zD', 'Ps', 'Px', 'Pz'): q[k] = max(q[k], Fr(0))
    return q

def objective_poly(q, N):
    n = 3; l, m, d = pvar(0, n), pvar(1, n), pvar(2, n); N = Fr(N)
    C = lambda c: pconst(c, n)
    rho = padd(C(1), pscale(d, Fr(-3))); S = padd(padd(l, m), rho)
    sq = lambda p: pmul(p, p)
    terms = [
        ('ya', pscale(padd(sq(l), pmul(d, l), -1), N)), ('yb', pscale(padd(sq(m), pmul(d, m), -1), N)),
        ('yc', pscale(padd(sq(S), pmul(d, S), -1), N)), ('z0', pscale(padd(C(N), d, -1), N)),
        ('Ps', padd(pscale(S, N), sq(S), -1)), ('Px', padd(pscale(l, N), sq(l), -1)), ('Pz', padd(pscale(m, N), sq(m), -1)),
        ('s4', padd(pscale(pmul(d, sq(S)), N), sq(sq(S)), -1)), ('s2x2', padd(pscale(pmul(d, pmul(S, l)), N), pmul(sq(S), sq(l)), -1)),
        ('s2z2', padd(pscale(pmul(d, pmul(S, m)), N), pmul(sq(S), sq(m)), -1)), ('x4', padd(pscale(pmul(d, sq(l)), N), sq(sq(l)), -1)),
        ('z4', padd(pscale(pmul(d, sq(m)), N), sq(sq(m)), -1)), ('x2z2', padd(pscale(pmul(d, pmul(l, m)), N), pmul(sq(l), sq(m)), -1)),
        ('w', padd(pscale(pmul(l, m), N), pmul(pmul(l, m), S), -1))]
    Zt = pscale(padd(pscale(padd(padd(m, l, -1), rho), Fr(3)), pscale(d, Fr(3))), N)
    terms += [('zA', Zt), ('zB', Zt), ('zD', Zt)]
    p = {}
    for k, t in terms: p = padd(p, pscale(t, q[k]))
    return p

def G_poly(q):
    n = 3; s, x, z = pvar(0, n), pvar(1, n), pvar(2, n); sq = lambda p: pmul(p, p)
    p = {}
    for k, t in [('Ps', sq(s)), ('Px', sq(x)), ('Pz', sq(z)), ('s4', sq(sq(s))), ('s2x2', pmul(sq(s), sq(x))),
                 ('s2z2', pmul(sq(s), sq(z))), ('x4', sq(sq(x))), ('z4', sq(sq(z))), ('x2z2', pmul(sq(x), sq(z)))]:
        p = padd(p, pscale(t, q[k]))
    return padd(p, pscale(pmul(s, pmul(x, z)), -abs(q['w'])))

def check_F(q, L, M, verbose=False):
    rep = {}
    Bmax = q['Ps'] + max(q['s2x2'], 0)*L*L + max(q['s2z2'], 0)*M*M
    s1 = Fr(math.ceil(math.sqrt(float(Bmax)/6)*64 + 1), 64)
    while s1*s1*6 < Bmax: s1 += Fr(1, 64)
    rep['s1'] = s1; rep['s1_ok'] = s1 <= M + 1 - L
    # (F-in): H(S,X,Z) = (Ps-Ps')S + Px X + Pz Z - S^2 + s2x2 SX + s2z2 SZ + x4 X^2 + z4 Z^2 + (x2z2 - w^2/(4Ps')) XZ >= 0
    best = None
    for frac in [Fr(k, 20) for k in range(1, 20)]:
        Pp = q['Ps']*frac
        if Pp <= 0: continue
        xz = q['x2z2'] - q['w']**2/(4*Pp)
        Q = [[Fr(-1), q['s2x2']/2, q['s2z2']/2], [q['s2x2']/2, q['x4'], xz/2], [q['s2z2']/2, xz/2, q['z4']]]
        cc = [q['Ps'] - Pp, q['Px'], q['Pz']]
        val, arg = qp_min_polytope(Q, cc, Fr(0), [[Fr(1),0,0],[Fr(-1),0,0],[0,Fr(1),0],[0,Fr(-1),0],[0,0,Fr(1)],[0,0,Fr(-1)]],
                                   [Fr(0), s1*s1, Fr(0), L*L, Fr(0), M*M])
        # H(0)=0 at the origin; require min >= 0
        if best is None or val > best[0]: best = (val, frac, arg)
    rep['Fin_min'] = best[0]; rep['Fin_frac'] = best[1]; rep['Fin_ok'] = best[0] >= 0
    # (F-out): P_B(x,z) = G(M+1-x, x, z), P_A(x,z) = G(L+1-z, x, z) on [0,L]x[0,M]
    G = G_poly(q); n2 = 2
    xv, zv = pvar(0, n2), pvar(1, n2)
    PB = subst(G, [padd(pconst(M + 1, n2), xv, -1), xv, zv], n2)
    PA = subst(G, [padd(pconst(L + 1, n2), zv, -1), xv, zv], n2)
    for name, P in (('B', PB), ('A', PA)):
        ok, info = certify_box(P, [(Fr(0), L), (Fr(0), M)])
        rep['Fout' + name] = (ok, len(info) if ok else info)
    rep['F_ok'] = rep['s1_ok'] and rep['Fin_ok'] and rep['FoutB'][0] and rep['FoutA'][0]
    return rep

def check_P(q, la, lb, Smax):
    rep = {}
    ya, yb, yc, z0, zA, zB, zD = (q[k] for k in ('ya', 'yb', 'yc', 'z0', 'zA', 'zB', 'zD'))
    s4, s2x2, s2z2, x4, z4, x2z2 = (q[k] for k in ('s4', 's2x2', 's2z2', 'x4', 'z4', 'x2z2'))
    rep['P0'] = z0 >= 0
    # piece S: f(sig) = -s4 sig^2 + yc sig + z0+zA+zB+zD >= 0 on [0, Smax]
    v = qp_min_polytope([[-s4]], [yc], z0 + zA + zB + zD, [[Fr(1)], [Fr(-1)]], [Fr(0), Smax])
    rep['PS'] = v[0]
    # piece A: vars (sig, al): bound - Phi = ya al + yc sig + z0 - 3zA + zB - 3zD - (s4 sig^2 + s2x2 sig al + x4 al^2)
    v = qp_min_polytope([[-s4, -s2x2/2], [-s2x2/2, -x4]], [yc, ya], z0 - 3*zA + zB - 3*zD,
                        [[Fr(0), Fr(1)], [Fr(0), Fr(-1)], [Fr(-1), Fr(0)], [Fr(1), Fr(-2)]], [Fr(0), Fr(1), Smax, -la])
    rep['PA'] = v[0]
    v = qp_min_polytope([[-s4, -s2z2/2], [-s2z2/2, -z4]], [yc, yb], z0 + zA - 3*zB - 3*zD,
                        [[Fr(0), Fr(1)], [Fr(0), Fr(-1)], [Fr(-1), Fr(0)], [Fr(1), Fr(-2)]], [Fr(0), Fr(1), Smax, -lb])
    rep['PB'] = v[0]
    # piece AB: vars (sig, al, be)
    Q = [[-s4, -s2x2/2, -s2z2/2], [-s2x2/2, -x4, -x2z2/2], [-s2z2/2, -x2z2/2, -z4]]
    A = [[0, 1, 0], [0, -1, 0], [0, 0, 1], [0, 0, -1], [-1, 0, 0], [1, -2, 0], [1, 0, -2]]
    A = [[Fr(a) for a in r] for r in A]
    v = qp_min_polytope(Q, [yc, ya, yb], z0 - 3*zA - 3*zB - 3*zD, A, [Fr(0), Fr(1), Fr(0), Fr(1), Smax, -la, -lb])
    rep['PAB'] = v[0]
    rep['P_ok'] = rep['P0'] and all(rep[k] >= 0 for k in ('PS', 'PA', 'PB', 'PAB'))
    return rep

def check_O(q, cell, d0, Ns=(Fr(63, 4), Fr(230))):
    l1, l2, m1, m2 = cell; rep = {}
    for N in Ns:
        p = pscale(objective_poly(q, N), Fr(-1))
        ok, info = certify_box(p, [(l1, l2), (m1, m2), (Fr(0), d0)])
        rep[f'O{float(N)}'] = (ok, len(info) if ok else info)
    rep['O_ok'] = all(v[0] for v in rep.values())
    return rep

def verify(cell_f, y, d0, D=10000):
    cell = [Fr(c).limit_denominator(10**6) for c in cell_f]; d0 = Fr(d0).limit_denominator(10**6)
    q = rationalize(y, D); l1, l2, m1, m2 = cell
    F = check_F(q, l2, m2); P = check_P(q, m1 - 3*d0, l1 - 3*d0, l2 + m2 + 1); O = check_O(q, cell, d0)
    return q, F, P, O

if __name__ == '__main__':
    import numpy as np
    sys.path.insert(0, '../lp'); from cc import certify_cell
    cell = tuple(map(float, sys.argv[1:5]))
    ok, y, m = certify_cell(cell)
    print('LP', ok, m)
    q, F, P, O = verify(cell, y, 1/3000)
    fl = lambda d: {k: (float(v) if isinstance(v, Fr) else v) for k, v in d.items()}
    print('F', fl(F)); print('P', fl(P)); print('O', fl(O))
