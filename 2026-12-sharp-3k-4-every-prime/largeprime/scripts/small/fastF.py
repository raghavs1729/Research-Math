import os as _os
ROOT = _os.path.normpath(_os.path.join(_os.path.dirname(_os.path.abspath(__file__)), '../..'))  # the folder largeprime/
"""check_F_fast: vpc2.check_F with one change -- in the inner region the AM-GM parameter kappa of each piece is
chosen by a floating-point golden-section search, and the piece is then certified by a single EXACT QP at that kappa
(vpc2 runs the golden-section search itself in exact arithmetic).  What is certified is identical: H_kappa >= 0 on
each piece, exactly.  All other checks are vpc2's, verbatim."""
import sys
sys.path.insert(0, (ROOT + '/scripts/cover/exact'))
sys.path.insert(0, (ROOT + '/scripts/cover/lp'))
import os
_cwd = os.getcwd(); os.chdir((ROOT + '/scripts/cover/lp'))
import numpy as np
from fractions import Fraction as Fr
import vpc2
from vpc2 import *
from physqp import qpmin as _qpmin_f
os.chdir(_cwd)

def qp_min_polytope(*a):          # resolved at call time, so the memoised wrapper installed on vpc2 is used
    return vpc2.qp_min_polytope(*a)
def certify_box(*a, **k):
    return vpc2.certify_box(*a, **k)

def check_F_fast(C):
    l1, l2, m1, m2 = C.cell; L = l2; Q = C.Q; rep = {}
    assert Q['s4'] == -1, 'the reduction (AM-GM form H, concavity) assumes s4 = -1'
    w1, w2 = C.f('w', m1), C.f('w', m2)
    if w1*w2 < 0: rep['F_ok'] = False; rep['wsign'] = (False,); return rep
    wsign = 1 if (w1 + w2) > 0 else -1
    Psmax = max(C.f('Ps', m1), C.f('Ps', m2)); sg2 = C.sig0**2
    # inner at mu in {m1, m2}: AM-GM -> H(S,X,Z) >= 0 on {S>=0, X in [0,L^2], Z in [0,mu^2], 6S - s2x2 X - s2z2 Z <= Psmax + 6 sg2}
    def inner_qp(mu, maxpieces=64):
        """AM-GM with a piecewise choice of kappa: the polytope {S>=0, X<=L^2, Z<=mu^2, 6S <= Bhat + 6 sg2} is cut
        into boxes in (S,X,Z) (bisection); on each piece some kappa in (0,1) must give H_kappa >= 0."""
        Ps, Px, Pz, w = (C.f(k, mu) for k in ('Ps', 'Px', 'Pz', 'w'))
        if Ps <= 0: return (False, None, None, None, 0)
        top = max(Psmax + Q['s2x2']*X + Q['s2z2']*Z for X in (0, L*L) for Z in (0, mu*mu))/6 + sg2
        Stop = max(top, Fr(0))
        def H(fr, box):
            (S0, S1), (X0, X1), (Z0, Z1) = box
            A = [[Fr(1),0,0],[Fr(-1),0,0],[0,Fr(1),0],[0,Fr(-1),0],[0,0,Fr(1)],[0,0,Fr(-1)],[Fr(-6), Q['s2x2'], Q['s2z2']]]
            b = [-S0, S1, -X0, X1, -Z0, Z1, Psmax + 6*sg2]
            Pp = Ps*fr; xz = Q['x2z2'] - w*w/(4*Pp)
            M = [[Fr(-1), Q['s2x2']/2, Q['s2z2']/2], [Q['s2x2']/2, Q['x4'], xz/2], [Q['s2z2']/2, xz/2, Q['z4']]]
            r = qp_min_polytope(M, [Ps - Pp, Px, Pz], Fr(0), A, b)
            return r if r is not None else (Fr(10**9), None)       # empty piece
        def Hf(fr, box):
            (S0, S1), (X0, X1), (Z0, Z1) = box
            A = np.array([[1.,0,0],[-1.,0,0],[0,1.,0],[0,-1.,0],[0,0,1.],[0,0,-1.],[-6., float(Q['s2x2']), float(Q['s2z2'])]])
            b = np.array([-float(S0), float(S1), -float(X0), float(X1), -float(Z0), float(Z1), float(Psmax + 6*sg2)])
            Pp = float(Ps)*fr; xz = float(Q['x2z2']) - float(w)**2/(4*Pp)
            M = np.array([[-1., float(Q['s2x2'])/2, float(Q['s2z2'])/2], [float(Q['s2x2'])/2, float(Q['x4']), xz/2], [float(Q['s2z2'])/2, xz/2, float(Q['z4'])]])
            v = _qpmin_f(M, np.array([float(Ps) - Pp, float(Px), float(Pz)]), 0.0, A, b)
            return v[0] if v[1] is not None else 1e9
        def best(box):
            # kappa chosen in floating point; the piece is then certified by ONE exact QP at that kappa
            a_, b_ = 0.001, 0.999
            for _ in range(30):
                c1 = a_ + (b_ - a_)*0.382; c2 = a_ + (b_ - a_)*0.618
                if Hf(c1, box) < Hf(c2, box): a_ = c1
                else: b_ = c2
            fr = Fr((a_ + b_)/2).limit_denominator(10**4)
            if fr <= 0 or fr >= 1: fr = Fr(1, 2)
            val, arg = H(fr, box)
            return val, arg, fr
        stack = [((Fr(0), Stop), (Fr(0), L*L), (Fr(0), mu*mu))]; pieces = []; worst = None
        while stack:
            box = stack.pop(); val, arg, fr = best(box)
            if val >= 0: pieces.append((box, fr)); continue
            if len(pieces) + len(stack) >= maxpieces: return (False, val, arg, fr, len(pieces))
            k = max(range(3), key=lambda i: (box[i][1] - box[i][0])/([Stop, L*L, mu*mu][i] or 1))
            lo, hi = box[k]; mid = (lo + hi)/2
            stack.append(box[:k] + ((lo, mid),) + box[k+1:]); stack.append(box[:k] + ((mid, hi),) + box[k+1:])
        return (True, Fr(0), None, pieces, len(pieces))
    for mu, nm in ((m1, 'inner_m1'), (m2, 'inner_m2')):
        ok, val, arg, fr, npc = inner_qp(mu); rep[nm] = (ok, val, arg, fr); rep['npieces_' + nm[-2:]] = npc
    # (F1') the face s = 0 where the inner polytope misses it: D_mu(X,Z) = Px X + Pz Z + x4 X^2 + z4 Z^2 + x2z2 XZ >= 0
    for mu, nm in ((m1, 'inner0_m1'), (m2, 'inner0_m2')):
        if min(Psmax + Q['s2x2']*X + Q['s2z2']*Z + 6*sg2 for X in (0, L*L) for Z in (0, mu*mu)) >= 0:
            rep[nm] = (True, 'covered'); continue
        M = [[Q['x4'], Q['x2z2']/2], [Q['x2z2']/2, Q['z4']]]
        val, arg = qp_min_polytope(M, [C.f('Px', mu), C.f('Pz', mu)], Fr(0), [[Fr(1), 0], [Fr(-1), 0], [0, Fr(1)], [0, Fr(-1)]],
                                   [Fr(0), L*L, Fr(0), mu*mu])
        rep[nm] = (val >= 0, val, arg)
    # inner at mu = z for z in [m1, m2]: box [0, s1z] x [0, L] x [m1, m2], s1z^2 >= max (Psmax + s2x2 x^2 + s2z2 z^2)/6 + sg2
    n = 3
    if m2 > m1:
        top = max(Psmax + Q['s2x2']*X + Q['s2z2']*Z for X in (0, L*L) for Z in (m1*m1, m2*m2))/6 + sg2
        s1z = sqrt_up(max(top, Fr(0)))
        s, x, z = pvar(0, n), pvar(1, n), pvar(2, n)
        ok, info = certify_box(Gpoly_mu(C, n, s, x, z, z, wsign), [(Fr(0), s1z), (Fr(0), L), (m1, m2)], strict=False)
        rep['inner_z'] = (ok, len(info) if ok else info); rep['s1z'] = s1z
    else: rep['inner_z'] = (True, 0)
    # boundary B (3D sweep): G_mu(mu+1-x, x, mu*zh), x in [0,L], zh in [0,1], mu in [m1,m2]
    xh, zh, mu = pvar(0, n), pvar(1, n), pvar(2, n)
    P = Gpoly_mu(C, n, padd(padd(mu, pconst(C.rho, n)), xh, -1), xh, pmul(mu, zh), mu, wsign)
    ok, info = certify_box(P, [(Fr(0), L), (Fr(0), Fr(1)), (m1, m2)], strict=True)
    rep['bdryB'] = (ok, len(info) if ok else info)
    # boundary A (2D): s = L+1-z at mu in {m1 (z<=m1), m2 (z<=m2), z (z in [m1,m2])}
    n2 = 2; x2, z2 = pvar(0, n2), pvar(1, n2); sA = padd(pconst(L + C.rho, n2), z2, -1)
    for mu_, nm, zr in ((pconst(m1, n2), 'bdryA_m1', (Fr(0), m1)), (pconst(m2, n2), 'bdryA_m2', (Fr(0), m2)), (z2, 'bdryA_z', (m1, m2))):
        if nm == 'bdryA_z' and m2 == m1: rep[nm] = (True, 0); continue
        ok, info = certify_box(Gpoly_mu(C, n2, sA, x2, z2, mu_, wsign), [(Fr(0), L), zr], strict=True)
        rep[nm] = (ok, len(info) if ok else info)
    rep['F_ok'] = all(v[0] for k, v in rep.items() if k.startswith(('inner', 'bdry')))
    return rep

