"""Exact verification of a version-2 parametric cell certificate (lp/pcell2.py).  Fractions throughout.
Reduction (see ADAPTIVE.md): for each mu in [m1,m2] the Fourier form G_mu >= 0 on D(L, mu) follows from
 (inner)  G >= 0 on {s^2 <= (Psmax + s2x2 x^2 + s2z2 z^2)/6 + SIG0^2, x <= L, z <= mu}  [checked at mu in {m1, m2, z}]
 (concave) beyond that threshold G is concave in s, so the boundary values suffice:
 (bdryB)  G_mu(mu+1-x, x, z) > 0,  (bdryA) G_mu(L+1-z, x, z) > 0  [mu in {m1, m2, z}].
Physical: affine multipliers, constant Phi: corners of the admissible rectangle in (lam, mu).
Objective: Bernstein in (lam, mu, delta) on the cell /\\ region, N in {63/4, 230} (convex in N)."""
from fractions import Fraction as Fr
import math, sys, itertools
from mpoly import *
from polyqp import qp_min_polytope
sys.path.insert(0, '../lp')
import pcell2 as PC

D_RAT = 2**30
def rat(x, D=D_RAT): return Fr(round(x*D), D)
def sqrt_up(q, den=2**20):
    """rational r >= sqrt(q) (q >= 0)"""
    r = Fr(math.ceil(math.sqrt(float(q))*den) + 1, den)
    while r*r < q: r += Fr(1, den)
    return r

class Cert:
    def __init__(s, cell, v):
        c = PC.Cell(*cell)
        s.cell = [Fr(x).limit_denominator(10**9) for x in cell]
        s.Q = {'s4': Fr(-1)}
        for k in PC.Q4: s.Q[k] = rat(v[PC.iQ[k]])
        s.F = {}
        for k in PC.FA:
            c0, c1 = v[PC.iF[k]], v[PC.iF[k] + 1]
            s.F[k] = (rat(c0 - c1*c.mc/c.hm), rat(c1/c.hm))
        s.P = {}
        for k in PC.PA:
            c0, cl, cm = v[PC.iP[k]], v[PC.iP[k] + 1], v[PC.iP[k] + 2]
            s.P[k] = (rat(c0 - cl*c.lc/c.hl - cm*c.mc/c.hm), rat(cl/c.hl), rat(cm/c.hm))
        l1, l2, m1, m2 = s.cell
        for k in ('z0', 'zA', 'zB', 'zD'):
            lo = min(s.p(k, la, mu) for la in (l1, l2) for mu in (m1, m2))
            if lo < 0: a, bl, bm = s.P[k]; s.P[k] = (a - lo, bl, bm)
        for k in ('Ps', 'Px', 'Pz'):
            lo = min(s.f(k, mu) for mu in (m1, m2))
            if lo < 0: a, b = s.F[k]; s.F[k] = (a - lo, b)
        s.sig0 = Fr(PC.SIG0).limit_denominator(1000)
    @classmethod
    def from_export(cls, d):
        s = cls.__new__(cls); q = Fr
        s.cell = [q(x) for x in d['cell']]; s.Q = {k: q(x) for k, x in d['Q'].items()}
        s.F = {k: (q(a), q(b)) for k, (a, b) in d['F'].items()}; s.P = {k: (q(a), q(b), q(c)) for k, (a, b, c) in d['P'].items()}
        s.sig0 = q(d['sig0']); s.s1 = None
        return s
    def f(s, k, mu): a, b = s.F[k]; return a + b*mu
    def p(s, k, lam, mu): a, bl, bm = s.P[k]; return a + bl*lam + bm*mu
    def export(s):
        st = lambda q: f'{q.numerator}/{q.denominator}'
        return {'cell': [st(x) for x in s.cell], 'Q': {k: st(x) for k, x in s.Q.items()},
                'F': {k: [st(a), st(b)] for k, (a, b) in s.F.items()},
                'P': {k: [st(a), st(b), st(c)] for k, (a, b, c) in s.P.items()}, 'sig0': st(s.sig0)}

def Gpoly_mu(C, n, s, x, z, mu, wsign):
    sq = lambda p: pmul(p, p)
    aff = lambda k: padd(pconst(C.F[k][0], n), pscale(mu, C.F[k][1]))
    p = padd(padd(pmul(aff('Ps'), sq(s)), pmul(aff('Px'), sq(x))), pmul(aff('Pz'), sq(z)))
    for k, t in [('s4', sq(sq(s))), ('s2x2', pmul(sq(s), sq(x))), ('s2z2', pmul(sq(s), sq(z))), ('x4', sq(sq(x))),
                 ('z4', sq(sq(z))), ('x2z2', pmul(sq(x), sq(z)))]:
        p = padd(p, pscale(t, C.Q[k]))
    return padd(p, pscale(pmul(pmul(aff('w'), s), pmul(x, z)), -wsign))

def check_F(C):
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
        def best(box):
            a_, b_ = Fr(1, 1000), Fr(999, 1000)
            for _ in range(24):
                c1 = a_ + (b_ - a_)*Fr(382, 1000); c2 = a_ + (b_ - a_)*Fr(618, 1000)
                if H(c1, box)[0] < H(c2, box)[0]: a_ = c1
                else: b_ = c2
            fr = Fr((a_ + b_)/2).limit_denominator(10**4); val, arg = H(fr, box)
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

def check_P(C, d0):
    l1, l2, m1, m2 = C.cell; Q = C.Q; rep = {}; Smax = l2 + m2 + getattr(C, 'rho', 1); e = 3*d0; wit = {}
    s4, s2x2, s2z2, x4, z4, x2z2 = (Q[k] for k in ('s4', 's2x2', 's2z2', 'x4', 'z4', 'x2z2'))
    worst = {}
    for lam in (l1, l2):
        for mu in (m1, m2):
            z0, zA, zB, zD, yc = (C.p(k, lam, mu) for k in ('z0', 'zA', 'zB', 'zD', 'yc'))
            worst['P0'] = min(worst.get('P0', z0), z0, zA, zB, zD)
            v = qp_min_polytope([[-s4]], [yc], z0 + zA + zB + zD, [[Fr(1)], [Fr(-1)]], [Fr(0), Smax])
            worst['PS'] = min(worst.get('PS', v[0]), v[0])
            if v[0] < 0: wit.setdefault('PS', []).append((float(lam), float(mu), [float(v[1][0]), 0, 0, 0, 0]))
    def piece(IA, IB, name):
        cA = 1 - 4*IA; cB = 1 - 4*IB; cD = 1 - 4*max(IA, IB); w = None
        for lc_ in ['l1', 'l2'] + (['var'] if IB else []):
            for mc_ in ['m1', 'm2'] + (['var'] if IA else []):
                lam_aff = {'l1': (l1, (0, 0, 0)), 'l2': (l2, (0, 0, 0)), 'var': (e, (1, 0, -2))}[lc_]
                mu_aff = {'m1': (m1, (0, 0, 0)), 'm2': (m2, (0, 0, 0)), 'var': (e, (1, -2, 0))}[mc_]
                def mult(k):
                    a, bl, bm = C.P[k]
                    return a + bl*lam_aff[0] + bm*mu_aff[0], [bl*Fr(lam_aff[1][i]) + bm*Fr(mu_aff[1][i]) for i in range(3)]
                Qm = [[Fr(0)]*3 for _ in range(3)]; c = [Fr(0)]*3; c0 = Fr(0)
                for k, idx in (('ya', 1), ('yb', 2), ('yc', 0)):
                    if (k == 'ya' and not IA) or (k == 'yb' and not IB): continue
                    const, lin = mult(k); c[idx] += const
                    for i in range(3): Qm[i][idx] += lin[i]/2; Qm[idx][i] += lin[i]/2
                for k, coef in (('z0', 1), ('zA', cA), ('zB', cB), ('zD', cD)):
                    const, lin = mult(k); c0 += coef*const
                    for i in range(3): c[i] += coef*lin[i]
                Qm[0][0] -= s4; Qm[0][1] -= s2x2/2; Qm[1][0] -= s2x2/2; Qm[0][2] -= s2z2/2; Qm[2][0] -= s2z2/2
                Qm[1][1] -= x4; Qm[2][2] -= z4; Qm[1][2] -= x2z2/2; Qm[2][1] -= x2z2/2
                A = []; b = []
                def add(row, rhs): A.append([Fr(r) for r in row]); b.append(Fr(rhs))
                add((0, 1, 0), 0); add((0, -1, 0), 1 if IA else 0)
                add((0, 0, 1), 0); add((0, 0, -1), 1 if IB else 0)
                add((-1, 0, 0), Smax); add((1, 0, 0), 0)
                for (aff, lo, hi) in ((lam_aff, l1, l2), (mu_aff, m1, m2)):
                    g = aff[1]
                    if any(g): add(tuple(Fr(t) for t in g), aff[0] - lo); add(tuple(-Fr(t) for t in g), hi - aff[0])
                if IA: g = mu_aff[1]; add((1 - g[0], -2 - g[1], -g[2]), -mu_aff[0] + e)
                if IB: g = lam_aff[1]; add((1 - g[0], -g[1], -2 - g[2]), -lam_aff[0] + e)
                v = qp_min_polytope(Qm, c, c0, A, b)
                if v is None: continue
                if w is None or v[0] < w: w = v[0]
                if v[0] < 0:
                    sg, al, be = (float(t) for t in v[1])
                    lam = float(lam_aff[0]) + sum(lam_aff[1][i]*[sg, al, be][i] for i in range(3))
                    mu = float(mu_aff[0]) + sum(mu_aff[1][i]*[sg, al, be][i] for i in range(3))
                    wit.setdefault(name, []).append((lam, mu, [sg, al, be, IA, IB]))
        return w
    worst['PA'] = piece(1, 0, 'PA'); worst['PB'] = piece(0, 1, 'PB'); worst['PAB'] = piece(1, 1, 'PAB')
    rep.update(worst); rep['P_ok'] = all(v >= 0 for v in worst.values()); rep['witness'] = wit
    return rep

def objective_poly_param(C, N):
    n = 3; l, m, d = pvar(0, n), pvar(1, n), pvar(2, n); N = Fr(N); Cn = lambda c: pconst(c, n)
    rho = padd(Cn(1), pscale(d, Fr(-3))); S = padd(padd(l, m), rho); sq = lambda p: pmul(p, p)
    affF = lambda k: padd(Cn(C.F[k][0]), pscale(m, C.F[k][1]))
    affP = lambda k: padd(padd(Cn(C.P[k][0]), pscale(l, C.P[k][1])), pscale(m, C.P[k][2]))
    Q = C.Q; p = {}
    terms = [(affP('ya'), pscale(padd(sq(l), pmul(d, l), -1), N)), (affP('yb'), pscale(padd(sq(m), pmul(d, m), -1), N)),
             (affP('yc'), pscale(padd(sq(S), pmul(d, S), -1), N)), (affP('z0'), pscale(padd(Cn(N), d, -1), N)),
             (affF('Ps'), padd(pscale(S, N), sq(S), -1)), (affF('Px'), padd(pscale(l, N), sq(l), -1)),
             (affF('Pz'), padd(pscale(m, N), sq(m), -1)), (affF('w'), padd(pscale(pmul(l, m), N), pmul(pmul(l, m), S), -1))]
    Zt = pscale(padd(pscale(padd(padd(m, l, -1), rho), Fr(3)), pscale(d, Fr(3))), N)
    terms += [(affP('zA'), Zt), (affP('zB'), Zt), (affP('zD'), Zt)]
    for k, t in [('s4', padd(pscale(pmul(d, sq(S)), N), sq(sq(S)), -1)), ('s2x2', padd(pscale(pmul(d, pmul(S, l)), N), pmul(sq(S), sq(l)), -1)),
                 ('s2z2', padd(pscale(pmul(d, pmul(S, m)), N), pmul(sq(S), sq(m)), -1)), ('x4', padd(pscale(pmul(d, sq(l)), N), sq(sq(l)), -1)),
                 ('z4', padd(pscale(pmul(d, sq(m)), N), sq(sq(m)), -1)), ('x2z2', padd(pscale(pmul(d, pmul(l, m)), N), pmul(sq(l), sq(m)), -1))]:
        terms.append((Cn(Q[k]), t))
    for a, t in terms: p = padd(p, pmul(a, t))
    return p

def in_region_pt(pt): lam, mu = pt[0], pt[1]; return lam >= 1 and lam <= mu <= min(2*lam, Fr(3))
def box_meets_region(bx):
    (la, lb), (ma, mb) = bx[0], bx[1]
    return not (mb < la or ma > 2*lb or ma > 3 or lb < 1)

N1 = Fr(63, 4)   # lower end of the N-range; Theorem E uses 63/4 (set vpc2.N1 for other constants)

def check_O(C, d0, da=Fr(0)):
    l1, l2, m1, m2 = C.cell; rep = {}
    for N in (N1, Fr(230)):
        p = pscale(objective_poly_param(C, N), Fr(-1))
        ok, info = certify_box(p, [(l1, l2), (m1, m2), (da, d0)], strict=True, keep=box_meets_region, pt_ok=in_region_pt)
        rep[f'O{float(N)}'] = (ok, len(info) if ok else info)
    rep['O_ok'] = all(v[0] for v in rep.values())
    return rep

def verify(cell, v, d0=Fr(1, 3000), da=Fr(0)):
    C = Cert(cell, v); C.rho = 1 - 3*da; F = check_F(C); P = check_P(C, d0); O = check_O(C, d0, da)
    return C, F, P, O

def verify_export(d, d0=Fr(1, 3000), da=Fr(0)):
    C = Cert.from_export(d); C.rho = 1 - 3*da; F = check_F(C); P = check_P(C, d0); O = check_O(C, d0, da)
    return C, F, P, O
