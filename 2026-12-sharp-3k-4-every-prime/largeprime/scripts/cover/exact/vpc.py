"""Exact verification of a parametric cell certificate (lp/pcell.py): quartic part constant, Ps/Px/Pz/w affine in mu,
physical multipliers affine in (lam, mu).  All arithmetic in Fractions.  See ADAPTIVE.md for the reduction."""
from fractions import Fraction as Fr
import math, sys, itertools
from mpoly import *
from polyqp import qp_min_polytope
sys.path.insert(0, '../lp')
import pcell as PC

def rat(x, D): return Fr(round(x*D), D)

class Cert:
    """exact certificate: Q4 dict, F[k] = (a, b) meaning a + b*mu, P[k] = (a, bl, bm) meaning a + bl*lam + bm*mu"""
    def __init__(s, cell, v, D=2**20):
        c = PC.Cell(*cell)
        s.cell = [Fr(x).limit_denominator(10**9) for x in cell]
        s.Q = {'s4': Fr(-1)}
        for k in PC.Q4: s.Q[k] = rat(v[PC.iQ[k]], D)
        s.F = {}
        for k in PC.FA:
            c0, c1 = v[PC.iF[k]], v[PC.iF[k] + 1]          # c0 + c1*(mu - mc)/hm
            s.F[k] = (rat(c0 - c1*c.mc/c.hm, D), rat(c1/c.hm, D))
        s.P = {}
        for k in PC.PA:
            c0, cl, cm = v[PC.iP[k]], v[PC.iP[k] + 1], v[PC.iP[k] + 2]
            s.P[k] = (rat(c0 - cl*c.lc/c.hl - cm*c.mc/c.hm, D), rat(cl/c.hl, D), rat(cm/c.hm, D))
        l1, l2, m1, m2 = s.cell
        for k in ('z0', 'zA', 'zB', 'zD'):
            lo = min(s.p(k, la, mu) for la in (l1, l2) for mu in (m1, m2))
            if lo < 0: a, bl, bm = s.P[k]; s.P[k] = (a - lo, bl, bm)
        for k in ('Ps', 'Px', 'Pz'):
            lo = min(s.f(k, mu) for mu in (m1, m2))
            if lo < 0: a, b = s.F[k]; s.F[k] = (a - lo, b)
    def f(s, k, mu): a, b = s.F[k]; return a + b*mu
    def p(s, k, lam, mu): a, bl, bm = s.P[k]; return a + bl*lam + bm*mu

def Gpoly_mu(C, n, s, x, z, mu, wsign):
    """polynomial (in n vars) of G_mu(s,x,z) = Ps(mu)s^2+Px(mu)x^2+Pz(mu)z^2+Q4 - wsign*w(mu) s x z, where s,x,z,mu are polys.
    wsign = sign of w on the cell so that -|w| = -wsign*w."""
    sq = lambda p: pmul(p, p)
    aff = lambda k: padd(pconst(C.F[k][0], n), pscale(mu, C.F[k][1]))
    p = padd(padd(pmul(aff('Ps'), sq(s)), pmul(aff('Px'), sq(x))), pmul(aff('Pz'), sq(z)))
    Q = C.Q
    for k, t in [('s4', sq(sq(s))), ('s2x2', pmul(sq(s), sq(x))), ('s2z2', pmul(sq(s), sq(z))), ('x4', sq(sq(x))),
                 ('z4', sq(sq(z))), ('x2z2', pmul(sq(x), sq(z)))]:
        p = padd(p, pscale(t, Q[k]))
    return padd(p, pscale(pmul(pmul(aff('w'), s), pmul(x, z)), -wsign))

def check_F(C, verbose=False):
    l1, l2, m1, m2 = C.cell; L = l2; rep = {}
    w1, w2 = C.f('w', m1), C.f('w', m2)
    if (w1 > 0) != (w2 > 0) and w1 != 0 and w2 != 0: rep['wsign'] = False; return rep
    wsign = 1 if (w1 + w2) > 0 else -1
    Bmax = max(C.f('Ps', mu) + max(C.Q['s2x2'], 0)*L*L + max(C.Q['s2z2'], 0)*mu*mu for mu in (m1, m2))
    s1 = Fr(math.ceil(math.sqrt(max(float(Bmax), 0.0)/6)*256 + 1), 256)
    while 6*s1*s1 < Bmax: s1 += Fr(1, 256)
    s1 = max(s1, min(Fr(1), m1 + 1 - L) - Fr(1, 256))   # larger s1 is allowed if still inside D; keep it near the target
    rep['s1'] = s1; rep['s1_ok'] = s1 <= m1 + 1 - L
    # (ii) inner at mu = m1, m2: AM-GM split -> quadratic in (S,X,Z) on box
    def inner_qp(mu):
        Ps, Px, Pz, w = (C.f(k, mu) for k in ('Ps', 'Px', 'Pz', 'w')); Q = C.Q; best = None
        def H(fr):
            Pp = Ps*fr
            xz = Q['x2z2'] - w*w/(4*Pp)
            M = [[Fr(-1), Q['s2x2']/2, Q['s2z2']/2], [Q['s2x2']/2, Q['x4'], xz/2], [Q['s2z2']/2, xz/2, Q['z4']]]
            val, arg = qp_min_polytope(M, [Ps - Pp, Px, Pz], Fr(0), [[Fr(1),0,0],[Fr(-1),0,0],[0,Fr(1),0],[0,Fr(-1),0],[0,0,Fr(1)],[0,0,Fr(-1)]],
                                       [Fr(0), s1*s1, Fr(0), L*L, Fr(0), mu*mu])
            # value excluding the origin: min over the box minus a tiny ball is what matters; the origin gives 0
            return val
        if Ps <= 0: return (Fr(-1), Fr(0))
        a, b = Fr(1, 1000), Fr(999, 1000)
        for _ in range(28):                      # golden-section on a concave function
            c1 = a + (b - a)*Fr(382, 1000); c2 = a + (b - a)*Fr(618, 1000)
            if H(c1) < H(c2): a = c1
            else: b = c2
        fr = Fr((a + b)/2).limit_denominator(10**4); best = (H(fr), fr)
        return best
    for mu, nm in ((m1, 'm1'), (m2, 'm2')):
        b = inner_qp(mu); rep['inner_' + nm] = (b[0] >= 0, float(b[0]), b[1])
    # (ii) inner at mu = z: G_z(s,x,z) on [0,s1] x [0,L] x [m1,m2]
    n = 3; s, x, z = pvar(0, n), pvar(1, n), pvar(2, n)
    if m2 > m1:
        P = Gpoly_mu(C, n, s, x, z, z, wsign)
        ok, info = certify_box(P, [(Fr(0), s1), (Fr(0), L), (m1, m2)], strict=False)
        rep['inner_z'] = (ok, len(info) if ok else info)
    else: rep['inner_z'] = (True, 0)
    # (iii) boundary B: G_mu(mu+1-x, x, mu*zh) on x in [0,L], zh in [0,1], mu in [m1,m2]
    xh, zh, mu = pvar(0, n), pvar(1, n), pvar(2, n)
    sB = padd(padd(mu, pconst(1, n)), xh, -1)
    P = Gpoly_mu(C, n, sB, xh, pmul(mu, zh), mu, wsign)
    ok, info = certify_box(P, [(Fr(0), L), (Fr(0), Fr(1)), (m1, m2)], strict=True)
    rep['bdryB'] = (ok, len(info) if ok else info)
    # (iv) boundary A: s = L+1-z; at mu = m1 (z<=m1), mu = m2 (z<=m2), mu = z (z in [m1,m2])  [2D]
    n2 = 2; x2, z2 = pvar(0, n2), pvar(1, n2); sA = padd(pconst(L + 1, n2), z2, -1)
    for mu_, nm, zr in ((pconst(m1, n2), 'm1', (Fr(0), m1)), (pconst(m2, n2), 'm2', (Fr(0), m2)), (z2, 'z', (m1, m2))):
        if nm == 'z' and m2 == m1: rep['bdryA_z'] = (True, 0); continue
        P = Gpoly_mu(C, n2, sA, x2, z2, mu_, wsign)
        ok, info = certify_box(P, [(Fr(0), L), zr], strict=True)
        rep['bdryA_' + nm] = (ok, len(info) if ok else info)
    rep['F_ok'] = rep['s1_ok'] and all(v[0] for k, v in rep.items() if k.startswith(('inner', 'bdry')))
    return rep

def check_P(C, d0):
    """corner/edge reduction; Phi constant; multipliers affine in (lam, mu)."""
    l1, l2, m1, m2 = C.cell; Q = C.Q; rep = {}; Smax = l2 + m2 + 1; e = 3*d0
    s4, s2x2, s2z2, x4, z4, x2z2 = (Q[k] for k in ('s4', 's2x2', 's2z2', 'x4', 'z4', 'x2z2'))
    # piece 0 and S at the 4 corners (affine in (lam, mu): corners suffice)
    worst = {}
    for lam in (l1, l2):
        for mu in (m1, m2):
            z0, zA, zB, zD, yc = (C.p(k, lam, mu) for k in ('z0', 'zA', 'zB', 'zD', 'yc'))
            worst['P0'] = min(worst.get('P0', z0), z0, zA, zB, zD)
            v = qp_min_polytope([[-s4]], [yc], z0 + zA + zB + zD, [[Fr(1)], [Fr(-1)]], [Fr(0), Smax])
            worst['PS'] = min(worst.get('PS', v[0]), v[0])
    # general piece: variables (sig, al, be); lam' in {l1, l2, sig+e-2be}, mu' in {m1, m2, sig+e-2al}
    # f = ya(lam',mu') al + yb(...) be + yc(...) sig + z0 + cA zA + cB zB + cD zD - Phi
    def piece(IA, IB):
        cA = 1 - 4*IA; cB = 1 - 4*IB; cD = 1 - 4*max(IA, IB); w = None
        lchoices = ['l1', 'l2'] + (['var'] if IB else []); mchoices = ['m1', 'm2'] + (['var'] if IA else [])
        for lc_ in lchoices:
            for mc_ in mchoices:
                # lam' = a_l + g_l . (sig, al, be), similarly mu'
                lam_aff = {'l1': (l1, (0, 0, 0)), 'l2': (l2, (0, 0, 0)), 'var': (e, (1, 0, -2))}[lc_]
                mu_aff = {'m1': (m1, (0, 0, 0)), 'm2': (m2, (0, 0, 0)), 'var': (e, (1, -2, 0))}[mc_]
                # multiplier k: a + bl*lam' + bm*mu' = const_k + lin_k . v
                def mult(k):
                    a, bl, bm = C.P[k]
                    const = a + bl*lam_aff[0] + bm*mu_aff[0]
                    lin = [bl*Fr(lam_aff[1][i]) + bm*Fr(mu_aff[1][i]) for i in range(3)]
                    return const, lin
                # f(v) = sum_k mult_k(v) * basis_k(v) - Phi(v); basis: ya->al(1), yb->be(2), yc->sig(0), z0->1, zA->cA, ...
                Qm = [[Fr(0)]*3 for _ in range(3)]; c = [Fr(0)]*3; c0 = Fr(0)
                for k, idx in (('ya', 1), ('yb', 2), ('yc', 0)):
                    if (k == 'ya' and not IA) or (k == 'yb' and not IB): continue
                    const, lin = mult(k); c[idx] += const
                    for i in range(3): Qm[i][idx] += lin[i]/2; Qm[idx][i] += lin[i]/2
                for k, coef in (('z0', 1), ('zA', cA), ('zB', cB), ('zD', cD)):
                    const, lin = mult(k); c0 += coef*const
                    for i in range(3): c[i] += coef*lin[i]
                # - Phi(sig, al, be) = -(s4 sig^2 + s2x2 sig al + s2z2 sig be + x4 al^2 + z4 be^2 + x2z2 al be)
                Qm[0][0] -= s4; Qm[0][1] -= s2x2/2; Qm[1][0] -= s2x2/2; Qm[0][2] -= s2z2/2; Qm[2][0] -= s2z2/2
                Qm[1][1] -= x4; Qm[2][2] -= z4; Qm[1][2] -= x2z2/2; Qm[2][1] -= x2z2/2
                # constraints: 0<=al<=1 (if IA) else al=0; same be; sig <= Smax; sig >= mu' - e + 2 al (IA); sig >= lam' - e + 2 be (IB)
                A = []; b = []
                def add(row, rhs): A.append([Fr(r) for r in row]); b.append(Fr(rhs))
                if IA: add((0, 1, 0), 0); add((0, -1, 0), 1)
                else: add((0, 1, 0), 0); add((0, -1, 0), 0)
                if IB: add((0, 0, 1), 0); add((0, 0, -1), 1)
                else: add((0, 0, 1), 0); add((0, 0, -1), 0)
                add((-1, 0, 0), Smax); add((1, 0, 0), 0)
                # lam' in [l1, l2] and mu' in [m1, m2] (affine constraints when 'var'), domain constraints at (lam', mu')
                for (aff, lo, hi) in ((lam_aff, l1, l2), (mu_aff, m1, m2)):
                    g = aff[1]
                    if any(g): add(tuple(Fr(t) for t in g), aff[0] - lo); add(tuple(-Fr(t) for t in g), hi - aff[0])
                if IA:  # sig - 2al - mu' + e >= 0
                    g = mu_aff[1]; add((1 - g[0], -2 - g[1], -g[2]), -mu_aff[0] + e)
                if IB:
                    g = lam_aff[1]; add((1 - g[0], -g[1], -2 - g[2]), -lam_aff[0] + e)
                v = qp_min_polytope(Qm, c, c0, A, b)
                if v is not None and (w is None or v[0] < w): w = v[0]
        return w
    worst['PA'] = piece(1, 0); worst['PB'] = piece(0, 1); worst['PAB'] = piece(1, 1)
    rep.update(worst); rep['P_ok'] = all(v >= 0 for v in worst.values())
    return rep

def objective_poly_param(C, N):
    """obj(lam, mu, delta) with the affine certificate; vars (lam, mu, d)."""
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

def check_O(C, d0):
    l1, l2, m1, m2 = C.cell; rep = {}
    for N in (Fr(63, 4), Fr(230)):
        p = pscale(objective_poly_param(C, N), Fr(-1))
        ok, info = certify_box(p, [(l1, l2), (m1, m2), (Fr(0), d0)], strict=True)
        rep[f'O{float(N)}'] = (ok, len(info) if ok else info)
    rep['O_ok'] = all(v[0] for v in rep.values())
    return rep

def verify(cell, v, d0=Fr(1, 3000)):
    C = Cert(cell, v); F = check_F(C); P = check_P(C, d0); O = check_O(C, d0)
    return C, F, P, O

if __name__ == '__main__':
    import time
    cell = tuple(map(float, sys.argv[1:5])); t0 = time.time()
    ok, v, t = PC.certify(cell); print('LP', ok, t, f'{time.time()-t0:.0f}s', flush=True)
    C, F, P, O = verify(cell, v)
    fl = lambda d: {k: (float(x) if isinstance(x, Fr) else x) for k, x in d.items()}
    print('F', fl(F)); print('P', fl(P)); print('O', fl(O)); print(f'total {time.time()-t0:.0f}s')
