# Referee's direct Fourier check:  for every mu in [m1,m2] and every (s,x,z) in
#   D(l2,mu) = {s,x,z >= 0, x <= l2, z <= mu, (s + x <= mu+1  or  s + z <= l2+1)}
# prove  G_mu(s,x,z) = Ps s^2 + Px x^2 + Pz z^2 + Q4(s,x,z) - |w(mu)| s x z  >= 0.
# (|w'| <= sxz then gives the Fourier form >= 0.)
# Method (independent of EFFECTIVE.md's F1-F4):
#  * split [m1,m2] where w changes sign (so |w| is affine on each piece) and at mu = l2+1;
#  * far region: two exact charts mapping D onto 4-D boxes,
#      chart B: s = (mu+1-x) tau, z = mu zeta;   chart A: s = (l2+1-z) tau, z = zmax(mu) zeta,
#    zmax = min(mu, l2+1); Bernstein branch and bound in (mu, tau, x, zeta), mu kept as a variable;
#    boxes whose image lies in the cube [0,T0]^3 are skipped;
#  * near region [0,T0]^3 (T0 = 1/2, contained in D(l2,mu) for every mu since l2, m1 >= 1):
#    G is affine in mu there for a fixed point, so check the two endpoint values; use the three
#    projective charts (s,x,z) = t*(1,a,c), t*(a,1,c), t*(a,c,1) and g = G/t^2 (G has no terms of
#    degree < 2), Bernstein in (t,a,c) on [0,T0]x[0,1]^2.
import sys, time
import sympy as sp
from gmpy2 import mpq
from core import load_cells, sprat, poly_terms, bnb

T0 = mpq(1, 2)
mu_, tau_, x_, zeta_, s_, z_, t_, a_, c_ = sp.symbols('mu tau x zeta s z t a c')


def G_expr(cell, eps, s, x, z, mu):
    Qd = {k: sprat(v) for k, v in cell['Q'].items()}
    F = {k: (sprat(v[0]), sprat(v[1])) for k, v in cell['F'].items()}
    aff = lambda k: F[k][0] + F[k][1] * mu
    return (aff('Ps') * s**2 + aff('Px') * x**2 + aff('Pz') * z**2
            + Qd['s4'] * s**4 + Qd['s2x2'] * s**2 * x**2 + Qd['s2z2'] * s**2 * z**2
            + Qd['x4'] * x**4 + Qd['z4'] * z**4 + Qd['x2z2'] * x**2 * z**2
            - eps * aff('w') * s * x * z)


def mu_pieces(cell):
    l1, l2, m1, m2 = cell['box']
    w0, w1 = cell['F']['w']
    cuts = {m1, m2}
    wa, wb = w0 + w1 * m1, w0 + w1 * m2
    if (wa > 0 and wb < 0) or (wa < 0 and wb > 0):
        cuts.add(-w0 / w1)
    if m1 < l2 + 1 < m2:
        cuts.add(l2 + 1)
    cuts = sorted(cuts)
    pieces = []
    for a, b in zip(cuts[:-1], cuts[1:]):
        wm = w0 + w1 * (a + b) / 2
        eps = 1 if wm >= 0 else -1
        pieces.append((a, b, eps))
    return pieces


def check_cell(cell, verbose=True, max_boxes=3_000_000):
    l1, l2, m1, m2 = cell['box']
    assert l2 < m1 + 1, 'chart B needs mu+1-x > 0'
    L2 = sprat(l2)
    res = dict(idx=cell['idx'], ok=True, parts=[], boxes=0)
    t0 = time.time()
    for (ma, mb, eps) in mu_pieces(cell):
        # ---- chart B ----
        G = G_expr(cell, eps, (mu_ + 1 - x_) * tau_, x_, mu_ * zeta_, mu_)
        terms = poly_terms(G, (mu_, tau_, x_, zeta_))
        box = ((ma, mb), (mpq(0), mpq(1)), (mpq(0), l2), (mpq(0), mpq(1)))

        def skipB(b):
            smax = (b[0][1] + 1 - b[2][0]) * b[1][1]
            return smax <= T0 and b[2][1] <= T0 and b[0][1] * b[3][1] <= T0
        r = bnb(terms, box, 'ge0', skip=skipB, max_boxes=max_boxes)
        res['parts'].append(('chartB', str(ma), str(mb), eps, r))
        res['boxes'] += r['boxes']
        if not r['ok']:
            res['ok'] = False
        # ---- chart A ----
        if mb <= l2 + 1:
            zmax_expr = mu_
            zmax = lambda m: m
        else:
            assert ma >= l2 + 1
            zmax_expr = L2 + 1
            zmax = lambda m: l2 + 1
        zA = zmax_expr * zeta_
        G = G_expr(cell, eps, (L2 + 1 - zA) * tau_, x_, zA, mu_)
        terms = poly_terms(G, (mu_, tau_, x_, zeta_))

        def skipA(b):
            zlo = zmax(b[0][0]) * b[3][0]
            smax = (l2 + 1 - zlo) * b[1][1]
            return smax <= T0 and b[2][1] <= T0 and zmax(b[0][1]) * b[3][1] <= T0
        r = bnb(terms, box, 'ge0', skip=skipA, max_boxes=max_boxes)
        res['parts'].append(('chartA', str(ma), str(mb), eps, r))
        res['boxes'] += r['boxes']
        if not r['ok']:
            res['ok'] = False
        # ---- near region: projective charts at the two endpoint values of mu ----
        for m0 in (ma, mb):
            M0 = sprat(m0)
            for name, (S, X, Z) in (('S', (t_, t_ * a_, t_ * c_)), ('X', (t_ * a_, t_, t_ * c_)),
                                    ('Z', (t_ * a_, t_ * c_, t_))):
                Gt = sp.expand(G_expr(cell, eps, S, X, Z, M0))
                g = sp.expand(sp.cancel(Gt / t_**2))
                assert sp.expand(g * t_**2 - Gt) == 0
                terms = poly_terms(g, (t_, a_, c_))
                box3 = ((mpq(0), T0), (mpq(0), mpq(1)), (mpq(0), mpq(1)))
                r = bnb(terms, box3, 'ge0', max_boxes=max_boxes)
                res['parts'].append(('near' + name, str(m0), eps, r))
                res['boxes'] += r['boxes']
                if not r['ok']:
                    res['ok'] = False
    res['time'] = time.time() - t0
    if verbose:
        print('cell %d box %s: Fourier %s, boxes %d, %.1fs' % (
            cell['idx'], [str(v) for v in cell['box']], 'PASS' if res['ok'] else 'FAIL',
            res['boxes'], res['time']), flush=True)
        for p in res['parts']:
            if not p[-1]['ok']:
                print('   FAILED PART', p, flush=True)
    return res


if __name__ == '__main__':
    _, cells = load_cells()
    for i in map(int, sys.argv[1:]):
        check_cell(cells[i])
