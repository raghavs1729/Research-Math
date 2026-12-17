# Referee re-implementation of EFFECTIVE.md's specific checks (F2), (F3), (F4) (+ preconditions),
# with my own Bernstein engine.  Secondary to fourier.py (which checks the underlying requirement).
import sys, time
import sympy as sp
from gmpy2 import mpq, isqrt
from core import load_cells, sprat, poly_terms, bnb
from fourier import G_expr

s_, x_, z_, zh_, mu_ = sp.symbols('s x z zh mu')


def sqrt_up(qv):
    """rational r with r^2 >= qv >= 0"""
    if qv <= 0:
        return mpq(0)
    D = 2**40
    r = mpq(int(isqrt(int(qv * D * D))) + 1, D)
    assert r * r >= qv
    return r


def check(cell):
    l1, l2, m1, m2 = cell['box']
    L, Lr = l2, sprat(l2)
    out = {}
    w1 = cell['F']['w'][0] + cell['F']['w'][1] * m1
    w2 = cell['F']['w'][0] + cell['F']['w'][1] * m2
    out['w_common_sign'] = (w1 * w2 >= 0)
    eps = 1 if (w1 + w2) > 0 else -1
    Ps = lambda m: cell['F']['Ps'][0] + cell['F']['Ps'][1] * m
    out['Ps>0_endpoints'] = Ps(m1) > 0 and Ps(m2) > 0
    out['s4=-1'] = cell['Q']['s4'] == -1
    Psmax = max(Ps(m1), Ps(m2))
    sg2 = cell['sig0'] ** 2
    Q = cell['Q']
    top = max(Psmax + Q['s2x2'] * X + Q['s2z2'] * Z for X in (0, L * L) for Z in (m1 * m1, m2 * m2)) / 6 + sg2
    s1z = sqrt_up(top)
    # (F2)
    if m2 > m1:
        G = G_expr(cell, eps, s_, x_, z_, z_)
        r = bnb(poly_terms(G, (s_, x_, z_)), ((mpq(0), s1z), (mpq(0), L), (m1, m2)), 'ge0')
        out['F2'] = r['ok']
    # (F3) strict: require min Bernstein coefficient > 0 -> use ge0 on (G - 0) and then also check value > 0
    G = G_expr(cell, eps, mu_ + 1 - x_, x_, mu_ * zh_, mu_)
    T3 = poly_terms(G, (x_, zh_, mu_))
    r = bnb(T3, ((mpq(0), L), (mpq(0), mpq(1)), (m1, m2)), 'lt0' if False else 'ge0')
    out['F3(>=0)'] = r['ok']
    # strictness: -G < 0  <=> G > 0
    r = bnb([(e, -c) for e, c in T3], ((mpq(0), L), (mpq(0), mpq(1)), (m1, m2)), 'lt0')
    out['F3(>0)'] = r['ok']
    # (F4) three cases, strict
    ok4 = True
    for (muv, zr) in ((sprat(m1), (mpq(0), m1)), (sprat(m2), (mpq(0), m2)), (z_, (m1, m2))):
        if muv is z_ and m2 == m1:
            continue
        G = G_expr(cell, eps, Lr + 1 - z_, x_, z_, muv)
        T4 = poly_terms(G, (x_, z_))
        r = bnb([(e, -c) for e, c in T4], ((mpq(0), L), zr), 'lt0')
        ok4 &= r['ok']
    out['F4(>0)'] = ok4
    return out


if __name__ == '__main__':
    _, cells = load_cells()
    t0 = time.time()
    allok = True
    for c in cells:
        o = check(c)
        ok = all(o.values())
        allok &= ok
        print(c['idx'], 'PASS' if ok else 'FAIL', o, flush=True)
    print('ALL PASS' if allok else 'SOME FAIL', '%.1fs' % (time.time() - t0))
