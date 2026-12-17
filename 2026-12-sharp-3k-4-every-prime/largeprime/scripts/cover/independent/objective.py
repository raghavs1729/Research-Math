# Referee's direct objective check: obj(lam, mu, delta, N) < 0 for (lam,mu) in K ∩ Omega,
# delta in [0, 1/3000], N in [63/4, 230]  (N kept as a Bernstein variable; no convexity argument).
# obj is built from my own transcription of Lean's `objective` with theta_L (Lemma S(3) verified
# symbolically in lemma_s.py), via objective(theta_L; lam R, mu R, R-3, N R) / R^4, R = 1/delta.
import sys, time
import sympy as sp
from gmpy2 import mpq
from core import load_cells, sprat, poly_terms, bnb

lam, mu, dl, N, R = sp.symbols('lam mu delta N R', positive=True)
D0 = mpq(1, 3000)


def lean_objective(T, a, b, r, p):
    S = a + b + r
    phys = lambda sg, x, y: (T['s4']*sg**2 + T['s2x2']*sg*x + T['s2z2']*sg*y + T['x4']*x**2
                             + T['z4']*y**2 + T['x2z2']*x*y)
    return (T['Ps']*(p*S - S**2) + T['Px']*(p*a - a**2) + T['Pz']*(p*b - b**2)
            + p*(phys(S, a, b) + T['ya']*(a**2 - a) + T['yb']*(b**2 - b)
                 + T['yc']*(S**2 - S) + T['z0']*(p - 1)
                 + (T['zA'] + T['zB'] + T['zD'])*(3*(b - a + r) + 3))
            - (T['s4']*S**4 + T['s2x2']*S**2*a**2 + T['s2z2']*S**2*b**2
               + T['x4']*a**4 + T['z4']*b**4 + T['x2z2']*a**2*b**2)
            + T['w']*(p*a*b - a*b*S))


def obj_expr(cell):
    Qd = {k: sprat(v) for k, v in cell['Q'].items()}
    F = {k: sprat(v[0]) + sprat(v[1])*mu for k, v in cell['F'].items()}
    P = {k: sprat(v[0]) + sprat(v[1])*lam + sprat(v[2])*mu for k, v in cell['P'].items()}
    TL = dict(Qd)
    TL.update(Ps=R**2*F['Ps'], Px=R**2*F['Px'], Pz=R**2*F['Pz'], w=R*F['w'],
              ya=R*P['ya'], yb=R*P['yb'], yc=R*P['yc'],
              z0=R**2*P['z0'], zA=R**2*P['zA'], zB=R**2*P['zB'], zD=R**2*P['zD'])
    o = sp.expand(lean_objective(TL, lam*R, mu*R, R - 3, N*R) / R**4)
    o = sp.expand(o.subs(R, 1/dl))
    return o


def in_omega(L, M):
    return L >= 1 and L <= M and M <= 2*L and M <= 3


def disjoint_from_omega(b):
    # SAT for an axis box vs the convex polygon Omega = {lam>=1, mu>=lam, mu<=2 lam, mu<=3}
    (la, lb), (ma, mb) = b[0], b[1]
    return lb < 1 or mb < la or ma > 2*lb or ma > 3 or la > 3 or mb < 1


def check_cell(cell, verbose=True):
    l1, l2, m1, m2 = cell['box']
    t0 = time.time()
    o = obj_expr(cell)
    terms = poly_terms(o, (lam, mu, dl, N))
    box = ((l1, l2), (m1, m2), (mpq(0), D0), (mpq(63, 4), mpq(230)))
    r = bnb(terms, box, 'lt0', skip=lambda b: disjoint_from_omega(b),
            in_domain=lambda pt: in_omega(pt[0], pt[1]))
    r['time'] = time.time() - t0
    r['idx'] = cell['idx']
    if verbose:
        print('cell %d: objective %s boxes=%d %.1fs %s' % (cell['idx'], 'PASS' if r['ok'] else 'FAIL',
              r['boxes'], r['time'], '' if r['ok'] else r))
    return r


if __name__ == '__main__':
    _, cells = load_cells()
    for i in map(int, sys.argv[1:]):
        check_cell(cells[i])
