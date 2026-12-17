# Referee's direct physical-side check (hP after scaling).
# For every (lam,mu) in the certificate box K, delta in (0, d0], and every real (sig, al, be) with
#   0 <= al, be <= 1,  0 <= sig <= lam + mu + 1   (true bound: lam+mu+rho, rho < 1),
#   al > 0 => sig >= mu - 3 d0 + 2 al,   be > 0 => sig >= lam - 3 d0 + 2 be,   sig = 0 => al = be = 0,
# show  D = Bd - Phi >= 0, where Bd uses the indicators (iS, iA, iB).
# Each sign pattern is a quadratic minimised EXACTLY over a polytope in (lam, mu, sig[, al][, be])
# by enumerating all faces and solving the KKT system of each face in Q (global minimum of a quadratic
# over a polytope is attained at the unique stationary point of some face).
import sys, time, itertools
import sympy as sp
from gmpy2 import mpq
from core import load_cells, sprat, solve_exact, rank_exact

lam, mu, sig, al, be = sp.symbols('lam mu sig al be')
E = mpq(3, 3000)   # 3*delta0


def quad_data(expr, gens):
    expr = sp.expand(expr)
    n = len(gens)
    H = [[mpq(str(sp.Rational(sp.diff(expr, gens[i], gens[j])))) for j in range(n)] for i in range(n)]
    z = {g: 0 for g in gens}
    g = [mpq(str(sp.Rational(sp.diff(expr, gens[i]).subs(z)))) for i in range(n)]
    c = mpq(str(sp.Rational(expr.subs(z))))
    P = sp.Poly(expr, *gens)
    assert P.total_degree() <= 2
    return H, g, c


def qeval(H, g, c, v):
    n = len(v)
    tot = c
    for i in range(n):
        tot += g[i] * v[i]
        hv = 0
        for j in range(n):
            hv += H[i][j] * v[j]
        tot += v[i] * hv / 2
    return tot


def qp_min(H, g, c, A, b):
    """Exact global min of 1/2 v'Hv + g'v + c over {A v <= b} (bounded polytope)."""
    n = len(g)
    m = len(A)
    best, arg, nface = None, None, 0
    for k in range(0, n + 1):
        for I in itertools.combinations(range(m), k):
            AI = [A[i] for i in I]
            if k and rank_exact(AI) < k:
                continue
            # KKT: H v + A_I^T nu = -g ; A_I v = b_I
            M = []
            for i in range(n):
                M.append([H[i][j] for j in range(n)] + [A[r][i] for r in I])
            for r in I:
                M.append([A[r][j] for j in range(n)] + [mpq(0)] * k)
            rhs = [-g[i] for i in range(n)] + [b[r] for r in I]
            sol = solve_exact(M, rhs)
            if sol is None:
                continue
            v = sol[:n]
            if any(sum(A[r][j] * v[j] for j in range(n)) > b[r] for r in range(m)):
                continue
            nface += 1
            val = qeval(H, g, c, v)
            if best is None or val < best:
                best, arg = val, v
    return best, arg, nface


def mult(cell, k, L, M):
    a, bl, bm = cell['P'][k]
    return sprat(a) + sprat(bl) * L + sprat(bm) * M


def phi(cell, S, A_, B_):
    Q = {k: sprat(v) for k, v in cell['Q'].items()}
    return (Q['s4'] * S**2 + Q['s2x2'] * S * A_ + Q['s2z2'] * S * B_ + Q['x4'] * A_**2
            + Q['z4'] * B_**2 + Q['x2z2'] * A_ * B_)


def check_cell(cell, sigma_cap='direct', verbose=True):
    l1, l2, m1, m2 = cell['box']
    m = lambda k: mult(cell, k, lam, mu)
    out = dict(idx=cell['idx'], ok=True, items=[])
    t0 = time.time()
    # z's >= 0 on K (affine: corners) -- Lean needs z0,zA,zB,zD >= 0 at the actual point
    for k in ('z0', 'zA', 'zB', 'zD'):
        a, bl, bm = cell['P'][k]
        vals = [a + bl * L + bm * M for L in (l1, l2) for M in (m1, m2)]
        ok = min(vals) >= 0
        out['items'].append((k + '>=0', ok, min(vals)))
        out['ok'] &= ok
    # patterns: (iA, iB) with iS = 1 ; plus the sigma = 0 case (D = z0, covered above)
    for (iA, iB) in ((0, 0), (1, 0), (0, 1), (1, 1)):
        Bd = (m('yc') * sig + m('z0') + m('zA') * (1 - 4 * iA) + m('zB') * (1 - 4 * iB)
              + m('zD') * (1 - 4 * max(iA, iB)))
        gens = [lam, mu, sig]
        A_ = al if iA else 0
        B_ = be if iB else 0
        if iA:
            Bd += m('ya') * al; gens.append(al)
        if iB:
            Bd += m('yb') * be; gens.append(be)
        D = Bd - phi(cell, sig, A_, B_)
        H, g, c = quad_data(D, gens)
        n = len(gens)
        rows, rhs = [], []

        def add(coefs, bound):   # sum coefs[var]*var <= bound
            rows.append([mpq(coefs.get(v, 0)) for v in gens]); rhs.append(mpq(bound))
        add({lam: -1}, -l1); add({lam: 1}, l2); add({mu: -1}, -m1); add({mu: 1}, m2)
        add({sig: -1}, 0)
        if sigma_cap == 'direct':
            add({sig: 1, lam: -1, mu: -1}, 1)          # sig <= lam + mu + 1
        else:
            add({sig: 1}, l2 + m2 + 1)                 # EFFECTIVE.md's Smax
        if iA:
            add({al: -1}, 0); add({al: 1}, 1)
            add({mu: 1, al: 2, sig: -1}, E)            # sig >= mu - e + 2 al
        if iB:
            add({be: -1}, 0); add({be: 1}, 1)
            add({lam: 1, be: 2, sig: -1}, E)           # sig >= lam - e + 2 be
        val, arg, nf = qp_min(H, g, c, rows, rhs)
        ok = val >= 0
        out['items'].append(('pattern iA=%d iB=%d' % (iA, iB), ok, val, [str(v) for v in arg], nf))
        out['ok'] &= ok
    out['time'] = time.time() - t0
    if verbose:
        print('cell %d box %s: physical(%s) %s %.1fs' % (cell['idx'], [str(v) for v in cell['box']], sigma_cap,
              'PASS' if out['ok'] else 'FAIL', out['time']))
        for it in out['items']:
            print('    ', it[0], 'OK' if it[1] else 'FAIL', 'min=%.6g' % float(it[2]), it[3:] if len(it) > 3 else '')
    return out


if __name__ == '__main__':
    _, cells = load_cells()
    mode = sys.argv[1]
    for i in map(int, sys.argv[2:]):
        check_cell(cells[i], sigma_cap=mode)
