# Referee's coverage check with exact polygon clipping.
from gmpy2 import mpq
from core import load_cells

OMEGA_HALFPLANES = [  # a*lam + b*mu <= c
    (-1, 0, -1),   # lam >= 1
    (1, -1, 0),    # lam <= mu
    (-2, 1, 0),    # mu <= 2 lam
    (0, 1, 3),     # mu <= 3
]


def clip(poly, a, b, c):
    out = []
    n = len(poly)
    for i in range(n):
        P, Q = poly[i], poly[(i + 1) % n]
        fp = a * P[0] + b * P[1] - c
        fq = a * Q[0] + b * Q[1] - c
        if fp <= 0:
            out.append(P)
        if (fp < 0 < fq) or (fq < 0 < fp):
            t = fp / (fp - fq)
            out.append((P[0] + t * (Q[0] - P[0]), P[1] + t * (Q[1] - P[1])))
    return out


def rect_poly(l1, l2, m1, m2):
    return [(l1, m1), (l2, m1), (l2, m2), (l1, m2)]


def omega_clip(l1, l2, m1, m2):
    P = rect_poly(l1, l2, m1, m2)
    for (a, b, c) in OMEGA_HALFPLANES:
        P = clip(P, mpq(a), mpq(b), mpq(c))
        if not P:
            break
    return P


def area(P):
    if len(P) < 3:
        return mpq(0)
    s = mpq(0)
    for i in range(len(P)):
        x1, y1 = P[i]; x2, y2 = P[(i + 1) % len(P)]
        s += x1 * y2 - x2 * y1
    return abs(s) / 2


def covered(rects, name):
    lb = sorted({r[0] for r in rects} | {r[1] for r in rects} | {mpq(1), mpq(3)})
    mb = sorted({r[2] for r in rects} | {r[3] for r in rects} | {mpq(1), mpq(3)})
    bad = []
    nel = 0
    for la, lb_ in zip(lb[:-1], lb[1:]):
        for ma, mb_ in zip(mb[:-1], mb[1:]):
            A = area(omega_clip(la, lb_, ma, mb_))
            if A > 0:
                nel += 1
                if not any(r[0] <= la and lb_ <= r[1] and r[2] <= ma and mb_ <= r[3] for r in rects):
                    bad.append((str(la), str(lb_), str(ma), str(mb_), str(A)))
    # does the breakpoint grid span Omega?  (Omega's bounding box is [1,3]^2)
    span = lb[0] <= 1 and lb[-1] >= 3 and mb[0] <= 1 and mb[-1] >= 3
    print('%s: %d elementary rectangles meet Omega in positive area; uncovered: %d; grid spans [1,3]^2: %s'
          % (name, nel, len(bad), span))
    for b in bad:
        print('   UNCOVERED', b)
    return not bad and span


if __name__ == '__main__':
    _, cells = load_cells()
    grids = [c['grid'] for c in cells]
    boxes = [c['box'] for c in cells]
    ok1 = covered(grids, 'grid cells')
    ok2 = covered(boxes, 'certificate boxes')
    ok3 = True
    for c in cells:
        P = omega_clip(*c['grid'])
        l1, l2, m1, m2 = c['box']
        inside = all(l1 <= x <= l2 and m1 <= y <= m2 for x, y in P)
        A = area(P)
        if not inside or A == 0:
            print('cell', c['idx'], 'grid∩Omega area', A, 'inside cert box:', inside)
        ok3 &= inside
        if c['grid'] != c['box']:
            print('cell %d: grid %s -> cert box %s; grid∩Omega vertices %s; contained: %s' % (
                c['idx'], [str(v) for v in c['grid']], [str(v) for v in c['box']],
                [(str(x), str(y)) for x, y in P], inside))
    # every certificate box: does it meet Omega with positive area?
    for c in cells:
        if area(omega_clip(*c['box'])) == 0:
            print('cell', c['idx'], 'certificate box meets Omega in zero area')
    # duplicates / overlaps of grid cells (interiors)
    over = 0
    for i in range(len(grids)):
        for j in range(i + 1, len(grids)):
            a, b = grids[i], grids[j]
            if max(a[0], b[0]) < min(a[1], b[1]) and max(a[2], b[2]) < min(a[3], b[3]):
                over += 1
                print('grid cells overlap:', i, j)
    print('grid-cell interior overlaps:', over)
    print('COVERAGE', 'PASS' if (ok1 and ok2 and ok3) else 'FAIL')
