"""Checks of two illustrations: the trio at p = 1019 of Section w6-C8 and the third exceptional example at the quarter.

(1) Hausdorff distance.  X_1 = [0,150] u [254,316] u [509,549], X_2 = {0} u (X_1+1), X_3 = X_2+1 modulo p = 1019, read on
R/4Z through a -> 4a/p, against translates of D = [0,w_0] u [1,1+w_1] u [2,2+w_2], w_1 = 252/p, w_2 = 164/p,
w_0 = 1-w_1-w_2.  In units of 1/(2p) the circle has length 8p, the points of X_i are multiples of 8 and the ends of the
arcs are even.  The distance of a finite set X to a union of arcs Y = D+t is the maximum of max_{x in X} d(x,Y) and
max_{y in Y} d(y,X); the second is attained at an end of an arc of Y or at a midpoint between neighbouring points of X.
(2) U = [0,5/7] u [11/7,13/7] on R/4Z: U+U, C = -cl(complement), shortest arcs containing hU, hC.
(3) All unions U of arcs of measure one with endpoints in (1/g)Z, 3 <= g <= 7, and mu(U+U) = 3: for which of them does no
h put U alone into an arc of length two?
Python 3, standard library, integer arithmetic.   Run: python3 examples_quarter.py
"""
from collections import Counter
from fractions import Fraction as F
from itertools import combinations


# ---- (1)
def hausdorff(X, arcs, L):
    """X: points, arcs: disjoint closed arcs (b, e), everything in integers modulo L; exact Hausdorff distance"""
    X = sorted(x % L for x in X)
    def to_arcs(x): return min(0 if (x - b) % L <= e - b else min((b - x) % L, (x - e) % L) for b, e in arcs)
    def to_X(y): return min(min((y - x) % L, (x - y) % L) for x in X)
    cand = [y for a in arcs for y in a]
    for x, y in zip(X, X[1:] + [X[0] + L]):
        assert (x + y) % 2 == 0
        m = (x + y) // 2
        if any((m - b) % L <= e - b for b, e in arcs): cand.append(m)
    return max(max(map(to_arcs, X)), max(to_X(y) for y in cand))


def part1():
    p = 1019; R = lambda a, b: set(range(a, b + 1))
    X1 = R(0, 150) | R(254, 316) | R(509, 549); X2 = {0} | {x + 1 for x in X1}; X3 = {x + 1 for x in X2}
    L = 8 * p; w1, w2 = 2 * 252, 2 * 164; w0 = 2 * p - w1 - w2
    D = [(0, w0), (2 * p, 2 * p + w1), (4 * p, 4 * p + w2)]
    print('(1) distances to translates D+t (exact, t in units of 1/(2p)):')
    for name, X in (('X1', X1), ('X2', X2), ('X3', X3)):
        P = [8 * x for x in X]; best = None
        d0 = hausdorff(P, D, L)
        for t in range(-24, 25):   # t near 0; the best t found gives an upper bound for the least distance
            d = hausdorff(P, [(b + t, e + t) for b, e in D], L)
            if best is None or d < best[0]: best = (d, t)
        print(f'   {name}: t=0: {F(d0, 2 * p)} = {d0 / 2 / p:.5f};  best t={F(best[1], 2 * p)}: {F(best[0], 2 * p)} = {best[0] / 2 / p:.5f}')
        assert F(best[0], 2 * p) < F(7, 1000)


# ---- (2), (3): sets of unit cells of R/MZ, M = 4g
def ssum(A, B, M): return {(a + b + j) % M for a in A for b in B for j in (0, 1)}
def mult(A, h, M): return {(h * a + j) % M for a in A for j in range(h)}
def runs(A, M): return sum((a - 1) % M not in A for a in A)


def hull(A, M):
    if len(A) == M: return M
    best = cur = 0
    for i in range(2 * M):
        cur = 0 if i % M in A else cur + 1; best = max(best, cur)
    return M - best


def part2():
    g = 7; M = 28; U = set(range(0, 5)) | {11, 12}; S = ssum(U, U, M); C = {(-i - 1) % M for i in range(M) if i not in S}
    want = set(range(0, 10)) | set(range(11, 18)) | set(range(22, 26))
    assert S == want and len(U) == g and len(S) == 3 * g and C == set(range(0, 2)) | set(range(6, 10)) | {17}
    assert all({(s + t) % M for s in S} != S for t in range(1, M))
    print('(2) U+U, C as stated, mu(U)=1, mu(U+U)=3, no period; shortest arcs containing hU and hC, h=1..6:')
    print('   ', [(h, str(F(hull(mult(U, h, M), M), g)), str(F(hull(mult(C, h, M), M), g))) for h in range(1, 7)])
    good = [h for h in range(1, M + 1) if hull(mult(U, h, M), M) <= 2 * g and hull(mult(C, h, M), M) <= 2 * g]
    alone = [h for h in range(1, M + 1) if hull(mult(U, h, M), M) <= 2 * g]
    print('    h with both in arcs of length at most two:', good, '; with U alone:', alone); assert not good and alone == [1]


def part3():
    print('(3) sets U (cell 0 occupied) of measure one with mu(U+U)=3 and no h for U alone:')
    for g in range(3, 8):
        M = 4 * g; total = 0; st = Counter()
        for c in combinations(range(1, M), g - 1):
            s = 1
            for i in c: s |= 1 << i
            t = s | s << 1; w = 0
            for i in (0,) + c: w |= t << i
            w = (w | w >> M) & ((1 << M) - 1)
            if bin(w).count('1') != 3 * g: continue
            total += 1; U = {0, *c}
            if any(hull(mult(U, h, M), M) <= 2 * g for h in range(1, 2 * g + 1)): continue
            S = {i for i in range(M) if w >> i & 1}; C = {(-i - 1) % M for i in range(M) if i not in S}
            three = any({(x + r) % M for x in U} == C for r in range(M))
            st[(runs(U, M), runs(C, M), 'C a translate of U' if three else 'C not a translate of U')] += 1
        print(f'    g={g}: {total} sets; failures by (components of U, of U+U, relation): {dict(st)}')
        assert all(k == (3, 3, 'C a translate of U') for k in st)


if __name__ == '__main__':
    part1(); part2(); part3()
