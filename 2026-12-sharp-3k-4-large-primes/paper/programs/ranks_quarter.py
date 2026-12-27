"""Ranks r, k, j, p_H of Theorem w3-rank on trios on R/4Z, and Step 1 of Theorem w3-onelist on the examples.

For a trio (A,B,C) of finite unions of arcs of measure one on R/4Z with 0 not in int A + int B + int C, with lifts
[b_v,e_v] (lengths divided by four) and K_T = floor(b_i+b_j+b_k):
  2r  = generic rank of w(z,x) = i_x tau_z,  tau_z the alternating three-form with entries z^(-K_T);
  2k  = generic rank of i_v S on E (v in E = sums zero on each list), S with entries -K_T when two arguments lie in E;
  H_v = radical of i_v S on E;   j = rank of S(v, h, .) for h in H_v;   p_H = dim D - 2r.
The ranks are computed at random points modulo the prime P = 2^31 - 1.  Each is a lower bound for the generic rank over
C; it is the generic rank unless the random point is special (probability of order 10^-7 per rank).
On Example three the values are exact: dim D = 9 and x lies in the kernel, so 2r <= 8, and dim E = 6 and v lies in the
radical, so 2k <= 4; the computed lower bounds are 8 and 4.
Step 1 of Theorem w3-onelist: the lines C U^n w and w are non-orthogonal iff c_n = sum_l p_l e(n x_l) is not 0, with
p_l = |<w,f_l>|^2 proportional to e(-x_l) prod_j (e(x_l)-e(y_j)) / prod_(j != l) (e(x_l)-e(x_j)) (x starts, y ends,
e(t) = exp(2 pi i t); expand det(Z-RU)/det(Z-U) = 1 - (i-1) sum_l p_l e(x_l)/(Z-e(x_l)), whose zeros are the e(y_j));
the number of components of the graph is the gcd of the n with c_n != 0 and the order of U.  This is computed with a root
of unity modulo a prime; a nonzero residue proves c_n != 0, and for a list with period 1/2, c_n = 0 for odd n by symmetry.
Python 3, standard library, integer arithmetic.   Run: python3 ranks_quarter.py
"""
import random
from collections import Counter
from fractions import Fraction as F
from itertools import combinations, product
from math import floor, gcd

P = 2**31 - 1
rng = random.Random(1)


def eliminate(M, p=P):
    """rank and a basis of the (right) kernel of M modulo p"""
    M = [[x % p for x in row] for row in M]; n = len(M[0]); piv = []; r = 0
    for c in range(n):
        q = next((i for i in range(r, len(M)) if M[i][c]), None)
        if q is None: continue
        M[r], M[q] = M[q], M[r]
        inv = pow(M[r][c], -1, p); M[r] = [x * inv % p for x in M[r]]
        for i in range(len(M)):
            if i != r and M[i][c]:
                f = M[i][c]; M[i] = [(a - f * b) % p for a, b in zip(M[i], M[r])]
        piv.append(c); r += 1
    ker = []
    for c in range(n):
        if c in piv: continue
        v = [0] * n; v[c] = 1
        for i, pc in enumerate(piv): v[pc] = -M[i][c] % p
        ker.append(v)
    return r, ker


SGN = {(0, 1, 2): 1, (1, 2, 0): 1, (2, 0, 1): 1, (0, 2, 1): -1, (2, 1, 0): -1, (1, 0, 2): -1}


def contraction(T, m, x):
    """matrix of i_x tau, tau the alternating extension of the trilinear form T[i][j][k]; coordinates list by list"""
    off = [0, m[0], m[0] + m[1]]; n = sum(m); W = [[0] * n for _ in range(n)]
    for i, j, k in product(*map(range, m)):
        t = T[i][j][k]; idx = (off[0] + i, off[1] + j, off[2] + k)
        for (a, b, c), s in SGN.items():
            W[idx[b]][idx[c]] = (W[idx[b]][idx[c]] + s * t * x[idx[a]]) % P
    return W


def form(W, U, V):
    WV = [[sum(a * b for a, b in zip(row, v)) % P for v in V] for row in W]
    return [[sum(u[i] * WV[i][c] for i in range(len(u))) % P for c in range(len(V))] for u in U]


def ranks(lists):
    """lists: three lists of (start, end) on R/4Z, exact; returns (r, k, j, p_H, dim D)"""
    L = [sorted((F(b) / 4, F(e) / 4) for b, e in X) for X in lists]; m = [len(X) for X in L]; n = sum(m)
    K = [[[floor(a[0] + b[0] + c[0]) for c in L[2]] for b in L[1]] for a in L[0]]
    for i, j, k in product(*map(range, m)):   # avoidance
        assert L[0][i][1] + L[1][j][1] + L[2][k][1] <= K[i][j][k] + 1
    z = rng.randrange(2, P); kmax = max(abs(x) for a in K for b in a for x in b)
    zi = pow(z, -1, P); pw = {t: pow(zi, t, P) if t >= 0 else pow(z, -t, P) for t in range(-kmax, kmax + 1)}
    T = [[[pw[x] for x in b] for b in a] for a in K]
    r2, _ = eliminate(contraction(T, m, [rng.randrange(P) for _ in range(n)]))
    off = [0, m[0], m[0] + m[1]]
    E = []
    for l in range(3):
        for i in range(1, m[l]):
            v = [0] * n; v[off[l]] = P - 1; v[off[l] + i] = 1; E.append(v)
    co = [rng.randrange(P) for _ in E]; v = [sum(c * e[i] for c, e in zip(co, E)) % P for i in range(n)]
    S = [[[-x for x in b] for b in a] for a in K]
    W = contraction(S, m, v); k2, rad = eliminate(form(W, E, E))
    H = [[sum(c * e[i] for c, e in zip(h, E)) % P for i in range(n)] for h in rad]
    I = [[int(i == j) for i in range(n)] for j in range(n)]
    j = eliminate(form(W, H, I))[0]
    assert r2 % 2 == 0 == k2 % 2
    return r2 // 2, k2 // 2, j, n - r2, n


# ---- the graph of Step 1 of Theorem w3-onelist
def is_prime(q): return all(q % d for d in range(2, int(q**.5) + 1))


def graph_components(X):
    x = [F(b) / 4 for b, e in X]; y = [F(e) / 4 for b, e in X]; q0 = 1
    for t in x + y: q0 = q0 * t.denominator // gcd(q0, t.denominator)
    q0 = q0 * 4 // gcd(q0, 4); q = 10**6 // q0 * q0 + 1
    while not is_prime(q): q += q0
    w = next(w for w in (pow(a, (q - 1) // q0, q) for a in range(2, q)) if all(pow(w, q0 // d, q) != 1 for d in range(2, q0 + 1) if q0 % d == 0))
    e = lambda t: pow(w, int(t * q0) % q0, q)
    weights = []
    for l, a in enumerate(x):
        num, den = 1, e(a)
        for b in y: num = num * (e(a) - e(b)) % q
        for i, b in enumerate(x):
            if i != l: den = den * (e(a) - e(b)) % q
        weights.append(num * pow(den, -1, q) % q)
    assert sum(weights) * pow(1 - pow(w, q0 // 4, q), -1, q) % q == 1   # sum of the p_l is 1 (q0 is a multiple of 4)
    c = [sum(p * e(n * a) for p, a in zip(weights, x)) % q for n in range(q0)]
    g = q0
    for n in range(q0):
        if c[n]: g = gcd(g, n)
    return g


# ---- trios on the grid (1/g)Z as sets of unit cells of R/4gZ
def bodies(g):
    K = 4 * g; seen = set()
    for c in combinations(range(1, K), g - 1):
        s = 1
        for i in c: s |= 1 << i
        seen.add(min(((s << r) | (s >> (K - r))) & ((1 << K) - 1) for r in range(K)))
    return sorted(seen)


def arcs(s, g):
    K = 4 * g; out = []
    for i in range(K):
        if s >> i & 1 and not s >> ((i - 1) % K) & 1:
            n = 1
            while s >> ((i + n) % K) & 1: n += 1
            out.append((F(i, g), F(i + n, g)))
    return out


def shape(a, b, c, g):
    K = 4 * g; full = (1 << K) - 1; rots = lambda s: {((s << r) | (s >> (K - r))) & full for r in range(K)}
    ra, rb, rc = rots(a), rots(b), rots(c); cnt = [len(arcs(s, g)) for s in (a, b, c)]
    periodic = any(len(t) < K for t in (ra, rb, rc)); three = b in ra and c in ra
    return cnt, periodic, three, (not periodic and min(cnt) >= 3 and not (cnt == [3, 3, 3] and three))


def third(a, b, g):
    K = 4 * g; full = (1 << K) - 1; ta = a | ((a << 1) | (a >> (K - 1))) & full; s = 0
    for i in range(K):
        if b >> i & 1: s |= ((ta << i) | (ta >> (K - i))) & full
    if bin(s).count('1') != 3 * g: return None
    return sum(1 << (K - 1 - i) for i in range(K) if not s >> i & 1)


def solved(cells, g):
    K = 4 * g
    for h in range(1, 2 * g + 1):
        ok = True
        for s in cells:
            y = {(h * i + j) % K for i in range(K) if s >> i & 1 for j in range(h)}
            best = cur = 0
            for i in range(2 * K):
                cur = 0 if i % K in y else cur + 1; best = max(best, cur)
            if len(y) == K or K - best > 2 * g: ok = False; break
        if ok: return True
    return False


if __name__ == '__main__':
    D = [('0', '3/5'), ('1', '5/4'), ('2', '43/20')]
    half = [(F(b) / 2 + s, F(e) / 2 + s) for s in (0, 2) for b, e in D]
    A = [('1/40', '1/2'), ('9/8', '33/20')]; B = [('3/40', '9/40'), ('47/40', '77/40'), ('119/40', '123/40')]
    C = [('14/5', '131/40'), ('39/10', '177/40')]
    print('Examples: (r, k, j, p_H, dim D); components of the graph of Step 1 for each list')
    for name, t in (('three', (D, D, D)), ('periodic', (half, half, half)), ('two', (A, B, C))):
        print('  Example', name, ranks(t), [graph_components(X) for X in t])
    for g in (3, 4, 5):
        bs = bodies(g); st = Counter()
        for a in bs:
            for b in bs:
                c = third(a, b, g)
                if c is None: continue
                cnt, per, three, hyp = shape(a, b, c, g)
                r, k, j, pH, n = ranks([arcs(s, g) for s in (a, b, c)])
                if hyp:
                    st['under the hypotheses'] += 1
                    if (r, j) != (k + 1, 0) or pH < 2: st['under the hypotheses, FAILURE of r=k+1, j=0, p_H>=2'] += 1
                elif not solved((a, b, c), g):
                    st[f'exceptional trios, counts {tuple(cnt)}, three translates {three}, periodic {per}: (r-k, j, p_H) = {(r - k, j, pH)}'] += 1
                else:
                    st['neither (solved, hypotheses not satisfied)'] += 1
        print(f'g = {g}: all pairs (A,B) up to translation of A and of B, with mu(A+B) = 3')
        for key, v in sorted(st.items()): print('   ', key, ':', v)
    for g in (6, 7):
        st = Counter()
        for a in bodies(g):
            c = third(a, a, g)
            if c is None or solved((a, a, c), g): continue
            cnt, per, three, hyp = shape(a, a, c, g)
            r, k, j, pH, n = ranks([arcs(s, g) for s in (a, a, c)])
            st[f'counts {tuple(cnt)}, three translates {three}, periodic {per}: (r-k, j, p_H) = {(r - k, j, pH)}'] += 1
        print(f'g = {g}: exceptional trios with A = B')
        for key, v in sorted(st.items()): print('   ', key, ':', v)
