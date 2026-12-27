"""Exact checks of the examples at circumference four quoted in the paper.

All arithmetic is in exact rationals (fractions.Fraction).  Arcs are pairs (b, e)
with b < e, read on R/4Z.  Run: python3 exceptions.py
"""
from fractions import Fraction as F
from math import floor, ceil

N = F(4)

def norm(x):
    return x - N * floor(x / N)

def union_mod(arcs):
    """Union of closed arcs on R/NZ, as a sorted list of disjoint closed arcs in [0, 2N)."""
    pts = []
    for b, e in arcs:
        if e - b >= N:
            return [(F(0), N)]
        b0 = norm(b); pts.append((b0, b0 + (e - b)))
    pts.sort()
    out = []
    for b, e in pts:
        if out and b <= out[-1][1]:
            out[-1] = (out[-1][0], max(out[-1][1], e))
        else:
            out.append((b, e))
    # wrap: merge pieces that overlap modulo N
    changed = True
    while changed and len(out) > 1:
        changed = False
        b0, e0 = out[0]; bl, el = out[-1]
        if el >= b0 + N:
            out = [(bl, max(el, e0 + N))] + out[1:-1]
            out.sort(); changed = True
    if out and out[-1][1] - out[0][0] >= N and len(out) == 1:
        return [(F(0), N)]
    return out

def cover_length(arcs):
    """Length of the shortest closed arc of R/NZ containing the union of the arcs."""
    u = union_mod(arcs)
    if u == [(F(0), N)] or sum(e - b for b, e in u) >= N:
        return N
    gaps = []
    for i in range(len(u)):
        e = u[i][1]; nb = u[(i + 1) % len(u)][0] + (N if i + 1 == len(u) else 0)
        gaps.append(nb - e)
    return N - max(gaps)

def mass(arcs):
    return sum(e - b for b, e in arcs)

def avoids(A, B, C):
    """0 not in int A + int B + int C."""
    for a in A:
        for b in B:
            for c in C:
                lo = a[0] + b[0] + c[0]; hi = a[1] + b[1] + c[1]
                k = floor(lo / N) + 1           # least multiple of N strictly above lo
                if N * k < hi:
                    return False
    return True

def sumset(A, B):
    return union_mod([(a[0] + b[0], a[1] + b[1]) for a in A for b in B])

def third(A, B):
    """C = - closure of the complement of A+B."""
    S = sumset(A, B)
    comp = []
    for i in range(len(S)):
        e = S[i][1]; nb = S[(i + 1) % len(S)][0] + (N if i + 1 == len(S) else 0)
        if nb > e:
            comp.append((e, nb))
    return sorted((norm(-e), norm(-e) + (e - b)) for b, e in comp)

def periods(A):
    """Nonzero translations t in [0,N) with A + t = A (as unions of arcs)."""
    U = union_mod(A); res = []
    for b, _ in U:
        t = norm(b - U[0][0])
        if t != 0 and union_mod([(x + t, y + t) for x, y in U]) == U:
            res.append(t)
    return res

def best_multiplier(sets, maxh=None):
    """Least h >= 1 with every h*X in a closed arc of length <= 2, or None (exhaustive)."""
    w = min(e - b for X in sets for b, e in X)
    hmax = maxh or int(2 / w) + 1          # an arc of length w needs h*w <= 2
    best = []
    for h in range(1, hmax + 1):
        L = [cover_length([(h * b, h * e) for b, e in X]) for X in sets]
        best.append((h, L))
        if all(l <= 2 for l in L):
            return h, best
    return None, best

def report(name, A, B, C):
    print("==", name)
    for nm, X in zip("ABC", (A, B, C)):
        print(f"  {nm} = {[(str(b), str(e)) for b, e in X]}  mass {mass(X)}  periods {[str(t) for t in periods(X)]}")
    print("  avoidance:", avoids(A, B, C), "  mu(A+B) =", mass(sumset(A, B)), " components of A+B:", len(sumset(A, B)))
    h, tab = best_multiplier([A, B, C])
    print("  multiplier putting all three in arcs of length <= 2:", h)
    print("  least cover lengths for h=1..6:", [(hh, [str(x) for x in L]) for hh, L in tab[:6]])

if __name__ == "__main__":
    D = [(F(0), F(3, 5)), (F(1), F(5, 4)), (F(2), F(43, 20))]
    report("three translates, three components (all equal to D)", D, D, D)
    report("check C = third(D, D)", D, D, third(D, D))
    D2 = sorted([(b / 2 + k * 2, e / 2 + k * 2) for b, e in D for k in (0, 1)])
    report("pullback of D by x -> 2x (six components, period 2)", D2, D2, D2)
    A = [(F(1, 40), F(1, 2)), (F(9, 8), F(33, 20))]
    B = [(F(3, 40), F(9, 40)), (F(47, 40), F(77, 40)), (F(119, 40), F(123, 40))]
    report("(2,3,2) example", A, B, third(A, B))

def ratio_example():
    """Circumference 10: the count condition l/m + l/n < 3 of Theorem A cannot be dropped."""
    global N
    N = F(10)
    A = [(F(0), F(1, 2)), (F(37, 10), F(42, 10))]
    B = [(F(0), F(1))]
    S = sumset(A, B)
    print("== circumference 10, A =", [(str(b), str(e)) for b, e in A], " B = [0,1]")
    print("  masses", mass(A), mass(B), " mu(A+B) =", mass(S), " components of A+B:", len(S))
    w = min(e - b for X in (A, B) for b, e in X)
    good = [h for h in range(1, int(2 / w) + 2)
            if cover_length([(h * b, h * e) for b, e in A]) <= 2 and cover_length([(h * b, h * e) for b, e in B]) <= 2]
    print("  multipliers h >= 1 with hA, hB in arcs of length <= 2:", good)
    N = F(4)

def example6(pmax=400):
    """Grynkiewicz's Example 6: p = 4r+11 prime, A = [0,r+1] u {r+3, 2r+6}; least progression length."""
    def isprime(n):
        return n > 1 and all(n % q for q in range(2, int(n ** 0.5) + 1))
    for r in range(2, (pmax - 11) // 4 + 1):
        p = 4 * r + 11
        if not isprime(p):
            continue
        A = set(range(0, r + 2)) | {r + 3, 2 * r + 6}
        S = {(a + b) % p for a in A for b in A}
        best = p
        for d in range(1, p):
            inv = pow(d, p - 2, p)
            pts = sorted((a * inv) % p for a in A)
            gaps = [(pts[(i + 1) % len(pts)] - pts[i]) % p for i in range(len(pts))]
            best = min(best, p - max(gaps) + 1)
        C = p - len(S)
        assert len(A) == r + 4 and len(S) == 3 * r + 8 == p - r - 3 and C == r + 3
        assert best == 2 * r + 7, (p, best)
    print("== Example 6 checked for all primes p = 4r+11 <=", pmax, ": |A| = r+4, |2A| = p-r-3, |C| = r+3, least progression 2r+7")

if __name__ == "__main__":
    ratio_example()
    example6()
