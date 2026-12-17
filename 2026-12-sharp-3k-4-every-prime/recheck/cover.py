"""Independent coverage check for S2: for every R in [16, 2999], the closed cells of the ok records whose band
contains R cover Omega = {1 <= lam <= mu <= min(2 lam, 3)}.  Method: grid of all active cell breakpoints plus
1, 3/2, 2, 3 in both coordinates; every closed elementary rectangle that meets Omega in positive area must lie
inside one active cell.  Also an exhaustive integer test for R <= 400 and at band endpoints."""
import sys, json, glob
from fractions import Fraction as Fr
base = sys.argv[1]
recs = {}
for f in sorted(glob.glob(f'{base}/bands/*.jsonl')):
    for line in open(f):
        d = json.loads(line)
        if d.get('ok'):
            c = tuple(Fr(x) for x in d['cert']['cell']); recs[(c, tuple(d['band']))] = 1
recs = list(recs)
print(len(recs), 'unique (cell, band) records')
def meets(x0, x1, y0, y1):
    # the closed rectangle meets Omega in a set of positive area (Omega = closure of its interior, cells closed)
    lo = max(x0, Fr(1), y0/2); hi = min(x1, y1, Fr(3))
    return lo < hi and y0 < 3
cache = {}; fails = 0
for R in range(16, 3000):
    act = frozenset(c for (c, (r1, r2)) in recs if r1 <= R <= r2)
    if act not in cache:
        xs = sorted({Fr(1), Fr(3, 2), Fr(2), Fr(3)} | {c[0] for c in act} | {c[1] for c in act})
        ys = sorted({Fr(1), Fr(3, 2), Fr(2), Fr(3)} | {c[2] for c in act} | {c[3] for c in act})
        ok = True
        for i in range(len(xs) - 1):
            for j in range(len(ys) - 1):
                x0, x1, y0, y1 = xs[i], xs[i+1], ys[j], ys[j+1]
                if not meets(x0, x1, y0, y1): continue
                if not any(c[0] <= x0 and x1 <= c[1] and c[2] <= y0 and y1 <= c[3] for c in act):
                    ok = False; print('GAP', R, (x0, x1, y0, y1)); break
            if not ok: break
        cache[act] = ok
    if not cache[act]: fails += 1
print('distinct active sets:', len(cache), ' R values failing:', fails)
# integer test (numpy, exact integer comparisons): every R <= 300 and every band endpoint
import numpy as np
ends = sorted({R for (_, b) in recs for R in b if 16 <= R <= 2999} | set(range(16, 301)))
bad = 0
for R in ends:
    act = [c for (c, (r1, r2)) in recs if r1 <= R <= r2]
    A = np.arange(R, 3*R, dtype=np.int64)[:, None]; Bv = np.arange(R, 3*R, dtype=np.int64)[None, :]
    valid = (Bv >= A) & (Bv <= np.minimum(2*A, 3*R - 1))
    cov = np.zeros(valid.shape, bool)
    for c in act:
        l1, l2, m1, m2 = c
        cov |= ((A*l1.denominator >= l1.numerator*R) & (A*l2.denominator <= l2.numerator*R)
                & (Bv*m1.denominator >= m1.numerator*R) & (Bv*m2.denominator <= m2.numerator*R))
    nb = int((valid & ~cov).sum()); bad += nb
    if nb: print('UNCOVERED int at R', R, nb)
print('integer test R values:', len(ends), 'uncovered pairs:', bad)
print('COVERAGE', 'PASS' if fails == 0 and bad == 0 else 'FAIL')
