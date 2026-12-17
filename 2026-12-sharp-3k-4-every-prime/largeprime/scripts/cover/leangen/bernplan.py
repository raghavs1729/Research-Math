import os as _os
ROOT = _os.path.normpath(_os.path.join(_os.path.dirname(_os.path.abspath(__file__)), '../../..'))  # the folder largeprime/
"""Python replica of BernZ.cover (cyclic axes, strict Bernstein positivity) + slice planning + integer data."""
import sys, math
from fractions import Fraction as Fr
from math import lcm
sys.path.insert(0, (ROOT + '/scripts/cover/exact'))
from mpoly import bernstein, degs

def box_int(box):
    D = 1
    for lo, hi in box: D = lcm(D, Fr(lo).denominator, Fr(hi).denominator)
    a = [int(Fr(lo)*D) for lo, hi in box]; h = [int((Fr(hi) - Fr(lo))*D) for lo, hi in box]
    return a, h, D

def check(p, box, ds):
    B = bernstein(p, box, ds)
    import itertools
    return all(B.get(i, Fr(0)) > 0 for i in itertools.product(*[range(d+1) for d in ds]))

def split(box, ax):
    k = ax % 3; lo, hi = box[k]; mid = (lo + hi)/2
    return box[:k] + ((lo, mid),) + box[k+1:], box[:k] + ((mid, hi),) + box[k+1:]

def cover(p, ds, n, ax, box, cnt):
    cnt[0] += 1
    if check(p, box, ds): return True
    if n == 0: return False
    l, r = split(box, ax)
    return cover(p, ds, n - 1, ax + 1, l, cnt) and cover(p, ds, n - 1, ax + 1, r, cnt)

def frontier(d, ax, box):
    if d == 0: return [(ax, box)]
    l, r = split(box, ax)
    return frontier(d - 1, ax + 1, l) + frontier(d - 1, ax + 1, r)

def plan(p, box, fuel=40, maxcalls=48):
    """returns (ok, total calls, d, slices [(i, j)]) where slices partition range(2^d) with <= maxcalls calls each"""
    ds = [max(d, 1) for d in degs(p, len(box))]
    # 3D required by BernZ: pad 2D to 3D with a trivial third axis upstream
    cnt = [0]
    ok = cover(p, ds, fuel, 0, tuple(box), cnt)
    if not ok: return False, cnt[0], None, None
    d = 0
    while True:
        fr = frontier(d, 0, tuple(box)); costs = []
        for ax, b in fr:
            c = [0]; assert cover(p, ds, fuel - d, ax, b, c); costs.append(c[0])
        if max(costs) <= maxcalls or d >= 12: break
        d += 1
    slices = []; i = 0
    while i < len(costs):
        j = i; tot = 0
        while j < len(costs) and tot + costs[j] <= maxcalls: tot += costs[j]; j += 1
        if j == i: j = i + 1
        slices.append((i, j, sum(costs[i:j]))); i = j
    return True, cnt[0], d, slices
