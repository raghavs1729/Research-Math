"""Numerical sup_z T(z) (both sides) for every size triple (r, a, b) with r+3 <= a <= b,
a <= 2r+4, b <= 2r+5, and the proposed T = ceil(1.03 sup).

usage: python3 sups.py r [r ...]   -> prints "r a b sup T" lines
"""
import sys, math
from gen import sup_T

for r in map(int, sys.argv[1:]):
    for a in range(r + 3, 2 * r + 5):
        for b in range(a, 2 * r + 6):
            s = sup_T(r, a, b)
            sup = max(s[True][0], s[False][0])
            T = math.ceil(1.03 * sup)
            print(f"{r} {a} {b} {sup:.2f} {T}  (true {s[True][0]:.2f} @ {s[True][1]:.4f}, false {s[False][0]:.2f} @ {s[False][1]:.4f})", flush=True)
