"""For each line (r, a, b, T) of table.txt: the least integer T_min >= sup_z T(z) for which gen.py's
greedy dyadic cover succeeds on both sides, with the box counts at T_min and at the T used.
(Informational: the Lean files use T = ceil(1.03 sup).)

usage: python3 -B mint.py > mint.txt
"""
import math
from gen import sup_T, greedy

print("r a  b  T_used  sup_z T(z)  T_min  boxes@T_min (t+f)  boxes@T_used (t+f)")
for line in open('table.txt'):
    r, a, b, T = map(int, line.split())
    s = sup_T(r, a, b)
    sup = max(s[True][0], s[False][0])
    tu = [len(greedy(r, a, b, T, side)[0]) for side in (True, False)]
    Tm = math.ceil(sup)
    while True:
        res = [greedy(r, a, b, Tm, side)[0] for side in (True, False)]
        if all(z is not None for z in res):
            break
        Tm += 1
    print(f"{r} {a:2d} {b:2d}  {T:5d}   {sup:9.2f}   {Tm:5d}   {len(res[0]):4d}+{len(res[1]):<4d}"
          f"         {tu[0]:3d}+{tu[1]:<3d}", flush=True)
