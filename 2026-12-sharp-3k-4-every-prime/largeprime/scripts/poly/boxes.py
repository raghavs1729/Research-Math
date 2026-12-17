import sys
sys.path.insert(0, '.')
from cert import build, bern_2d
from fractions import Fraction as F

def certify_tree(co, x0, x1, z0, z1, d=0, maxdepth=12):
    B = bern_2d(co, x0, x1, z0, z1)
    m = min(min(r) for r in B)
    if m >= 0:
        return ('leaf', x0, x1, z0, z1, B)
    xm = (x0+x1)/2; zm = (z0+z1)/2
    ch = []
    for (a, b) in ((x0, xm), (xm, x1)):
        for (c, e) in ((z0, zm), (zm, z1)):
            ch.append(certify_tree(co, a, b, c, e, d+1))
    return ('node', x0, x1, z0, z1, ch)

def leaves(t):
    if t[0] == 'leaf': return [t]
    return [l for c in t[5] for l in leaves(c)]

Pc, co = build(F(1,50))
t = certify_tree(co, F(0), F(1), F(0), F(1))
ls = leaves(t)
print(len(ls))
for l in ls:
    print(l[1], l[2], l[3], l[4], float(min(min(r) for r in l[5])))
