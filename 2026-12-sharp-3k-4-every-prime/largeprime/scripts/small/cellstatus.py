import os as _os
ROOT = _os.path.normpath(_os.path.join(_os.path.dirname(_os.path.abspath(__file__)), '../..'))  # the folder largeprime/
import json, sys
from fractions import Fraction as Fr
sys.path.insert(0, '.')
from check_bands import omega_poly
D = json.load(open((ROOT + '/cover/cells.json')))
recs = [json.loads(l) for f in sys.argv[2:] for l in open(f)]
recs = [r for r in recs if r['ok']]
def covered(ci):
    c0 = [Fr(x) for x in D['cells'][ci]['cert']['cell']]
    sub = [([Fr(x) for x in r['cert']['cell']], r['band']) for r in recs]
    sub = [(c, b) for c, b in sub if c0[0] <= c[0] and c[1] <= c0[1] and c0[2] <= c[2] and c[3] <= c0[3]]
    cuts = sorted({16, 3000} | {b[0] for _, b in sub} | {b[1] + 1 for _, b in sub})
    for lo, hi in zip(cuts, cuts[1:]):
        if lo > 2999: continue
        act = [c for c, b in sub if b[0] <= lo and hi - 1 <= b[1]]
        xs = sorted({c0[0], c0[1]} | {c[0] for c in act} | {c[1] for c in act}); ys = sorted({c0[2], c0[3]} | {c[2] for c in act} | {c[3] for c in act})
        for i in range(len(xs) - 1):
            for j in range(len(ys) - 1):
                if xs[i] < c0[0] or xs[i+1] > c0[1] or ys[j] < c0[2] or ys[j+1] > c0[3]: continue
                poly = omega_poly(xs[i], xs[i+1], ys[j], ys[j+1])
                if poly and not any(all(c[0] <= P[0] <= c[1] and c[2] <= P[1] <= c[3] for P in poly) for c in act):
                    return False, (lo, hi - 1)
    return True, None
for ci in map(int, sys.argv[1].split(',')):
    print(ci, D['cells'][ci]['cert']['cell'], covered(ci))
