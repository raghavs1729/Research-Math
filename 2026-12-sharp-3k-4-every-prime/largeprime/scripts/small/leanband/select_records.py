"""Records for Lean: the ok records of ../bands/*.jsonl, deduplicated as in ../check_bands.py, minus the records that
coverage of Omega for every R in [16, 2999] does not need (greedy removal, narrowest band and smallest cell first;
each removal is kept only if the exact coverage check of ../check_bands.py still passes).
Writes records.json (the list the Lean files B{k}.lean are generated from, in this order)."""
import sys, os, json, glob
from fractions import Fraction as Fr
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.dirname(HERE))
from check_bands import covers, RLO, RHI

def load():
    recs = [json.loads(l) for f in sorted(glob.glob(os.path.join(HERE, '..', 'bands', '*.jsonl'))) for l in open(f)]
    seen = {}
    for r in recs:
        if r['ok']: seen[(tuple(r['cert']['cell']), tuple(r['band']))] = r
    return list(seen.values())

def intervals(recs):
    cuts = sorted({RLO, RHI + 1} | {r['band'][0] for r in recs} | {r['band'][1] + 1 for r in recs})
    return [(lo, hi - 1) for lo, hi in zip(cuts, cuts[1:]) if hi > RLO and lo <= RHI]

def covered(recs, lo, hi):
    act = [[Fr(x) for x in r['cert']['cell']] for r in recs if r['band'][0] <= lo and hi <= r['band'][1]]
    return bool(act) and covers(act)[0]

def all_covered(recs, only=None):
    for lo, hi in intervals(recs):
        if only and (hi < only[0] or lo > only[1]): continue
        if not covered(recs, lo, hi): return False
    return True

if __name__ == '__main__':
    recs = load(); print(len(recs), 'records')
    assert all_covered(recs)
    def key(r):
        c = [Fr(x) for x in r['cert']['cell']]
        return (r['band'][1] - r['band'][0], (c[1] - c[0])*(c[3] - c[2]))
    keep = list(recs)
    for r in sorted(recs, key=key):
        trial = [q for q in keep if q is not r]
        if all_covered(trial, only=r['band']): keep = trial
    assert all_covered(keep)
    keep.sort(key=lambda r: (r['band'][0], r['band'][1], [Fr(x) for x in r['cert']['cell']]))
    print(len(keep), 'records kept')
    out = [dict(cell=r['cert']['cell'], band=r['band'], cert=r['cert']) for r in keep]
    json.dump(out, open(os.path.join(HERE, 'records.json'), 'w'), indent=0)
