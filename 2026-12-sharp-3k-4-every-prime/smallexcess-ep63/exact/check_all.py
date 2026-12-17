"""Re-check every certificate of a certificate file with verify.py (exact).  Usage:
python3 check_all.py ../results/certs.jsonl"""
import os, sys, json, time
from fractions import Fraction as Fr
from multiprocessing import Pool
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import verify as V
SCL = lambda R: [R, R, R, R*R, R*R, R*R, R*R, R*R, R*R, R*R, 1, 1, 1, 1, 1, 1, R]


def job(line):
    d = json.loads(line); r, a, b = d['r'], d['a'], d['b']; R = r + 3
    t = [Fr(x)*s for x, s in zip(d['theta'], SCL(R))]
    res = V.verify(r, a, b, t)
    return (r, a, b, res['ok'], res['Z'], res['O'], res['P'], res['F'],
            res['F_B'].get('leaves', 0) + res['F_A'].get('leaves', 0),
            res['F_B'].get('boxes', 0) + res['F_A'].get('boxes', 0))


if __name__ == '__main__':
    lines = [l for l in open(sys.argv[1]) if l.strip()]
    t0 = time.time(); bad = 0; per = {}; leaves = boxes = 0
    with Pool(4) as pool:
        for (r, a, b, ok, Z, O, P, F, lv, bx) in pool.imap_unordered(job, lines):
            per.setdefault(r, [0, 0]); per[r][0] += 1; per[r][1] += ok
            leaves += lv; boxes += bx
            if not ok: bad += 1; print('FAIL', r, a, b, Z, O, P, F)
    for r in sorted(per): print(f'r={r}: {per[r][1]}/{per[r][0]} certified')
    print(f'total {sum(v[1] for v in per.values())}/{len(lines)}; Bernstein leaves {leaves}, boxes {boxes}; {time.time()-t0:.0f}s')
    sys.exit(1 if bad else 0)
