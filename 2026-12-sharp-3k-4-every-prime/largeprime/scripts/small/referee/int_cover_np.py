"""Exact integer-pair coverage test for Theorem S2 (referee): for a set of R values, every integer pair
R <= a <= b <= min(2a, 3R-1) must have (a/R, b/R) in the cell of some referee-verified record whose band contains R.
Cell membership is exact: l1 <= a/R <= l2  <=>  ceil(l1 R) <= a <= floor(l2 R) (integer arithmetic on the rationals).
R values: all of [16, RALL], every band endpoint R1-1, R1, R2, R2+1 (within [16, 2999]), and NRAND random R.
Usage: python3 int_cover_np.py --verified out/S2_cache.json [--rall 200] [--nrand 60] files.jsonl ..."""
import sys, os, json, random, hashlib
import numpy as np
from gmpy2 import mpq
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from rcore import Q


def ceil_q(x, R):
    v = x * R
    return int(-((-v.numerator) // v.denominator))


def floor_q(x, R):
    v = x * R
    return int(v.numerator // v.denominator)


def main(files, verified, rall=200, nrand=60, seed=1):
    recs = []
    for f in files:
        for line in open(f):
            if not line.strip():
                continue
            r = json.loads(line)
            if not r.get('ok'):
                continue
            key = hashlib.sha256(json.dumps([r['cert'], r['band']], sort_keys=True).encode()).hexdigest()[:24] + ':four,obj,phys,pts'
            if key not in verified or not verified[key]['ok']:
                continue
            recs.append((tuple(Q(v) for v in r['cert']['cell']), (int(r['band'][0]), int(r['band'][1]))))
    Rs = set(range(16, rall + 1))
    for _, (a, b) in recs:
        Rs |= {a - 1, a, b, b + 1}
    rng = random.Random(seed)
    Rs |= {rng.randint(16, 2999) for _ in range(nrand)}
    Rs = sorted(R for R in Rs if 16 <= R <= 2999)
    bad = {}
    for R in Rs:
        A0 = R
        n = 2 * R   # a in [R, 3R-1], b in [R, 3R-1]
        cov = np.zeros((n, n), dtype=bool)
        for (l1, l2, m1, m2), (b1, b2) in recs:
            if not (b1 <= R <= b2):
                continue
            alo, ahi = max(ceil_q(l1, R), R), min(floor_q(l2, R), 3 * R - 1)
            blo, bhi = max(ceil_q(m1, R), R), min(floor_q(m2, R), 3 * R - 1)
            if alo <= ahi and blo <= bhi:
                cov[alo - A0:ahi - A0 + 1, blo - A0:bhi - A0 + 1] = True
        a = np.arange(R, 3 * R)[:, None]
        b = np.arange(R, 3 * R)[None, :]
        need = (a <= b) & (b <= np.minimum(2 * a, 3 * R - 1))
        miss = need & ~cov
        if miss.any():
            ii, jj = np.nonzero(miss)
            bad[R] = (int(miss.sum()), [(int(i + A0), int(j + A0)) for i, j in list(zip(ii, jj))[:5]])
    print(f'{len(recs)} verified records; tested {len(Rs)} values of R (all of [16,{rall}], band endpoints +-1, '
          f'{nrand} random); R with uncovered integer pairs: {len(bad)}')
    for R, v in list(bad.items())[:20]:
        print('  R=%d: %d uncovered pairs, e.g. %s' % (R, v[0], v[1]))
    print('INT-COVER', 'PASS' if not bad else 'FAIL')


if __name__ == '__main__':
    args = sys.argv[1:]
    verified = json.load(open(args[args.index('--verified') + 1]))
    rall = int(args[args.index('--rall') + 1]) if '--rall' in args else 200
    nrand = int(args[args.index('--nrand') + 1]) if '--nrand' in args else 60
    skip = {'--verified', '--rall', '--nrand'}
    files = [a for i, a in enumerate(args) if not a.startswith('--') and (i == 0 or args[i - 1] not in skip)]
    main(files, verified, rall, nrand)
