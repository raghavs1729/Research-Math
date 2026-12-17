"""Referee coverage check for Theorem S2 (independent of check_bands.py).

For every integer R in [16, 2999] the cells (exact cert['cell'] of ok records) whose band [R1, R2] contains R must
cover Omega = {1 <= lam <= mu <= min(2 lam, 3)}.  Exact method: R-intervals with a constant active set; on each,
the breakpoint grid of the active cells PLUS the lines lam, mu in {1, 3}; every elementary rectangle whose
intersection with Omega has positive area must lie inside one active cell (closed rectangles, Omega convex with
nonempty interior => Omega is covered).  Extra: a direct test at integer pairs for R <= INT_MAX: every
(a, b) with R <= a <= b <= min(2a, 3R-1) has (a/R, b/R) in an active cell.
Usage: python3 coverage2.py [--int-max K] [--exclude FILE] files.jsonl ...
  --exclude: JSON list of [src, line] of records that failed verification (they are not used)."""
import sys, os, json
from gmpy2 import mpq
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from rcore import Q

RLO, RHI = 16, 2999
HALF_PLANES = [(-1, 0, -1), (1, -1, 0), (-2, 1, 0), (0, 1, 3)]   # a lam + b mu <= c


def clip(poly, a, b, c):
    out = []
    n = len(poly)
    for i in range(n):
        P, Qp = poly[i], poly[(i + 1) % n]
        fp = a * P[0] + b * P[1] - c
        fq = a * Qp[0] + b * Qp[1] - c
        if fp <= 0:
            out.append(P)
        if (fp < 0 < fq) or (fq < 0 < fp):
            t = fp / (fp - fq)
            out.append((P[0] + t * (Qp[0] - P[0]), P[1] + t * (Qp[1] - P[1])))
    return out


def area(P):
    if len(P) < 3:
        return mpq(0)
    s = mpq(0)
    for i in range(len(P)):
        x1, y1 = P[i]
        x2, y2 = P[(i + 1) % len(P)]
        s += x1 * y2 - x2 * y1
    return abs(s) / 2


def omega_area(l1, l2, m1, m2):
    P = [(l1, m1), (l2, m1), (l2, m2), (l1, m2)]
    for (a, b, c) in HALF_PLANES:
        P = clip(P, mpq(a), mpq(b), mpq(c))
        if not P:
            return mpq(0)
    return area(P)


def covers(cells):
    xs = sorted({mpq(1), mpq(3)} | {v for c in cells for v in (c[0], c[1]) if 1 <= v <= 3})
    ys = sorted({mpq(1), mpq(3)} | {v for c in cells for v in (c[2], c[3]) if 1 <= v <= 3})
    bad = []
    for la, lb in zip(xs, xs[1:]):
        for ma, mb in zip(ys, ys[1:]):
            if omega_area(la, lb, ma, mb) == 0:
                continue
            if not any(c[0] <= la and lb <= c[1] and c[2] <= ma and mb <= c[3] for c in cells):
                bad.append((la, lb, ma, mb))
    return bad


def int_cover(cells, R):
    miss = []
    for a in range(R, 3 * R):
        for b in range(a, min(2 * a, 3 * R - 1) + 1):
            L, M = mpq(a, R), mpq(b, R)
            if not any(c[0] <= L <= c[1] and c[2] <= M <= c[3] for c in cells):
                miss.append((a, b))
    return miss


def main(files, int_max=64, exclude=(), verified=None):
    recs = []
    nskip = 0
    for f in files:
        for ln, line in enumerate(open(f)):
            if not line.strip():
                continue
            r = json.loads(line)
            if not r.get('ok') or [os.path.basename(f), ln] in exclude:
                continue
            if verified is not None:
                import hashlib
                key = hashlib.sha256(json.dumps([r['cert'], r['band']], sort_keys=True).encode()).hexdigest()[:24] \
                    + ':four,obj,phys,pts'
                if key not in verified or not verified[key]['ok']:
                    nskip += 1
                    continue
            recs.append((tuple(Q(v) for v in r['cert']['cell']), (int(r['band'][0]), int(r['band'][1]))))
    print(f'{len(recs)} ok records used' + (f' (only referee-verified certificates; {nskip} ok records not verified -> not used)' if verified is not None else ''))
    cuts = sorted({RLO, RHI + 1} | {b[0] for _, b in recs if RLO <= b[0] <= RHI} | {b[1] + 1 for _, b in recs if RLO <= b[1] + 1 <= RHI + 1})
    unc = []
    for lo, hi in zip(cuts, cuts[1:]):
        act = [c for c, b in recs if b[0] <= lo and hi - 1 <= b[1]]
        bad = covers(act)
        if bad:
            unc.append((lo, hi - 1, len(bad), [tuple(str(v) for v in x) for x in bad[:6]]))
    nR = sum(h - l + 1 for l, h, _, _ in unc)
    print(f'R-intervals: {len(cuts) - 1}; intervals with uncovered parts of Omega: {len(unc)}; R values affected: {nR}')
    for u in unc[:60]:
        print('  R in [%d, %d]: %d uncovered elementary rectangles, e.g. %s' % u)
    # integer test
    imiss = {}
    for R in range(RLO, min(int_max, RHI) + 1):
        act = [c for c, b in recs if b[0] <= R <= b[1]]
        m = int_cover(act, R)
        if m:
            imiss[R] = (len(m), m[:5])
    print(f'integer-pair test R in [{RLO}, {min(int_max, RHI)}]: R with uncovered pairs: {len(imiss)}')
    for R, v in list(imiss.items())[:20]:
        print('  R=%d: %d uncovered pairs, e.g. %s' % (R, v[0], v[1]))
    ok = not unc and not imiss
    print('COVERAGE', 'PASS' if ok else 'FAIL')
    return ok, unc, imiss


if __name__ == '__main__':
    args = sys.argv[1:]
    int_max = 64
    exclude = []
    if '--int-max' in args:
        int_max = int(args[args.index('--int-max') + 1])
    if '--exclude' in args:
        exclude = json.load(open(args[args.index('--exclude') + 1]))
    verified = None
    if '--verified' in args:
        verified = json.load(open(args[args.index('--verified') + 1]))
    skip = {'--int-max', '--exclude', '--verified'}
    files = [a for i, a in enumerate(args) if not a.startswith('--') and (i == 0 or args[i - 1] not in skip)]
    main(files, int_max, exclude, verified)
