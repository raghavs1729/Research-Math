"""Deep end-to-end integer test of banded records at small R (referee).
For every ok record whose band meets [16, RMAX]: for EVERY integer R in band /\ [16, RMAX], EVERY integer pair
(a, b) in the region with (a/R, b/R) in the cell (at most CAP pairs per R, random sample otherwise), the Lean
certificate theta_L(a, b, R) is built from the band certificate and checked:
  z0, zA, zB, zD >= 0;  hP by brute force over ALL natural triples of the pair's own hP set;
  objective < 0 at EVERY integer p in [max(ceil(63R/4), a+2b+r), 230R-1].
Usage: python3 deep_pts.py [--rmax 32] [--cap 60] files.jsonl ..."""
import sys, os, json, time, random
from gmpy2 import mpq
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from rcore import integerise
import s1_check
from s2_check import load_records, Cert, cell_pairs


def main(files, rmax, cap, seed=0):
    rng = random.Random(seed)
    recs = load_records(files)
    seen = set()
    tot_pairs = tot_tri = tot_p = 0
    bad = []
    t0 = time.time()
    for rec in recs:
        C = Cert(rec)
        key = (C.cell, C.band, json.dumps(rec['cert'], sort_keys=True))
        if key in seen:
            continue
        seen.add(key)
        R1, R2 = C.band
        if R1 > rmax:
            continue
        worstP = worstO = None
        for R in range(max(R1, 16), min(R2, rmax) + 1):
            pairs = cell_pairs(C, R)
            if len(pairs) > cap:
                pairs = rng.sample(pairs, cap)
            for (a, b) in pairs:
                T = C.theta_L(a, b, R)
                D, Ti = integerise(T)
                if not all(T[k] >= 0 for k in ('z0', 'zA', 'zB', 'zD')):
                    bad.append((rec['_src'], R, a, b, 'sign'))
                w, arg, cnt = s1_check.phys_bruteforce(Ti, a, b, R)
                o, parg, rg = s1_check.objective_check(Ti, a, b, R, ends_only=False)
                tot_pairs += 1
                tot_tri += cnt
                tot_p += rg[1] - rg[0] + 1
                pw = mpq(w, D * R * R)
                ow = mpq(o, D * R ** 4)
                if pw > 0:
                    bad.append((rec['_src'], R, a, b, 'phys', float(pw), arg))
                if ow >= 0:
                    bad.append((rec['_src'], R, a, b, 'obj', float(ow), parg))
                if worstP is None or pw > worstP[0]:
                    worstP = (pw, R, a, b)
                if worstO is None or ow > worstO[0]:
                    worstO = (ow, R, a, b)
        if worstP:
            print(f"{rec['_src'][0]}:{rec['_src'][1]} cell {[str(v) for v in C.cell]} band {list(C.band)}: "
                  f"worst (phys-bound)/R^2 = {float(worstP[0]):.3e} at R,a,b={worstP[1:]}, "
                  f"worst obj/R^4 = {float(worstO[0]):.3e} at {worstO[1:]}  [{time.time()-t0:.0f}s]", flush=True)
    print(f'DEEP: pairs {tot_pairs}, triples {tot_tri}, p-values {tot_p}, violations {len(bad)}', flush=True)
    for b in bad[:20]:
        print('  VIOLATION', b)
    print('DEEP', 'PASS' if not bad else 'FAIL')


if __name__ == '__main__':
    args = sys.argv[1:]
    rmax, cap = 32, 60
    if '--rmax' in args:
        rmax = int(args[args.index('--rmax') + 1])
    if '--cap' in args:
        cap = int(args[args.index('--cap') + 1])
    skip = {'--rmax', '--cap'}
    files = [a for i, a in enumerate(args) if not a.startswith('--') and (i == 0 or args[i - 1] not in skip)]
    main(files, rmax, cap)
