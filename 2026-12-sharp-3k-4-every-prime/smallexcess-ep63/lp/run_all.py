"""Pass 1: certify every sorted size (r, a, b), r = 4..8, on the window [63R/4, 230R];
for sizes that fail, bisect the threshold N* = p*/R.  Output: one JSON line per size."""
import os
os.environ.setdefault('OPENBLAS_NUM_THREADS', '1'); os.environ.setdefault('OMP_NUM_THREADS', '1')
import sys, json, time
from multiprocessing import Pool
from fixlp import certify, phys_rows


def sizes(rs):
    for r in rs:
        R = r + 3
        for a in range(R, 3*R):
            for b in range(a, min(2*a, 3*R - 1) + 1):
                yield (r, a, b)


def job(sz):
    r, a, b = sz; R = r + 3; t0 = time.time()
    PR = phys_rows(r, a, b)
    o = certify(r, a, b, 63*R/4, 230*R, PR=PR)
    rec = dict(r=r, a=a, b=b, ok=o['ok'], t=o.get('t'), it=o.get('it'), minG=o.get('minG'),
               theta=o.get('theta'), status=o.get('status'))
    if not o['ok']:
        lo, hi = 63/4, 40.0
        if not certify(r, a, b, hi*R, 230*R, PR=PR)['ok']:
            rec['Nstar'] = '>40'
        else:
            while hi - lo > 0.01:
                mid = (lo + hi)/2
                if certify(r, a, b, mid*R, 230*R, PR=PR)['ok']: hi = mid
                else: lo = mid
            rec['Nstar'] = hi
    rec['sec'] = round(time.time() - t0, 1)
    return rec


if __name__ == '__main__':
    rs = [int(x) for x in sys.argv[1].split(',')]
    out = sys.argv[2]
    done = set()
    if os.path.exists(out):
        for line in open(out):
            d = json.loads(line); done.add((d['r'], d['a'], d['b']))
    todo = [s for s in sizes(rs) if s not in done]
    with Pool(4) as pool, open(out, 'a') as f:
        for rec in pool.imap_unordered(job, todo):
            f.write(json.dumps(rec) + '\n'); f.flush()
            print(rec['r'], rec['a'], rec['b'], rec['ok'], rec.get('t'), rec.get('Nstar', ''), rec['sec'], flush=True)
