"""Pass 2: for every sorted size (r, a, b), r in the given list: margin LP (certlp.certify2),
round to rationals, exact verification (../exact/verify.py).  One JSON line per size, with the
certificate (scaled theta' as exact fractions; theta_L = scl(R) * theta')."""
import os
os.environ.setdefault('OPENBLAS_NUM_THREADS', '1'); os.environ.setdefault('OMP_NUM_THREADS', '1')
import sys, json, time
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', 'exact'))
from multiprocessing import Pool
from certlp import certify2, to_rational, unscale
from fixlp import phys_rows
import verify as V

PARAMS = [dict(eta=1e-2, etaP=1e-2, iters=80), dict(eta=3e-3, etaP=3e-3, iters=200),
          dict(eta=1e-3, etaP=1e-3, iters=300)]


def sizes(rs):
    for r in rs:
        R = r + 3
        for a in range(R, 3*R):
            for b in range(a, min(2*a, 3*R - 1) + 1):
                yield (r, a, b)


def job(sz):
    r, a, b = sz; R = r + 3; t0 = time.time(); PR = phys_rows(r, a, b); tries = []
    for prm in PARAMS:
        o = certify2(r, a, b, 63*R/4, 230*R, PR=PR, **prm)
        tr = dict(prm=prm, lp_ok=o['ok'], t=o.get('t'), it=o.get('it'), minGm=o.get('minGm'))
        if o.get('theta') is not None and o['ok']:
            q = to_rational(o['theta']); tL = unscale(q, R)
            res = V.verify(r, a, b, tL)
            tr.update(exact=res['ok'], Z=res['Z'], O=res['O'], P=res['P'], F=res['F'],
                      FB=res['F_B'], FA=res['F_A'], O_vals=res['O_vals'], P_worst=res['P_worst'])
            tries.append(tr)
            if res['ok']:
                return dict(r=r, a=a, b=b, ok=True, theta=[str(x) for x in q], tries=tries,
                            sec=round(time.time() - t0, 1))
        else:
            tries.append(tr)
    return dict(r=r, a=a, b=b, ok=False, tries=tries, sec=round(time.time() - t0, 1))


if __name__ == '__main__':
    rs = [int(x) for x in sys.argv[1].split(',')]; out = sys.argv[2]
    done = set()
    if os.path.exists(out):
        for line in open(out):
            d = json.loads(line); done.add((d['r'], d['a'], d['b']))
    todo = [s for s in sizes(rs) if s not in done]
    with Pool(4) as pool, open(out, 'a') as f:
        for rec in pool.imap_unordered(job, todo, chunksize=1):
            f.write(json.dumps(rec) + '\n'); f.flush()
            tr = rec['tries'][-1]
            print(rec['r'], rec['a'], rec['b'], rec['ok'], len(rec['tries']), tr.get('t'),
                  (tr.get('FB') or {}).get('leaves'), (tr.get('FA') or {}).get('leaves'), rec['sec'], flush=True)
