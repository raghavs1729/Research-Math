"""Float LP thresholds N* = p*/R (smallest N with a certificate on [N R, 230 R]) at sample sizes,
to show the margin below 63/4.  Uses certlp.certify2 with small margins."""
import os
os.environ.setdefault('OPENBLAS_NUM_THREADS', '1')
import sys, json
from multiprocessing import Pool
from certlp import certify2
from fixlp import phys_rows


def nstar(sz):
    r, a, b = sz; R = r + 3; PR = phys_rows(r, a, b)
    ok = lambda N: certify2(r, a, b, N*R, 230*R, eta=1e-4, etaP=1e-4, iters=200, PR=PR)['ok']
    lo, hi = 1.0, 63/4
    if not ok(hi): return dict(r=r, a=a, b=b, Nstar='>15.75')
    while hi - lo > 0.02:
        mid = (lo + hi)/2
        if ok(mid): hi = mid
        else: lo = mid
    return dict(r=r, a=a, b=b, Nstar=round(hi, 3), pstar=round(hi*R, 1))


if __name__ == '__main__':
    S = []
    for r in range(4, 9):
        R = r + 3
        S += [(r, R, R), (r, R, R + 1), (r, 2*R, 2*R)]
    with Pool(4) as pool:
        for d in pool.imap(nstar, S):
            print(json.dumps(d), flush=True)
