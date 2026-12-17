import sys, json
from multiprocessing import Pool
from exch2 import certify
pts = []
for lam in [1.0, 1.01, 1.03, 1.06, 1.1, 1.2, 1.35, 1.5, 1.75, 2.0, 2.5, 2.9]:
    for f in [1.0, 1.003, 1.01, 1.03, 1.1, 1.3, 1.6, 2.0]:
        mu = round(lam*f, 5)
        if mu <= min(2*lam, 3.0) + 1e-9: pts.append((lam, mu))
def job(p):
    ok, y, it = certify(p[0], p[1], 15.75)
    return p, ok, it
if __name__ == '__main__':
    res = []
    with Pool(4) as pool:
        for r in pool.imap_unordered(job, pts):
            print(*r, flush=True); res.append(r)
    json.dump([[list(p), ok, it] for p, ok, it in res], open('regionscan.json', 'w'))
    print('ALL CERTIFIED' if all(ok for _, ok, _ in res) else 'SOME FAILED', flush=True)
