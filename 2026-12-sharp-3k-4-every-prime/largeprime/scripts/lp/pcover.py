"""Adaptive cover of the region {1 <= lam <= 3, 0 <= v = mu - lam <= min(lam, 3 - lam)} by cells with
affine-in-(lam, mu) certificates (param4.run).  Failing cells are split in four."""
import json, time, sys
from multiprocessing import Pool
import param4

def inside(c):
    l1, l2, v1, v2 = c
    # cell intersects region iff some lam in [l1,l2] has v1 <= min(lam, 3-lam)
    return v1 <= max(min(l, 3 - l) for l in (l1, l2, min(max(1.5, l1), l2)))
def job(c):
    t0 = time.time()
    try:
        ok, C = param4.run(*c, 1, verbose=False)
    except Exception as e:
        ok, C = False, None
    return c, bool(ok), time.time() - t0, (C.tolist() if ok else None)
def split(c):
    l1, l2, v1, v2 = c; lm, vm = (l1 + l2)/2, (v1 + v2)/2
    return [x for x in [(l1, lm, v1, vm), (lm, l2, v1, vm), (l1, lm, vm, v2), (lm, l2, vm, v2)] if inside(x)]
if __name__ == '__main__':
    todo = [c for c in [(l1, l2, v1, v2) for (l1, l2) in [(1.0, 1.15), (1.15, 1.5), (1.5, 2.25), (2.25, 3.0)]
                        for (v1, v2) in [(0.0, 0.15), (0.15, 0.5), (0.5, 1.5)]] if inside(c)]
    done, failed = [], []
    with Pool(3) as pool:
        while todo:
            res = pool.map(job, todo); todo = []
            for c, ok, dt, C in res:
                print(c, ok, f'{dt:.0f}s', flush=True)
                if ok: done.append((c, C))
                elif c[1] - c[0] < 0.01: failed.append(c)
                else: todo += split(c)
            json.dump({'done': done, 'failed': failed, 'todo': todo}, open('pcover.json', 'w'))
    print('COVER DONE: cells', len(done), 'failed', failed, flush=True)
