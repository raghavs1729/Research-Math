"""Adaptive cover of {1 <= lam <= mu <= min(2 lam, 3)} by constant-coefficient cells (cc.certify_cell).
Failing cells are split in four.  Results streamed to ccover.json."""
import json, time, sys
import numpy as np
from multiprocessing import Pool
from cc import certify_cell

D0 = float(sys.argv[1]) if len(sys.argv) > 1 else 1/3000
def eff(c):
    """bounding box of cell /\ region, or None"""
    l1, l2, m1, m2 = c
    l2e = min(l2, m2); m1e = max(m1, l1)
    m2e = min(m2, 2*l2, 3.0); l1e = max(l1, m1e/2)
    if l1e > l2e + 1e-12 or m1e > m2e + 1e-12: return None
    return (l1e, l2e, m1e, m2e)
def job(c):
    t0 = time.time(); e = eff(c)
    if e is None: return c, True, None, 0.0, None
    try: ok, y, m = certify_cell(e, d0=D0)
    except Exception as ex: ok, y, m = False, None, None
    return c, bool(ok), m, time.time() - t0, (y.tolist() if ok and y is not None else None)
def split(c):
    l1, l2, m1, m2 = c; lm, mm = (l1 + l2)/2, (m1 + m2)/2
    return [x for x in [(l1, lm, m1, mm), (lm, l2, m1, mm), (l1, lm, mm, m2), (lm, l2, mm, m2)] if eff(x) is not None]
if __name__ == '__main__':
    br = [1.0, 1.01, 1.03, 1.1, 1.2, 1.4, 1.6, 2.0, 2.5, 3.0]
    todo = [c for c in [(br[i], br[i+1], br[j], br[j+1]) for i in range(len(br)-1) for j in range(len(br)-1)] if eff(c) is not None]
    done, failed = [], []
    out = f'ccover_{D0:.6f}.json'
    with Pool(3) as pool:
        rnd = 0
        while todo:
            rnd += 1; print(f'round {rnd}: {len(todo)} cells', flush=True); new = []
            for c, ok, m, dt, y in pool.imap_unordered(job, todo):
                print(c, ok, None if m is None else round(m, 4), f'{dt:.0f}s', flush=True)
                if ok: done.append({'cell': c, 'eff': eff(c), 'margin': m, 'y': y})
                elif c[1] - c[0] < 0.0005: failed.append(c)
                else: new += split(c)
                json.dump({'d0': D0, 'done': done, 'failed': failed, 'todo': new}, open(out, 'w'))
            todo = new
    print('COVER DONE: cells', len(done), 'failed', failed, flush=True)
