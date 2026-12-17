"""Full cover of {1 <= lam <= mu <= min(2 lam, 3)} by EXACTLY VERIFIED parametric cells (pipe.run)."""
import json, time, sys
from multiprocessing import Pool
import pipe2 as pipe
D0 = float(sys.argv[1]) if len(sys.argv) > 1 else 1/3000
TAG = sys.argv[2] if len(sys.argv) > 2 else 'main'
def eff(c):
    l1, l2, m1, m2 = c
    l2e = min(l2, m2); m1e = max(m1, l1); m2e = min(m2, 2*l2, 3.0); l1e = max(l1, m1e/2)
    if l1e > l2e - 1e-9 or m1e > m2e - 1e-9: return None   # empty or zero-area: covered by neighbours
    return (l1e, l2e, m1e, m2e)
def job(c):
    t0 = time.time(); e = eff(c)
    try: r = pipe.run(e, d0=D0)
    except Exception as ex: r = {'cell': e, 'ok': False, 'stage': 'exception ' + repr(ex)[:200]}
    r['grid_cell'] = c; r['time'] = time.time() - t0
    return r
def split(c):
    l1, l2, m1, m2 = c; lm, mm = (l1 + l2)/2, (m1 + m2)/2
    return [x for x in [(l1, lm, m1, mm), (lm, l2, m1, mm), (l1, lm, mm, m2), (lm, l2, mm, m2)] if eff(x) is not None]
if __name__ == '__main__':
    br = [1.0, 1.02, 1.05, 1.1, 1.2, 1.4, 1.6, 2.0, 2.5, 3.0]
    todo = [c for c in [(br[i], br[i+1], br[j], br[j+1]) for i in range(len(br)-1) for j in range(len(br)-1)] if eff(c) is not None]
    done, failed = [], []; out = f'pcover6_{TAG}.json'
    with Pool(4) as pool:
        rnd = 0
        while todo:
            rnd += 1; print(f'round {rnd}: {len(todo)} cells', flush=True); new = []
            for r in pool.imap_unordered(job, todo):
                c = r['grid_cell']
                print(c, r['ok'], r.get('stage', ''), None if r.get('t') is None else round(r['t'], 5), f"{r['time']:.0f}s", flush=True)
                if r['ok']: done.append(r)
                elif c[1] - c[0] < 0.0005: failed.append(r)
                else: new += split(c)
                json.dump({'d0': D0, 'done': done, 'failed': failed, 'todo': new}, open(out, 'w'), default=str)
            todo = new
    print('COVER DONE: cells', len(done), 'failed', len(failed), flush=True)
