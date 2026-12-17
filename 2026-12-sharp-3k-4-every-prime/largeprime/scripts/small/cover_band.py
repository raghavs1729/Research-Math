import os as _os
ROOT = _os.path.normpath(_os.path.join(_os.path.dirname(_os.path.abspath(__file__)), '../..'))  # the folder largeprime/
"""Adaptive cover of {(lam, mu, R): (lam, mu) in Omega, R1 <= R <= R2} by banded cells (band.run_band).
Work items (cell, R1, R2); on failure split the R-band geometrically while R2/R1 >= BAND_RATIO, else split the cell.
Usage: python3 cover_band.py OUT.jsonl R1 R2 cell_index[,cell_index...]   (cells of cover/cells.json, cert boxes)
Each line of OUT.jsonl: {'cell', 'band', 'ok', 'cert' | 'stage'}."""
import sys, json, time, os
from fractions import Fraction as Fr
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import band, signal
class _TO(Exception): pass
def _alarm(signum, frame): raise _TO()
signal.signal(signal.SIGALRM, _alarm)
ITEM_LIMIT = 900
BAND_RATIO = 1.3
MIN_W = 0.0012

def main(out, R1, R2, idxs):
    D = json.load(open((ROOT + '/cover/cells.json')))
    queue = [(tuple(float(Fr(x)) for x in D['cells'][i]['cert']['cell']), R1, R2) for i in idxs]
    t0 = time.time()
    done = set(); failed = set()
    if os.path.exists(out):
        for line in open(out):
            r = json.loads(line)
            (done if r['ok'] else failed).add((tuple(r['cell']), tuple(r['band'])))
    with open(out, 'a') as f:
        while queue:
            cell, a, b = queue.pop()
            if (tuple(cell), (a, b)) in done:
                print(f'skip (already certified) cell {cell} band [{a},{b}]', flush=True); continue
            if (tuple(cell), (a, b)) in failed:
                r = {'ok': False}
            else:
                print(f"[{time.time()-t0:.0f}s] start cell {cell} band [{a},{b}]", flush=True)
                t1 = time.time()
                signal.alarm(ITEM_LIMIT)
                try: r = band.run_band(cell, a, b)
                except _TO: r = {'ok': False, 'stage': 'timeout'}
                except Exception as ex: r = {'ok': False, 'stage': 'exception ' + repr(ex)[:200]}
                finally: signal.alarm(0)
                rec = {'cell': cell, 'band': [a, b], 'ok': r['ok'], 'secs': round(time.time() - t1)}
                if r['ok']: rec['cert'] = r['cert']; rec['t'] = r['t']
                else: rec['stage'] = r.get('stage'); rec['t'] = r.get('t')
                f.write(json.dumps(rec, default=str) + '\n'); f.flush()
                print(f"[{time.time()-t0:.0f}s] cell {cell} band [{a},{b}] ok={r['ok']} t={rec.get('t')} stage={rec.get('stage')} ({rec['secs']}s)", flush=True)
            if r['ok']: continue
            l1, l2, m1, m2 = cell
            if b/a >= BAND_RATIO and b - a >= 2:
                m = int(round((a*b)**0.5)); queue += [(cell, m + 1, b), (cell, a, m)]
            elif b > a and (a < 64 or max(l2 - l1, m2 - m1) <= 0.0025):
                m = (a + b)//2; queue += [(cell, m + 1, b), (cell, a, m)]
            elif max(l2 - l1, m2 - m1) > MIN_W:
                if l2 - l1 >= m2 - m1: h = (l1 + l2)/2; parts = [(l1, h, m1, m2), (h, l2, m1, m2)]
                else: h = (m1 + m2)/2; parts = [(l1, l2, m1, h), (l1, l2, h, m2)]
                for c in parts:
                    if not (c[3] < c[0] or c[2] > 2*c[1] or c[2] > 3): queue.append((c, a, b))   # meets Omega
            else:
                print(f'GIVE UP cell {cell} band [{a},{b}]', flush=True)

if __name__ == '__main__':
    main(sys.argv[1], int(sys.argv[2]), int(sys.argv[3]), [int(x) for x in sys.argv[4].split(',')])
