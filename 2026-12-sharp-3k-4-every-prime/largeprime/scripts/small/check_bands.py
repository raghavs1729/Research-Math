import os as _os
ROOT = _os.path.normpath(_os.path.join(_os.path.dirname(_os.path.abspath(__file__)), '../..'))  # the folder largeprime/
"""Re-verify banded cells and their coverage.
  python3 check_bands.py bands/*.jsonl
(1) every ok record is re-checked from its exact export: fastF.check_F_fast (rho = 1 - 3/R2), band.check_P_b (offset 3/R1,
    alpha/R, beta/R >= 1/R2, alpha-cut), vpc2.check_O on delta in [1/R2, 1/R1]; generous Bernstein limits.
(2) coverage: for every R in [RLO, RHI] the cells of the records whose band contains R cover
    Omega = {1 <= lam <= mu <= min(2 lam, 3)} (exact: grid of all cell breakpoints, each elementary rectangle meeting
    Omega lies in an active cell)."""
import sys, json, time, os
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from fractions import Fraction as Fr
import band, vpc2
vpc2.certify_box = band._cb0                      # original limits for the final check
sys.path.insert(0, (ROOT + '/scripts/cover/exact'))
from final_check import clip
RLO, RHI = 16, 2999

def omega_poly(a1, a2, b1, b2):
    poly = [(a1, b1), (a2, b1), (a2, b2), (a1, b2)]
    for (a, b, c) in ((1, 0, -1), (-1, 1, 0), (2, -1, 0), (0, -1, 3)):
        poly = clip(poly, Fr(a), Fr(b), Fr(c))
        if not poly: return []
    return poly

def recheck(rec):
    C = vpc2.Cert.from_export(rec['cert']); R1, R2 = rec['band']
    C.rho = 1 - 3*Fr(1, R2)
    F = band.fastF.check_F_fast(C); P = band.check_P_b(C, Fr(1, R1), Fr(1, R2)); O = vpc2.check_O(C, Fr(1, R1), Fr(1, R2))
    return bool(F.get('F_ok') and P.get('P_ok') and O.get('O_ok')), C.cell

def covers(cells):
    # breakpoints include the bounding box [1, 3] x [1, 3] of Omega, so every part of Omega is examined
    # (an earlier version omitted lam = 3 and tested xs[-1] < 3/2; found by the referee)
    xs = sorted({Fr(1), Fr(3)} | {c[0] for c in cells} | {c[1] for c in cells})
    ys = sorted({Fr(1), Fr(3)} | {c[2] for c in cells} | {c[3] for c in cells})
    for i in range(len(xs) - 1):
        for j in range(len(ys) - 1):
            poly = omega_poly(xs[i], xs[i+1], ys[j], ys[j+1])
            if not poly: continue
            if not any(all(c[0] <= P[0] <= c[1] and c[2] <= P[1] <= c[3] for P in poly) for c in cells):
                return False, (xs[i], xs[i+1], ys[j], ys[j+1])
    return True, None

def main(files, do_recheck=True):
    recs = [json.loads(l) for f in files for l in open(f)]
    recs = [r for r in recs if r['ok']]
    # deduplicate identical (cell, band)
    seen = {}; 
    for r in recs: seen[(tuple(r['cert']['cell']), tuple(r['band']))] = r
    recs = list(seen.values()); t0 = time.time(); good = []
    for k, r in enumerate(recs):
        if do_recheck:
            ok, cell = recheck(r)
            if not ok: print('RECHECK FAIL', r['cell'], r['band'], flush=True); continue
        good.append(([Fr(x) for x in r['cert']['cell']], r['band']))
        if k % 25 == 0: print(f'  rechecked {k+1}/{len(recs)} [{time.time()-t0:.0f}s]', flush=True)
    # coverage, R-interval by R-interval
    cuts = sorted({RLO, RHI + 1} | {b[0] for _, b in good} | {b[1] + 1 for _, b in good})
    bad = []
    for lo, hi in zip(cuts, cuts[1:]):
        if hi <= RLO or lo > RHI: continue
        act = [c for c, b in good if b[0] <= lo and hi - 1 <= b[1]]
        ok, why = covers(act) if act else (False, 'none')
        if not ok: bad.append((lo, hi - 1, str(why)))
    print(f'{len(recs)} records, {len(good)} rechecked ok; R-intervals {len(cuts)-1}; uncovered intervals: {len(bad)} ({time.time()-t0:.0f}s)')
    for b in bad[:20]: print('  UNCOVERED R in', b)
    print('PASS' if not bad and len(good) == len(recs) else 'FAIL')

if __name__ == '__main__':
    args = [a for a in sys.argv[1:] if not a.startswith('--')]
    main(args, do_recheck='--no-recheck' not in sys.argv)
