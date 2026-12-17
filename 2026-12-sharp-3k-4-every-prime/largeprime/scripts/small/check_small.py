"""Re-verify the stored small-R certificates (results/G{R}.json) from their exact rationals:
for every certificate: signs, physical max over the union point set (exact, integer enumeration in closed form),
objective at p_lo and p_hi for every covered pair, Fourier side by fastF.check_F_fast on the largest domain of the group;
and coverage: every pair R <= a <= b <= min(2a, 3R-1) is covered.  Usage: python3 check_small.py R [R ...]"""
import sys, json, time, os
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from fractions import Fraction as Fr
from ptcert import verify_group

def check(R):
    d = json.load(open(f'results/G{R}.json')); t0 = time.time()
    allpairs = {(a, b) for a in range(R, 3*R) for b in range(a, min(2*a, 3*R - 1) + 1)}
    cov = set(); bad = []
    for i, c in enumerate(d['certs']):
        q = {k: Fr(v) for k, v in c['q'].items()}; pts = [tuple(p) for p in c['pts']]
        rep = verify_group(q, pts, R)
        if not rep['ok']: bad.append((i, {k: str(v)[:120] for k, v in rep.items() if k != 'F'}))
        else: cov |= set(pts)
    missing = sorted(allpairs - cov)
    ok = not bad and not missing
    print(f'R={R}: {len(d["certs"])} certificates, {len(allpairs)} pairs, uncovered {len(missing)}, bad {len(bad)} -> {"PASS" if ok else "FAIL"} ({time.time()-t0:.0f}s)', flush=True)
    if bad: print('  bad:', bad[:3])
    if missing: print('  missing:', missing[:10])
    return ok

if __name__ == '__main__':
    res = [check(int(R)) for R in sys.argv[1:]]
    print('ALL PASS' if all(res) else 'SOME FAIL')
