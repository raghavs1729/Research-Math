"""Group cover of all size pairs of one R by rectangles [a1,a2]x[b1,b2] (quadtree split on failure).
Region: R <= a <= b <= min(2a, 3R-1).  Output results/G{R}.json."""
import sys, json, time, os
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from ptcert import *

def inreg(a, b, R): return R <= a <= b <= min(2*a, 3*R - 1)
def st(x): return f'{x.numerator}/{x.denominator}'

def run(R, k0=None, verbose=True):
    os.makedirs('results', exist_ok=True); t0 = time.time()
    k0 = k0 or max(2, R//2)
    certs, fails = [], []
    def rec(a1, a2, b1, b2, depth=0):
        pts = [(a, b) for a in range(a1, a2 + 1) for b in range(b1, b2 + 1) if inreg(a, b, R)]
        if not pts: return
        ok, q, rep, t = certify_group(pts, R)
        if ok:
            certs.append({'box': (a1, a2, b1, b2), 'pts': pts, 'q': q, 't': t})
            if verbose: print(f'R={R} cert #{len(certs)} box a[{a1},{a2}] b[{b1},{b2}] npts={len(pts)} t={t:.3g} [{time.time()-t0:.0f}s]', flush=True)
            return
        if len(pts) == 1:
            fails.append((pts[0], str({k: v for k, v in (rep or {}).items() if k != 'F'})[:300]))
            if verbose: print(f'R={R} FAIL point {pts[0]} {str(rep)[:300]}', flush=True)
            return
        if a2 - a1 >= b2 - b1: m = (a1 + a2)//2; rec(a1, m, b1, b2, depth + 1); rec(m + 1, a2, b1, b2, depth + 1)
        else: m = (b1 + b2)//2; rec(a1, a2, b1, m, depth + 1); rec(a1, a2, m + 1, b2, depth + 1)
    for a1 in range(R, 3*R, k0):
        for b1 in range(R, 3*R, k0):
            rec(a1, min(a1 + k0 - 1, 3*R - 1), b1, min(b1 + k0 - 1, 3*R - 1))
    npairs = sum(1 for a in range(R, 3*R) for b in range(a, min(2*a, 3*R - 1) + 1))
    covered = sum(len(c['pts']) for c in certs)
    out = {'R': R, 'npairs': npairs, 'covered': covered, 'ncerts': len(certs), 'fails': fails,
           'certs': [{'box': c['box'], 'pts': c['pts'], 'q': {k: st(v) for k, v in c['q'].items()}} for c in certs],
           'seconds': time.time() - t0}
    json.dump(out, open(f'results/G{R}.json', 'w'))
    print(f'R={R}: {npairs} pairs, covered {covered}, {len(certs)} certificates, {len(fails)} failures, {time.time()-t0:.0f}s', flush=True)

if __name__ == '__main__':
    for R in map(int, sys.argv[1:]): run(R)
