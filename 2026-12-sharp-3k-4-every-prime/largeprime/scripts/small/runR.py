"""All size pairs (a, b) of one R: R <= a <= b <= min(2a, 3R-1).  Points are processed from the largest Fourier
domain down; a certificate whose Fourier side is verified on D(a0/R, b0/R) covers (a, b) with a <= a0, b <= b0 once
the exact physical and objective checks pass at (a, b).  Output: results/R{R}.json (exact rationals as strings)."""
import sys, json, time, os
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from ptcert import *

def pairs(R):
    return [(a, b) for a in range(R, 3*R) for b in range(a, min(2*a, 3*R - 1) + 1)]

def st(x): return f'{x.numerator}/{x.denominator}'

def run(R, verbose=True):
    os.makedirs('results', exist_ok=True)
    pts = sorted(pairs(R), key=lambda ab: (-ab[1], -ab[0]))
    certs = []          # dicts: q, a0, b0, covers
    t0 = time.time(); fails = []
    for (a, b) in pts:
        done = False
        for c in certs:
            if a <= c['a0'] and b <= c['b0']:
                rep = verify_point(c['q'], a, b, R, fourier=False)
                if rep['ok']: c['covers'].append((a, b)); done = True; break
        if done: continue
        ok, q, rep, t = certify_point(a, b, R)
        if ok:
            certs.append({'q': q, 'a0': a, 'b0': b, 'covers': [(a, b)], 't': t})
            if verbose: print(f'R={R} new cert #{len(certs)} at (a,b)=({a},{b}) t={t:.3g} [{time.time()-t0:.0f}s]', flush=True)
        else:
            fails.append((a, b, {k: str(v)[:200] for k, v in (rep or {}).items() if k != 'F'}))
            if verbose: print(f'R={R} FAIL at (a,b)=({a},{b}) t={t} {str(rep)[:300]}', flush=True)
    out = {'R': R, 'npairs': len(pts), 'ncerts': len(certs), 'fails': fails,
           'certs': [{'a0': c['a0'], 'b0': c['b0'], 'covers': c['covers'], 'q': {k: st(v) for k, v in c['q'].items()}} for c in certs],
           'seconds': time.time() - t0}
    json.dump(out, open(f'results/R{R}.json', 'w'))
    print(f'R={R}: {len(pts)} pairs, {len(certs)} certificates, {len(fails)} failures, {time.time()-t0:.0f}s', flush=True)
    return out

if __name__ == '__main__':
    for R in map(int, sys.argv[1:]): run(R)
