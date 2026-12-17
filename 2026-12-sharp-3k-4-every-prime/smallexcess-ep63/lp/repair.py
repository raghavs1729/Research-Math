"""Repair loop for sizes whose LP certificate failed the exact check: add the exact checker's
witness points (scaled, with a small neighbourhood) to the LP sample and re-solve."""
import os
os.environ.setdefault('OPENBLAS_NUM_THREADS', '1')
import sys, json, time
import numpy as np
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', 'exact'))
from certlp import certify2, to_rational, unscale
from fixlp import phys_rows
import verify as V


def repair(r, a, b, eta=3e-3, etaP=3e-3, rounds=25, bound=1e3):
    R = r + 3; PR = phys_rows(r, a, b); extra = []; lam, mu, rho = a/R, b/R, r/R
    for k in range(rounds):
        o = certify2(r, a, b, 63*R/4, 230*R, eta=eta, etaP=etaP, iters=300, PR=PR, extra=extra,
                     bound=bound)
        if not o['ok']: return dict(ok=False, round=k, lp=o.get('status', o.get('note')))
        q = to_rational(o['theta']); res = V.verify(r, a, b, unscale(q, R))
        if res['ok']:
            return dict(r=r, a=a, b=b, ok=True, theta=[str(x) for x in q], round=k,
                        FB=res['F_B'], FA=res['F_A'], O_vals=res['O_vals'], P_worst=res['P_worst'])
        added = 0
        for ch in ('F_B', 'F_A'):
            w = res[ch].get('witness')
            if w:
                s, x, z = (v/R for v in w)
                for ds in (-0.02, 0, 0.02):
                    for dx in (-0.02, 0, 0.02):
                        for dz in (-0.02, 0, 0.02):
                            xx = min(max(x + dx, 0), lam); zz = min(max(z + dz, 0), mu)
                            sm = max(mu + rho - xx, lam + rho - zz)
                            ss = min(max(s + ds, 0), sm)
                            extra.append((ss, xx, zz)); added += 1
        print(f'  round {k}: F failed, witnesses {[res[c].get("witness") for c in ("F_B","F_A")]}',
              f'P={res["P"]} O={res["O"]}', flush=True)
        if not added: return dict(ok=False, round=k, why='no witness', res=str(res)[:300])
    return dict(ok=False, round=rounds)


if __name__ == '__main__':
    r, a, b = map(int, sys.argv[1:4])
    out = repair(r, a, b)
    out.update(r=r, a=a, b=b)
    print(json.dumps(out))
