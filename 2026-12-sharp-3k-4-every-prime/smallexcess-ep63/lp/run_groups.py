"""Grouped certificates: one theta per (r, b) for all sizes (r, a, b) with R <= a <= b <= 2a.
hF is checked once on the largest domain D(amax, b, r) (domains are monotone in a, b; amax = b);
Z, O, P per size.  Witness feedback on exact F failures.  Output: one JSON line per group."""
import os
os.environ.setdefault('OPENBLAS_NUM_THREADS', '1')
import sys, json, time
from fractions import Fraction as Fr
from multiprocessing import Pool
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', 'exact'))
from grouplp import certify_group
from certlp import to_rational, unscale
import verify as V


def groups(rs=range(4, 9)):
    for r in rs:
        R = r + 3
        for b in range(R, 3*R):
            S = [(a, b) for a in range(R, b + 1) if b <= 2*a]
            if S: yield (r, b, S)


def exact_group(r, S, t):
    R = r + 3; amax = max(a for a, b in S); b = S[0][1]
    out = dict(Z=min(t[V.Z0], t[V.ZA], t[V.ZB], t[V.ZD]) >= 0, O=True, P=True)
    for a, bb in S:
        o1 = V.objective(t, a, bb, r, Fr(63*R, 4)); o2 = V.objective(t, a, bb, r, Fr(230*R))
        if not (o1 < 0 and o2 < 0): out['O'] = False
        if not V.check_P(t, r, a, bb)[0]: out['P'] = False
    fb = V.check_F_chart(t, amax, b, r, 'B'); fa = V.check_F_chart(t, amax, b, r, 'A')
    out.update(F=fb['ok'] and fa['ok'], FB=fb, FA=fa)
    out['ok'] = out['Z'] and out['O'] and out['P'] and out['F']
    return out


def job(g):
    r, b, S = g; R = r + 3; t0 = time.time(); extra = []; lam, mu, rho = b/R, b/R, r/R
    for k in range(12):
        o = certify_group(r, S, extra=extra)
        if not o['ok']:
            return dict(r=r, b=b, sizes=S, ok=False, why='lp', lp=o.get('status', o.get('t')), round=k)
        q = to_rational(o['theta']); t = unscale(q, R)
        res = exact_group(r, S, t)
        if res['ok']:
            return dict(r=r, b=b, sizes=S, ok=True, theta=[str(x) for x in q], round=k,
                        leaves=res['FB']['leaves'] + res['FA']['leaves'],
                        boxes=res['FB']['boxes'] + res['FA']['boxes'], sec=round(time.time() - t0, 1))
        if res['F'] is False:
            for ch in ('FB', 'FA'):
                w = res[ch].get('witness')
                if w:
                    s, x, z = (v/R for v in w)
                    for ds in (-0.02, 0, 0.02):
                        for dx in (-0.02, 0, 0.02):
                            for dz in (-0.02, 0, 0.02):
                                xx = min(max(x + dx, 0), lam); zz = min(max(z + dz, 0), mu)
                                sm = max(mu + rho - xx, lam + rho - zz)
                                extra.append((min(max(s + ds, 0), sm), xx, zz))
        else:
            return dict(r=r, b=b, sizes=S, ok=False, why='exact', res={k2: res[k2] for k2 in ('Z', 'O', 'P', 'F')})
    return dict(r=r, b=b, sizes=S, ok=False, why='rounds')


if __name__ == '__main__':
    out = sys.argv[1]
    rs = [int(x) for x in sys.argv[2].split(',')] if len(sys.argv) > 2 else range(4, 9)
    G = list(groups(rs)); G.sort(key=lambda g: -len(g[2]))
    with Pool(4) as pool, open(out, 'w') as f:
        for rec in pool.imap_unordered(job, G):
            f.write(json.dumps(rec) + '\n'); f.flush()
            print(rec['r'], rec['b'], len(rec['sizes']), rec['ok'], rec.get('round'), rec.get('leaves'), rec.get('sec'), rec.get('why', ''), flush=True)
