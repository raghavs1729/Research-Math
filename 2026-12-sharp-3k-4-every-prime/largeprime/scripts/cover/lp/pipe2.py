"""Certify-and-verify pipeline, version 2."""
import numpy as np, sys, time, json, itertools
from fractions import Fraction as Fr
sys.path.insert(0, '../exact')
import pcell2 as PC
from pcell2 import Cell, solve, rows_four17, rows_phys17, fmargin, ORDER, IT
from cc import obj_row, four_samples, phys_samples
from physqp import phys_minimisers
import vpc2

def inregion(lam, mu): return lam - 1e-12 <= mu <= min(2*lam, 3.0) + 1e-12

def inner_samples(cell, y, mu, n, rng):
    """points of the inner region s^2 <= (Psmax + s2x2 x^2 + s2z2 z^2)/6 + SIG0^2, x <= L, z <= mu"""
    L = cell.l2; x = rng.random(n)*L; z = rng.random(n)*mu
    k = n//4; x[:k] = L*(rng.random(k) < 0.5); z[k:2*k] = mu*(rng.random(k) < 0.5)
    Bv = cell.Psmax + y[ORDER.index('s2x2')]*x**2 + y[ORDER.index('s2z2')]*z**2
    smax = np.sqrt(np.maximum(Bv/6 + PC.SIG0**2, 0))
    s = rng.random(n)*smax; s[: n//3] = smax[: n//3]
    return np.column_stack([s, x, z])

def lp_loop(cell, Fs, Ps, Os, d0, N1, kO, bound, rng, iters=80):
    v = t = None
    for it in range(iters):
        res = solve(cell, Fs, Ps, Os, kO, bound)
        if res.status != 0: return None, None
        v = res.x; t = v[IT]
        if t <= 0: return v, t
        cell.Psmax = max(cell.y(v, cell.lc, mu)[ORDER.index('Ps')] for mu in (cell.m1, cell.m2))
        nadd = 0
        for mu in list(rng.uniform(cell.m1, cell.m2, 6)) + [cell.m1, cell.m2]:
            y = cell.y(v, cell.lc, mu)
            F = np.vstack([four_samples(cell.l2, mu, 6000, rng, cell.rho), inner_samples(cell, y, mu, 3000, rng)])
            fv = rows_four17(F) @ y - t/2*fmargin(F)
            if fv.min() < 0: Fs.append((mu, F[np.argsort(fv)[:100] % len(F)])); nadd += 1
        for lam in list(rng.uniform(cell.l1, cell.l2, 4)) + [cell.l1, cell.l2]:
            for mu in list(rng.uniform(cell.m1, cell.m2, 3)) + [cell.m1, cell.m2]:
                y = cell.y(v, lam, mu); la, lb, Sm = mu - 3*d0, lam - 3*d0, cell.l2 + cell.m2 + 1
                P = np.vstack([phys_samples(la, lb, Sm, 800, rng), phys_minimisers(y, la, lb, Sm)])
                pv = rows_phys17(P) @ y - t/2
                if pv.min() < 0: Ps.append((lam, mu, P[np.argsort(pv)[:60]])); nadd += 1
        for lam in np.linspace(cell.l1, cell.l2, 9):
            for mu in np.linspace(cell.m1, cell.m2, 13):
                if not inregion(lam, mu): continue
                y = cell.y(v, lam, mu)
                for d in (getattr(cell, 'da', 0.0), d0):
                    for N in (N1, 230.0):
                        if obj_row(lam, mu, d, N) @ y > -kO*t/2: Os.append((lam, mu, d, N)); nadd += 1
        if nadd == 0: return v, t
    return v, t

def boxpts(bx):
    return [tuple(float((a if t == 0 else b)) for (a, b), t in zip(bx, ts)) for ts in itertools.product([0, 1], repeat=len(bx))] + \
           [tuple(float((a + b)/2) for (a, b) in bx)]

def witnesses(C, F, P, O):
    addF, addP, addO = [], [], []
    l1, l2, m1, m2 = (float(x) for x in C.cell); L = l2
    for k, v in F.items():
        if not (isinstance(v, tuple) and v[0] is False): continue
        info = v[1] if len(v) > 1 else None
        if k == 'bdryB' and isinstance(info, tuple):
            for (x, zh, mu) in boxpts(info[1]): addF.append((mu, np.array([[mu + C.rho - x, x, mu*zh]])))
        elif k.startswith('bdryA') and isinstance(info, tuple):
            for (x, z) in boxpts(info[1]):
                mu = {'bdryA_m1': m1, 'bdryA_m2': m2, 'bdryA_z': z}[k]; addF.append((mu, np.array([[L + C.rho - z, x, z]])))
        elif k == 'inner_z' and isinstance(info, tuple):
            for (s, x, z) in boxpts(info[1]): addF.append((z, np.array([[s, x, z]])))
        elif k in ('inner_m1', 'inner_m2') and len(v) > 2 and v[2] is not None:
            S, X, Z = (float(a) for a in v[2]); mu = m1 if k == 'inner_m1' else m2
            addF.append((mu, np.array([[np.sqrt(max(S, 0)), np.sqrt(max(X, 0)), np.sqrt(max(Z, 0))]])))
    for k, v in O.items():
        if isinstance(v, tuple) and v[0] is False and isinstance(v[1], tuple):
            for (lam, mu, d) in boxpts(v[1][1]):
                if inregion(lam, mu):
                    for N in (15.75, 230.0): addO.append((lam, mu, d, N))
    for k, wl in P.get('witness', {}).items():
        for (lam, mu, pt) in wl: addP.append((lam, mu, np.array([pt])))
    return addF, addP, addO

def run(cell_t, d0=1/3000, N1=15.75, kO=10.0, bound=500.0, seed=0, rounds=8, verbose=False, da=0.0):
    cell = Cell(*cell_t); rng = np.random.default_rng(seed)
    mus = list(np.linspace(cell.m1, cell.m2, 5)); lams = list(np.linspace(cell.l1, cell.l2, 4))
    cell.rho = 1 - 3*da
    Fs = [(mu, four_samples(cell.l2, mu, 1500, rng, cell.rho)) for mu in mus]
    Ps = [(lam, mu, phys_samples(mu - 3*d0, lam - 3*d0, cell.l2 + cell.m2 + 1, 300, rng)) for lam in lams for mu in mus]
    Os = [(lam, mu, d, N) for lam in np.linspace(cell.l1, cell.l2, 5) for mu in np.linspace(cell.m1, cell.m2, 7)
          for d in (da, d0) for N in (N1, 230.0) if inregion(lam, mu)]
    cell.da = da
    hist = []
    for r in range(rounds):
        v, t = lp_loop(cell, Fs, Ps, Os, d0, N1, kO, bound, rng)
        if v is None or t is None or t <= 0: return {'cell': cell_t, 'ok': False, 'stage': 'lp', 't': t, 'hist': hist}
        C, F, P, O = vpc2.verify(cell_t, v, Fr(d0).limit_denominator(10**6), da=Fr(da).limit_denominator(10**6))
        ok = bool(F.get('F_ok') and P.get('P_ok') and O.get('O_ok'))
        hist.append({'t': t, 'F': {k: (x[:2] if isinstance(x, tuple) else x) for k, x in F.items()},
                     'P': {k: x for k, x in P.items() if k != 'witness'}, 'O': O})
        if verbose: print(f'  round {r}: t={t:.4g} F_ok={F.get("F_ok")} P_ok={P.get("P_ok")} O_ok={O.get("O_ok")}', flush=True)
        if ok: return {'cell': cell_t, 'ok': True, 't': t, 'v': v.tolist(), 'hist': hist, 'cert': C.export()}
        aF, aP, aO = witnesses(C, F, P, O)
        if verbose: print(f'    witnesses F{len(aF)} P{len(aP)} O{len(aO)}', flush=True)
        Fs += aF; Ps += aP; Os += aO
    return {'cell': cell_t, 'ok': False, 'stage': 'verify', 'hist': hist}

if __name__ == '__main__':
    cell = tuple(map(float, sys.argv[1:5])); t0 = time.time()
    r = run(cell, verbose=True)
    print(r['ok'], r.get('stage'), r.get('t'), f'{time.time()-t0:.0f}s')
    if not r['ok'] and r['hist']: print(json.dumps(r['hist'][-1], default=str)[:1500])
