"""Certify-and-verify pipeline for one parametric cell: LP (pcell) -> exact verification (exact/vpc) -> feedback."""
import numpy as np, sys, time, json
from fractions import Fraction as Fr
sys.path.insert(0, '../exact')
import pcell as PC
from pcell import Cell, solve, rows_four17, rows_phys17, ORDER, IT
from cc import obj_row, four_samples, phys_samples
from physqp import phys_minimisers
import vpc

def lp_loop(cell, Fs, Ps, Os, d0, N1, kO, bound, rng, iters=80):
    t = None; v = None
    for it in range(iters):
        res = solve(cell, Fs, Ps, Os, kO, bound)
        if res.status != 0: return None, None
        v = res.x; t = v[IT]
        if t <= 0: return v, t
        nadd = 0
        for mu in list(rng.uniform(cell.m1, cell.m2, 6)) + [cell.m1, cell.m2]:
            T, c = cell.theta_map(cell.lc, mu); y = T @ v + c
            F = four_samples(cell.l2, mu, 6000, rng); fv = rows_four17(F) @ y - t/2*np.concatenate([F[:,0]**2]*2)
            if fv.min() < 0: Fs.append((mu, F[np.argsort(fv)[:100] % len(F)])); nadd += 1
        for lam in list(rng.uniform(cell.l1, cell.l2, 4)) + [cell.l1, cell.l2]:
            for mu in list(rng.uniform(cell.m1, cell.m2, 3)) + [cell.m1, cell.m2]:
                T, c = cell.theta_map(lam, mu); y = T @ v + c
                la, lb, Sm = mu - 3*d0, lam - 3*d0, lam + mu + 1
                P = np.vstack([phys_samples(la, lb, Sm, 800, rng), phys_minimisers(y, la, lb, Sm)])
                pv = rows_phys17(P) @ y - t/2
                if pv.min() < 0: Ps.append((lam, mu, P[np.argsort(pv)[:60]])); nadd += 1
        for lam in np.linspace(cell.l1, cell.l2, 9):
            for mu in np.linspace(cell.m1, cell.m2, 13):
                if mu < lam - 1e-12: continue
                T, c = cell.theta_map(lam, mu); y = T @ v + c
                for d in (0.0, d0):
                    for N in (N1, 230.0):
                        if obj_row(lam, mu, d, N) @ y > -kO*t/2: Os.append((lam, mu, d, N)); nadd += 1
        if nadd == 0: return v, t
    return v, t

def witnesses(C, F, P, O, cell):
    """turn exact-check failures into LP samples"""
    addF, addP, addO = [], [], []
    l1, l2, m1, m2 = (float(x) for x in C.cell); L = l2
    def boxpts(bx):
        import itertools
        return [tuple(float((a if t == 0 else b)) for (a, b), t in zip(bx, ts)) for ts in itertools.product([0, 1], repeat=len(bx))] + \
               [tuple(float((a + b)/2) for (a, b) in bx)]
    for k, v in F.items():
        if not (isinstance(v, tuple) and len(v) >= 2 and v[0] is False): continue
        info = v[1] if not isinstance(v[1], float) else None
        if k == 'bdryB' and info:
            for (x, zh, mu) in boxpts(info[1]): addF.append((mu, np.array([[mu + 1 - x, x, mu*zh]])))
        elif k.startswith('bdryA') and info:
            for (x, z) in boxpts(info[1]):
                mu = {'bdryA_m1': m1, 'bdryA_m2': m2, 'bdryA_z': z}[k]; addF.append((mu, np.array([[L + 1 - z, x, z]])))
        elif k == 'inner_z' and info:
            for (s, x, z) in boxpts(info[1]): addF.append((z, np.array([[s, x, z]])))
    return addF, addP, addO

def run(cell_t, d0=1/3000, N1=15.75, kO=10.0, bound=500.0, seed=0, rounds=6, verbose=False):
    cell = Cell(*cell_t); rng = np.random.default_rng(seed)
    mus = list(np.linspace(cell.m1, cell.m2, 5)); lams = list(np.linspace(cell.l1, cell.l2, 4))
    Fs = [(mu, four_samples(cell.l2, mu, 1500, rng)) for mu in mus]
    Ps = [(lam, mu, phys_samples(mu - 3*d0, lam - 3*d0, lam + mu + 1, 300, rng)) for lam in lams for mu in mus]
    Os = [(lam, mu, d, N) for lam in np.linspace(cell.l1, cell.l2, 5) for mu in np.linspace(cell.m1, cell.m2, 7)
          for d in (0.0, d0) for N in (N1, 230.0) if mu >= lam - 1e-12]
    hist = []
    for r in range(rounds):
        v, t = lp_loop(cell, Fs, Ps, Os, d0, N1, kO, bound, rng)
        if v is None or t is None or t <= 0: return {'cell': cell_t, 'ok': False, 'stage': 'lp', 't': t, 'hist': hist}
        C, F, P, O = vpc.verify(cell_t, v, Fr(d0).limit_denominator(10**6))
        ok = F.get('F_ok') and P.get('P_ok') and O.get('O_ok')
        summ = {'t': t, 'F': {k: (x if not isinstance(x, Fr) else float(x)) for k, x in F.items() if k != 'wsign'},
                'P': {k: (float(x) if isinstance(x, Fr) else x) for k, x in P.items()}, 'O': O}
        hist.append(summ)
        if verbose: print(f'  round {r}: t={t:.4g} F_ok={F.get("F_ok")} P_ok={P.get("P_ok")} O_ok={O.get("O_ok")}', flush=True)
        if ok: return {'cell': cell_t, 'ok': True, 't': t, 'v': v.tolist(), 'hist': hist}
        aF, aP, aO = witnesses(C, F, P, O, cell_t)
        Fs += aF; Ps += aP; Os += aO
        if not (aF or aP or aO):
            # no point witnesses (e.g. inner QP or P rounding): tighten by a fresh solve with a different seed
            Fs += [(mu, four_samples(cell.l2, mu, 3000, rng)) for mu in rng.uniform(cell.m1, cell.m2, 3)]
    return {'cell': cell_t, 'ok': False, 'stage': 'verify', 'hist': hist}

if __name__ == '__main__':
    cell = tuple(map(float, sys.argv[1:5])); t0 = time.time()
    r = run(cell, verbose=True)
    print(r['ok'], r.get('t'), f'{time.time()-t0:.0f}s')
    if not r['ok']: print(json.dumps(r['hist'][-1], default=str)[:2000])
