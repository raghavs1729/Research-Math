"""One certificate for a GROUP of sizes with the same r: Fourier constraints on the largest
domain D(amax, bmax, r) (domains are monotone in a and b), hP and objective rows of every size."""
import numpy as np
from scipy.optimize import linprog
from fixlp import IDX, scl, linrow, objective, phys_rows, four_rows, init_four, G
from certlp import margin, grid_min_f, refine_f


def certify_group(r, sizes, eta=3e-3, etaP=3e-3, tcap=1.0, iters=200, bound=1e3, extra=None,
                  verbose=False):
    R = r + 3; Sc = scl(R)
    amax = max(a for a, b in sizes); bmax = max(b for a, b in sizes)
    lam, mu, rho = amax/R, bmax/R, r/R
    PR = np.vstack([phys_rows(r, a, b) for a, b in sizes])
    RO = np.array([linrow(lambda t: objective(t, a, b, r, p)) * Sc / R**4
                   for a, b in sizes for p in (63*R/4, 230*R)])
    F = init_four(lam, mu, rho)
    if extra is not None and len(extra): F = np.vstack([F, np.array(extra)])
    for it in range(iters):
        RF = four_rows(F); nF, nP, nO = len(RF), len(PR), len(RO)
        A = np.vstack([np.column_stack([-RF, np.zeros(nF)]), np.column_stack([-PR, np.zeros(nP)]),
                       np.column_stack([RO, np.ones(nO)])])
        bub = np.concatenate([-eta*np.tile(margin(F), 2), -etaP*np.ones(nP), np.zeros(nO)])
        bounds = [(-bound, bound)]*17 + [(None, tcap)]
        for n in ('z0', 'zA', 'zB', 'zD', 'Ps', 'Px', 'Pz', 'x4', 'z4', 'x2z2'):
            bounds[IDX[n]] = (0, bound)
        bounds[IDX['s4']] = (-1, -1)
        c = np.zeros(18); c[-1] = -1.0
        res = linprog(c, A_ub=A, b_ub=bub, bounds=bounds, method='highs')
        if res.status != 0: return dict(ok=False, status=int(res.status), it=it)
        th = res.x[:17]; tm = res.x[-1]
        Gm = lambda s, x, z: G(th, s, x, z) - eta*(s**2 + x**2*z**2 + x**4 + z**4)
        vals, pts = grid_min_f(Gm, lam, mu, rho)
        ref = refine_f(Gm, lam, mu, rho, pts[:12])
        worst = min(list(vals) + [q[3] for q in ref])
        if verbose: print(f'  it{it} t={tm:.4f} worst={worst:.2e}', flush=True)
        if worst >= -1e-9 or tm <= 0:
            return dict(ok=bool(tm > 0 and worst >= -1e-9), t=float(tm), theta=th.tolist(), it=it)
        newp = [q[:3] for q in ref if q[3] < -1e-9] + [tuple(p) for v, p in zip(vals, pts) if v < -1e-9]
        F = np.vstack([F, np.array(newp)])
    return dict(ok=False, t=float(tm), theta=th.tolist(), it=iters, note='iter cap')
