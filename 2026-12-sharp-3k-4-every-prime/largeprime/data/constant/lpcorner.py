import os as _os
ROOT = _os.path.normpath(_os.path.join(_os.path.dirname(_os.path.abspath(__file__)), '../..'))  # the folder largeprime/
"""Toy: LP feasibility (margin t > 0) of the corner cell [1,1+w]^2 at a lower constant N1, small delta0."""
import sys, time
sys.path.insert(0, (ROOT + '/scripts/cover/lp'))
sys.path.insert(0, (ROOT + '/scripts/cover/exact'))
import os; os.chdir((ROOT + '/scripts/cover/lp'))
import numpy as np
import pipe2
from pcell2 import Cell
from cc import four_samples, phys_samples

def lp_only(cell_t, d0, N1, seed=0):
    cell = Cell(*cell_t); rng = np.random.default_rng(seed); da = 0.0
    mus = list(np.linspace(cell.m1, cell.m2, 5)); lams = list(np.linspace(cell.l1, cell.l2, 4))
    cell.rho = 1.0; cell.da = da
    Fs = [(mu, four_samples(cell.l2, mu, 1500, rng, cell.rho)) for mu in mus]
    Ps = [(lam, mu, phys_samples(mu - 3*d0, lam - 3*d0, cell.l2 + cell.m2 + 1, 300, rng)) for lam in lams for mu in mus]
    Os = [(lam, mu, d, N) for lam in np.linspace(cell.l1, cell.l2, 5) for mu in np.linspace(cell.m1, cell.m2, 7)
          for d in (da, d0) for N in (N1, 230.0) if pipe2.inregion(lam, mu)]
    v, t = pipe2.lp_loop(cell, Fs, Ps, Os, d0, N1, 10.0, 500.0, rng)
    return t

for N1 in map(float, sys.argv[1].split(',')):
    for w in map(float, sys.argv[2].split(',')):
        for d0 in map(float, sys.argv[3].split(',')):
            t0 = time.time(); t = lp_only((1.0, 1.0 + w, 1.0, 1.0 + w), d0, N1)
            print(f'N1={N1} w={w} d0={d0:.2e}: t={t} ({time.time()-t0:.0f}s)', flush=True)
