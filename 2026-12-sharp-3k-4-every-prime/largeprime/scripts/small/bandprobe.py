import os as _os
ROOT = _os.path.normpath(_os.path.join(_os.path.dirname(_os.path.abspath(__file__)), '../..'))  # the folder largeprime/
"""LP-only probe of the banded corner: margin t for cells [1,1+w]^2 and bands [R1,R2] (no exact checks)."""
import sys, time
sys.path.insert(0, (ROOT + '/scripts/small'))
import numpy as np, band, pipe2
from pcell2 import Cell
from cc import four_samples
def probe(cell_t, R1, R2, N1=15.75, seed=0):
    da, d0 = 1.0/R2, 1.0/R1; amin = da
    cell = Cell(*cell_t); rng = np.random.default_rng(seed); cell.rho = 1 - 3*da; cell.da = da
    mus = list(np.linspace(cell.m1, cell.m2, 5)); lams = list(np.linspace(cell.l1, cell.l2, 4))
    Fs = [(mu, four_samples(cell.l2, mu, 1500, rng, cell.rho)) for mu in mus]
    Ps = [(lam, mu, band.phys_samples_b(mu - 3*d0, lam - 3*d0, cell.l2 + cell.m2 + cell.rho, 300, rng, amin, mu, lam)) for lam in lams for mu in mus]
    Os = [(lam, mu, d, N) for lam in np.linspace(cell.l1, cell.l2, 5) for mu in np.linspace(cell.m1, cell.m2, 7)
          for d in (da, d0) for N in (N1, 230.0) if pipe2.inregion(lam, mu)]
    v, t = band.lp_loop_b(cell, Fs, Ps, Os, d0, N1, 10.0, 500.0, rng, amin)
    return t
import os
CELL = (lambda w: (1.0, 1.0 + w, 1.0, 1.0 + w)) if os.environ.get('CELL') is None else (lambda w: tuple(map(float, os.environ['CELL'].split(','))))
for spec in sys.argv[1:]:
    w, R1, R2 = spec.split(':'); w = float(w); R1 = int(R1); R2 = int(R2)
    t0 = time.time(); t = probe(CELL(w), R1, R2)
    print(f'w={w} band=[{R1},{R2}] t={t} ({time.time()-t0:.0f}s)', flush=True)
