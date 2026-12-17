import os as _os
ROOT = _os.path.normpath(_os.path.join(_os.path.dirname(_os.path.abspath(__file__)), '../..'))  # the folder largeprime/
"""Toy: full certify-and-verify (LP + exact vpc2 checks) of one cell at N1 = 78/5."""
import sys, time, json
sys.path.insert(0, (ROOT + '/scripts/cover/lp'))
sys.path.insert(0, (ROOT + '/scripts/cover/exact'))
import os; os.chdir((ROOT + '/scripts/cover/lp'))
from fractions import Fraction as Fr
import vpc2, pipe2
vpc2.N1 = Fr(78, 5)
cell = tuple(map(float, sys.argv[1:5])); d0 = float(sys.argv[5]); t0 = time.time()
r = pipe2.run(cell, d0=d0, N1=15.6, verbose=True)
print('RESULT', cell, d0, r['ok'], r.get('stage'), r.get('t'), f'{time.time()-t0:.0f}s', flush=True)
if r['ok']: json.dump(r['cert'], open(f'{ROOT}/data/constant/out/cert_{"_".join(sys.argv[1:6])}.json', 'w'), default=str)
else: print(json.dumps(r['hist'][-1] if r['hist'] else {}, default=str)[:2000])
