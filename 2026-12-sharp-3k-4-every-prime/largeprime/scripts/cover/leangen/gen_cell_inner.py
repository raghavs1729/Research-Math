import os as _os
ROOT = _os.path.normpath(_os.path.join(_os.path.dirname(_os.path.abspath(__file__)), '../../..'))  # the folder largeprime/
import sys, json, time
from fractions import Fraction as Fr
from genphys import *
from gen_inner import *
ci = int(sys.argv[1]); name = f'cell{ci}'
D = json.load(open((ROOT + '/cover/cells.json')))
cert = D['cells'][ci]['cert']; C = exactC(cert); t0 = time.time()
E = Emitter()
f1 = emit_inner(E, name, cert, 'm1', C, C.cell[2]); f2 = emit_inner(E, name, cert, 'm2', C, C.cell[3])
hdr = f"""import LowDensity.LargePrime.Cell
set_option linter.unusedVariables false

namespace LowDensity
open CellCert

{cellcert_def(name, cert)}

"""
open(f'C{ci}Inner.lean', 'w').write(hdr + '\n'.join(E.out) + '\nend LowDensity\n')
print(f'{E.count} lemmas, {time.time()-t0:.0f}s')
