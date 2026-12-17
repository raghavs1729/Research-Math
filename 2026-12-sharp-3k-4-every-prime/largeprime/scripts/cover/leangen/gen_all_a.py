import os as _os
ROOT = _os.path.normpath(_os.path.join(_os.path.dirname(_os.path.abspath(__file__)), '../../..'))  # the folder largeprime/
"""Generate the non-Bernstein Lean part for every cell: CellCert def + PhysCond + Fin1/Fin2 + Fin0 + hs1z + Z/W."""
import sys, json, time, os
from fractions import Fraction as Fr
from genphys import *
from gen_inner import exactC, emit_inner
from gen_misc import emit_fin0, emit_hs1z, emit_zw
from gen_cell_phys import gen_phys
D = json.load(open((ROOT + '/cover/cells.json')))
os.makedirs('A', exist_ok=True)
idx = [int(a) for a in sys.argv[1:]] or range(len(D['cells']))
for ci in idx:
    name = f'cell{ci}'; cert = D['cells'][ci]['cert']; C = exactC(cert); t0 = time.time()
    try:
        phys, cnt = gen_phys(ci, cert, name)
        E = Emitter()
        emit_inner(E, name, cert, 'm1', C, C.cell[2]); emit_inner(E, name, cert, 'm2', C, C.cell[3])
        emit_fin0(E, name, 'm1', C, C.cell[2]); emit_fin0(E, name, 'm2', C, C.cell[3])
        emit_hs1z(E, name, C); emit_zw(E, name)
        hdr = (f"import LowDensity.LargePrime.Cell\nset_option linter.unusedVariables false\nset_option linter.unusedSimpArgs false\n\n"
               f"/-! Generated: non-Bernstein facts of {name} (largeprime/cover/cells.json, cell {ci}). -/\n\n"
               f"namespace LowDensity\nopen CellCert\n\n{cellcert_def(name, cert)}\n\n")
        open(f'A/C{ci}A.lean', 'w').write(hdr + phys + '\n' + '\n'.join(E.out) + '\nend LowDensity\n')
        print(f'cell {ci}: ok ({cnt + E.count} lemmas, {time.time()-t0:.0f}s)', flush=True)
    except Exception as ex:
        print(f'cell {ci}: GENERATION FAILED {repr(ex)[:300]}', flush=True)
