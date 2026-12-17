import os as _os
ROOT = _os.path.normpath(_os.path.join(_os.path.dirname(_os.path.abspath(__file__)), '../../..'))  # the folder largeprime/
import sys, json
from genphys import *
from gen_inner import exactC
from gen_misc import *
ci = int(sys.argv[1]); name = f'cell{ci}'
D = json.load(open((ROOT + '/cover/cells.json')))
cert = D['cells'][ci]['cert']; C = exactC(cert); E = Emitter()
emit_fin0(E, name, 'm1', C, C.cell[2]); emit_fin0(E, name, 'm2', C, C.cell[3]); nm, s1z = emit_hs1z(E, name, C); emit_zw(E, name)
hdr = f"import LowDensity.LargePrime.Cell\nset_option linter.unusedVariables false\n\nnamespace LowDensity\nopen CellCert\n\n{cellcert_def(name, cert)}\n\n"
open(f'C{ci}Misc.lean', 'w').write(hdr + '\n'.join(E.out) + '\nend LowDensity\n')
print('s1z', s1z)
