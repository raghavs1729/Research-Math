import os as _os
ROOT = _os.path.normpath(_os.path.join(_os.path.dirname(_os.path.abspath(__file__)), '../../..'))  # the folder largeprime/
import sys, json, time
from fractions import Fraction as Fr
from genphys import *
from glue_phys import glue_phys

def gen_phys(ci, cert, name, d0=Fr(1, 3000)):
    E = Emitter(); facts = phys_facts(cert, d0); lemmas = {}
    for f in facts:
        n = len(f['vs']); Q, c, c0 = to_Qc(f['q'], n)
        fname = f"{name}_{f['kind']}_{f['l']}_{f['m']}"
        nm, qexpr, gexprs = emit_fact(E, fname, f['vs'], f['A'], f['b'], f['q'], Q, c, c0)
        lemmas[(f['kind'], f['l'], f['m'])] = (nm, qexpr, gexprs, f['vs'])
    return '\n'.join(E.out) + '\n' + glue_phys(name, lemmas), E.count

if __name__ == '__main__':
    ci = int(sys.argv[1]); name = f'cell{ci}'
    D = json.load(open((ROOT + '/cover/cells.json')))
    cert = D['cells'][ci]['cert']; t0 = time.time()
    body, cnt = gen_phys(ci, cert, name)
    hdr = f"""import LowDensity.LargePrime.Cell
set_option linter.unusedVariables false

/-! Generated: physical facts of {name} (largeprime/cover/cells.json, cell {ci}). -/

namespace LowDensity
open CellCert

{cellcert_def(name, cert)}

"""
    open(f'C{ci}Phys.lean', 'w').write(hdr + body + '\nend LowDensity\n')
    print(f'{cnt} lemmas, {time.time()-t0:.0f}s')
