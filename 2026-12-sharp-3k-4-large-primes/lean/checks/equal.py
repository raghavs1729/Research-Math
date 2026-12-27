from pathlib import Path
def extract(path,start,end):
    s=Path(path).read_text()
    i=s.index(start)
    return s[i:s.index(end,i)]
pre='''
import Mathlib.Algebra.Group.Pointwise.Finset.Basic
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Finset.BooleanAlgebra
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

open Finset
open scoped Pointwise
'''
st='P/Bridge/Statement.lean'
port='P/Bridge/Extremal/Port.lean'
s=pre+extract(st, 'namespace LowDensity\n\nvariable', 'open MeasureTheory')+extract(st, 'def LargePrimeTheorem','/--')
s+=extract(st, 'def CorollaryAA ', '/--')+'\nend BridgePlan\n'
s+=extract(port, 'namespace BridgePlan.Port','theorem isTranslate_symm')
s+=extract(port, 'theorem delta_le_one','theorem delta_eq_one')
s+=extract(port, 'theorem card_negCompl','theorem delta_swap')+'\nend BridgePlan.Port\n'
s+=Path('P/Corollaries/Equal.lean').read_text().split('import P.Bridge.Extremal.Port')[1].replace('theorem corollaryAA_final :','theorem corollaryAA_final (largePrimeTheorem_final : BridgePlan.LargePrimeTheorem) :').replace('example : BridgePlan.CorollaryAA := corollaryAA_final','example : BridgePlan.LargePrimeTheorem → BridgePlan.CorollaryAA := corollaryAA_final')
Path('/workspace/scratch/equal/Mini.lean').write_text(s)
