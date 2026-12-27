set -eu
cd /workspace/release/campaigns/dense-core/wall/lean-final
export PATH=/workspace/lean/bin:$PATH HOME=/workspace/leanhome LEAN_NUM_THREADS=1
D=/workspace/scratch/circlecheck
python3 - "$D" "${1:-all}" <<'PY'
from pathlib import Path
import sys
d=Path(sys.argv[1])
mode=sys.argv[2]
s=Path('P/Corollaries/Circle.lean').read_text()
s=s.replace('import P.LargePrimesFinal','import P.Bridge.Statement')
s=s.replace('theorem equalMass :','theorem equalMass (hP : BridgePlan.LargePrimeTheorem) :')
s=s.replace('theorem jingMeng :','theorem jingMeng (hP : BridgePlan.LargePrimeTheorem) :')
s=s.replace('BridgePlan.Assemble.largePrimeTheorem_final','hP').replace(':= equalMass 1',':= equalMass hP 1')
if mode=='all':
    pass
elif mode=='local':
    s=s.replace('import P.Bridge.Statement','import TestStatement\nimport Mathlib.MeasureTheory.Measure.Haar.Unique')
    scale=Path('P/Bridge/Reduce/L1Base.lean').read_text()
    scale=scale[scale.index('noncomputable def scaleHomeo'):scale.index('lemma isArcUnion_scale')]
    scale=scale[:scale.index('lemma interior_scale_image')]+scale[scale.index('lemma scale_image_add'):scale.index('lemma measurableSet_scale_image')]+scale[scale.index('theorem volume_scale_image'):]
    pre='open MeasureTheory Set\nopen scoped Pointwise ENNReal\nnamespace BridgePlan\nvariable {N : ℝ} (hN : 0 < N)\n'
    pre+='noncomputable def scaleTo (N : ℝ) (hN : N ≠ 0) : UnitAddCircle ≃+ AddCircle N := AddCircle.equivAddCircle 1 N one_ne_zero hN\n'
    s=s.replace('/-!\n# Inverse',pre+scale+'\nend BridgePlan\n/-!\n# Inverse')

elif mode=='arcs' or mode=='finite':
    defs=Path('P/Bridge/Statement.lean').read_text().split('open Finset',1)[1].split('namespace BridgePlan')[0]
    defs='\nopen Finset'+defs
    circle=Path('P/Statement.lean').read_text().split('namespace CirclePlan',1)[1].split('def CircleTheoremAt')[0]
    cs='\nnamespace CirclePlan'+circle.rsplit('/--',1)[0]+'\n'
    cs=cs[:cs.index('/-- `A`')] + cs[cs.index('/-- `X`'):]
    imports='''import Mathlib.Data.Finset.BooleanAlgebra
import Mathlib.Algebra.Group.Pointwise.Finset.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity.Basic
import Mathlib.Tactic.Ring
import Mathlib.Basic.Real.Basic
'''
    if mode=='arcs':
        imports+='''import Mathlib.Topology.Instances.AddCircle.Real
import Mathlib.Topology.Maps.Proper.Basic
import Mathlib.Topology.Order.DenselyOrdered
'''
    pre=imports+'\nnoncomputable section\nsection\n'+defs+'\nend\nopen Set Pointwise\n'
    if mode=='arcs':
        s=pre+cs+'\n'+s[s.index('namespace Sampling'):s.index('private lemma measure_cells')]+s[s.index('open Classical in'):s.index('private lemma sample_size')]+'\nend Grid\n'+s[s.index('section Progressions'):s.index('end Progressions')]+'\nend Progressions\n'+s[s.index('/-- Project a closed'):s.index('/-- Let the trial')]
    else:
        s=pre+s[s.index('section Progressions'):s.index('private lemma grid_arc')]+'\nend Progressions\n'
    if mode=='arcs':
        allsrc=Path('P/Corollaries/Circle.lean').read_text()
        exact=allsrc[allsrc.index('private lemma exact_width'):allsrc.index('end Sampling')]
        exact=exact.replace('(hA : IsCompact A) (hpos : 0 < volume.real A)', '(hbound : ∃ K : ℕ, ∀ k : ℕ, ∀ w : ℝ, w < 1 / 2 → InArc 1 (dil k A) w → k ≤ K)').replace(':= bounded hA hpos',':= hbound')
        s+=exact+'\nend Sampling\nend CirclePlan\n'
        scale=Path('P/Bridge/Reduce/L1Base.lean').read_text()
        scale=scale[scale.index('noncomputable def scaleHomeo'):scale.index('lemma isArcUnion_scale')]
        scale=scale[:scale.index('lemma interior_scale_image')]+scale[scale.index('lemma scale_image_add'):scale.index('lemma measurableSet_scale_image')]+scale[scale.index('lemma scale_image_arc'):]
        pre='namespace BridgePlan\nvariable {N : ℝ} (hN : 0 < N)\n'
        pre+='noncomputable def scaleTo (N : ℝ) (hN : N ≠ 0) : UnitAddCircle ≃+ AddCircle N := AddCircle.equivAddCircle 1 N one_ne_zero hN\n'
        s+=pre+scale+'\nend BridgePlan\nnamespace CirclePlan\nopen BridgePlan\n'
        s+=allsrc[allsrc.index('private lemma transport'):allsrc.index('/-- Equal-mass inverse theorem at every')]
        s+="variable {N : ℝ} (hN : 0 < N)\nprivate lemma "+allsrc[allsrc.index('rescale (X : Set (AddCircle N))'):allsrc.index('  have mass (X : Set UnitAddCircle)')]
        s+='\nend CirclePlan\n'
    else:
        s+='\nend\n'
else:
    raise SystemExit('Unknown mode')
if mode=='local':
    audit=Path('P/Main.lean').read_text()
    s+='\nnamespace Audit\n'
    s+=audit[audit.index('def fits'):audit.index('theorem atPrime_iff')]
    s+=audit[audit.index('theorem equalMass_iff'):audit.index('theorem largePrimes_proof')]
    s+='\nend Audit\n'
(d/'Circle.lean').write_text(s)
PY
if [ "$1" = "local" ]; then
  if [ ! -s "$D/TestStatement.olean" ]; then
    cp P/Statement.lean "$D/CircleStatement.lean"
    sed -e 's/^import P.Statement$/import CircleStatement/' P/Bridge/Statement.lean > "$D/TestStatement.lean"
    LEAN_NUM_THREADS=1 lake env lean -R "$D" -o "$D/CircleStatement.olean" "$D/CircleStatement.lean"
    LEAN_NUM_THREADS=1 lake env bash -c "LEAN_PATH=\"\$LEAN_PATH:$D\" lean -R $D -o $D/TestStatement.olean $D/TestStatement.lean"
  fi
fi
lake env bash -c "LEAN_PATH=\"\$LEAN_PATH:$D:/workspace/scratch/equal\" lean -R $D $D/Circle.lean"
