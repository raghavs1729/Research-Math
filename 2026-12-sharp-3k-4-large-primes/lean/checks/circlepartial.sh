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
    s=s.replace('import P.Bridge.Statement','import TestStatement')
    scale=Path('P/Bridge/Reduce/L1Base.lean').read_text()
    scale=scale[scale.index('noncomputable def scaleHomeo'):scale.index('lemma isArcUnion_scale')]
    scale=scale[:scale.index('lemma interior_scale_image')]+scale[scale.index('lemma scale_image_add'):scale.index('lemma measurableSet_scale_image')]+scale[scale.index('theorem volume_scale_image'):]
    scale=scale[:scale.index('theorem volume_scale_image')]+scale[scale.index('lemma scale_image_arc'):]
    pre='open MeasureTheory Set\nopen scoped Pointwise ENNReal\nnamespace BridgePlan\nvariable {N : ℝ} (hN : 0 < N)\n'
    pre+='noncomputable def scaleTo (N : ℝ) (hN : N ≠ 0) : UnitAddCircle ≃+ AddCircle N := AddCircle.equivAddCircle 1 N one_ne_zero hN\n'
    s=s.replace('/-!\n# Inverse',pre+scale+'\nend BridgePlan\n/-!\n# Inverse')

else:
    raise SystemExit('Unknown mode')
if mode=='local':
    audit=Path('P/Main.lean').read_text()
    s+='\nnamespace Audit\n'
    s+=audit[audit.index('def fits'):audit.index('theorem atPrime_iff')]
    s+=audit[audit.index('theorem equalMass_iff'):audit.index('theorem largePrimes_proof')]
    s+='\nend Audit\n'
s=s.replace('theorem equalMass (hP', "variable (volume_scale_image : ∀ {N : ℝ} (hN : 0 < N) (S : Set UnitAddCircle), @volume _ (@AddCircle.measureSpace N ⟨hN⟩) (scaleTo N hN.ne' '' S) = ENNReal.ofReal N * volume S)\ninclude volume_scale_image\ntheorem equalMass (hP")
s=s.replace('/-- Equal-mass inverse theorem at every','/- Equal-mass inverse theorem at every')
s=s.replace(':= equalMass hP 1',':= equalMass volume_scale_image hP 1')
(d/'CirclePartial.lean').write_text(s)
PY
if [ "$1" = "local" ]; then
  if [ ! -s "$D/TestStatement.olean" ]; then
    cp P/Statement.lean "$D/CircleStatement.lean"
    sed -e 's/^import P.Statement$/import CircleStatement/' P/Bridge/Statement.lean > "$D/TestStatement.lean"
    LEAN_NUM_THREADS=1 lake env lean -R "$D" -o "$D/CircleStatement.olean" "$D/CircleStatement.lean"
    LEAN_NUM_THREADS=1 lake env bash -c "LEAN_PATH=\"\$LEAN_PATH:$D\" lean -R $D -o $D/TestStatement.olean $D/TestStatement.lean"
  fi
fi
lake env bash -c "LEAN_PATH=\"\$LEAN_PATH:$D:/workspace/scratch/equal\" lean -R $D $D/CirclePartial.lean"
