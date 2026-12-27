import P.QB.QCover
import P.QB.S3Trio
import P.QB.UpperWidth
import P.QB.ItemProps

/-!
# QB/ItemsOf — the three item propositions from the named inputs

`items_of_inputs`: `QuarterInputs → S3Item ∧ CoverItem ∧ UpperWidthItem`. Together with
`quarterTheoremSmall_of_itemProps` (`QB/ItemsMain.lean`) this gives
`QuarterInputs → QuarterUnitaryRankBound → CirclePlan.QuarterTheoremSmall` with standard axioms only.
-/

noncomputable section

namespace Circle.QB

/-- the named inputs of the quarter theorem besides the unitary rank bound -/
structure QuarterInputs : Prop where
  /-- Q11 (`quarter_claim1`) -/
  q11 : Q11Claim
  /-- Q13–Q16 (`quarter_bD_eq_bE`) -/
  q16 : Q16Claim
  /-- Q17–Q18 over a trio -/
  chart : FocalChartTrio
  /-- Q20 over a trio -/
  projEq : ProjEqTrio
  /-- Q21–Q33 at the quarter, with `𝒲(∏ D_j) ≤ 1/4` -/
  cover : QuarterCoverInput
  /-- Q35–Q37 (Q37 with what Q38 uses) -/
  q37 : Q37Strong
  /-- Q38 -/
  q38 : Q38DegreeZero

theorem s3Item_of (hI : QuarterInputs) : S3Item := fun hQU _ _ _ QM =>
  quarter_S3' hI.chart hI.projEq QM (hI.q11 hQU QM) (hI.q16 hQU QM)

theorem coverItem_of (hI : QuarterInputs) : CoverItem := fun hQU _ _ _ QM S3 =>
  quarter_cover' hI.cover hQU QM S3

theorem upperWidthItem_of (hI : QuarterInputs) : UpperWidthItem := fun hQU _ _ _ QM S3 l =>
  quarter_upper_width' hI.q37 hI.q38 hQU QM S3 l

theorem items_of_inputs (hI : QuarterInputs) : S3Item ∧ CoverItem ∧ UpperWidthItem :=
  ⟨s3Item_of hI, coverItem_of hI, upperWidthItem_of hI⟩

end Circle.QB
