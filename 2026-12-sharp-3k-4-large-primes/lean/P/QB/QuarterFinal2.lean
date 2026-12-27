import P.QB.QuarterFinal
import P.QB.ItemsOf2

/-!
# QB/QuarterFinal2 — the quarter theorem (small counts) from `QuarterInputs2`
-/

namespace Circle.QB

/-- **The quarter theorem (small counts)** from `QuarterUnitaryRankBound` and `QuarterInputs2` -/
theorem quarterTheoremSmall_of_inputs2 (hI : QuarterInputs2) (hQU : QuarterUnitaryRankBound) :
    CirclePlan.QuarterTheoremSmall :=
  quarterTheoremSmall_of_inputs hI.toInputs hQU

end Circle.QB
