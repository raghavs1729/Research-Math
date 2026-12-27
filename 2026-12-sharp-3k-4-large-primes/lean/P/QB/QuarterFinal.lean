import P.QB.ItemsMain
import P.QB.ItemsOf

/-!
# QB/QuarterFinal — the quarter theorem (small counts) from the named inputs, in one theorem

`items_of_inputs` (`QB/ItemsOf.lean`) composed with `quarterTheoremSmall_of_itemProps`
(`QB/ItemsMain.lean`). Standard axioms only. Build after `trim-traces.py` (empties the replayed logs of
lake's `.trace` files).
-/

namespace Circle.QB

/-- **The quarter theorem (small counts)** from `QuarterUnitaryRankBound` and `QuarterInputs` -/
theorem quarterTheoremSmall_of_inputs (hI : QuarterInputs) (hQU : QuarterUnitaryRankBound) :
    CirclePlan.QuarterTheoremSmall :=
  let h := items_of_inputs hI
  quarterTheoremSmall_of_itemProps h.1 h.2.1 h.2.2 hQU

end Circle.QB
