import P.QA.Claim1
import P.QB.ItemProps

/-!
# QB/AdaptQA — adapters from the quarter's first half to the named inputs

* `q11Claim_proved` — `Q11Claim` from `quarter_claim1_proof` (no hypothesis beyond the claim's own
  `QuarterUnitaryRankBound`). `P/QA/Claim1.lean` and its `P/Linalg` imports are copied unchanged from
.

Not compiled here (their import closures are 77 and 103 files); exact adapters, to be
added where those files are present:
```
-- QuarterUnitaryRankBound: `QA.quarterUnitaryRankBound` (P/QA/UnitaryBound.lean), same statement.
theorem q16Claim_of (hP : QA.QuarterPInput) : Q16Claim :=
  fun hQU _ _ _ QM => QA.quarter_bD_eq_bE_P hP hQU QM -- P/QA/Q16.lean
```
-/

namespace Circle.QB

/-- **Q11 discharged** -/
theorem q11Claim_proved : Q11Claim := fun hQU _ _ _ QM => _root_.QA.quarter_claim1_proof hQU QM

end Circle.QB
