import P.Bridge.Limit.Trace
import P.Bridge.Assemble.LowDensityHyps

/-!
# Existence of a good limit

`goodLimit_exists_A` applies `goodLimit_exists_ld` from `Limit/Trace.lean` with the
low-density theorems.
-/

namespace BridgePlan.Assemble

open LowDensity

/-- **§3 output**: `goodLimit_exists`, from the low-density theorems. -/
theorem goodLimit_exists_A (L : LowDensityHyps) : BridgePlan.goodLimit_existsStatement :=
  fun F hHT => goodLimit_exists_ld L.removal L.balanceCovers L.prop211 L.lowDensity L.smallSides
    L.trioT63 F hHT

end BridgePlan.Assemble

#print axioms BridgePlan.Assemble.goodLimit_exists_A
