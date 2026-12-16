/-
Prints the target statement and the axioms used by the main theorems of the
small-excess project. Run from the folder `lean/` after building:

  lake build LowDensity.SmallExcess.Main LowDensity.SmallExcess.LargeR3 LowDensity.SmallExcess.LargeR45
  lake env lean scripts/CheckSmallExcess.lean

Each `#print axioms` line should report only `propext`, `Classical.choice` and `Quot.sound`.
-/
import LowDensity.SmallExcess.Main
import LowDensity.SmallExcess.LargeR3
import LowDensity.SmallExcess.LargeR45

-- The target: Conjecture 1.2 (with both corrections) for excess at most 3, at every prime.
#print LowDensity.SmallExcessTarget

-- The reduction to the two finite propositions FPsmall (p ≤ 29) and FP r (29 < p < 622).
#print LowDensity.SmallExcess.FPsmall
#print LowDensity.SmallExcess.FP
#check @LowDensity.SmallExcess.smallExcessTarget_of_FP
#print axioms LowDensity.SmallExcess.smallExcessTarget_of_FP

-- Unconditional results for large primes (no computer search involved).
#check @LowDensity.SmallExcess.smallExcess_ge_622
#print axioms LowDensity.SmallExcess.smallExcess_ge_622
#check @LowDensity.SmallExcess.excess_le_four_ge
#print axioms LowDensity.SmallExcess.excess_le_four_ge
#check @LowDensity.SmallExcess.excess_le_five_ge
#print axioms LowDensity.SmallExcess.excess_le_five_ge
