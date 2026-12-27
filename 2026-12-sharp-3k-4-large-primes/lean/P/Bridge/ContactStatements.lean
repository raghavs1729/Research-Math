import P.Bridge.Interfaces

/-!
# Counting components in a circle model

Theorem A enters through `Contact.above_four''` in the proof above circumference four.
-/

open Finset Filter Topology MeasureTheory
open scoped Pointwise

namespace BridgePlan

open LowDensity CirclePlan

variable {F : FailSeq}

/-- Number of components of the sum of the two smaller cores. -/
noncomputable def sumCount (M : CircleModel F) : ℕ := Nat.card (ConnectedComponents (M.A 0 + M.A 1 : Set (AddCircle M.N)))

/-! ### Sanity pass -/

/-- At the boundary `α = 1/4` the circumference is `4`, so `above_four` correctly excludes it. -/
example (N α : ℝ) (h : N * α = 1) (hα : α = 1 / 4) : N = 4 := by subst hα; linarith

end BridgePlan
