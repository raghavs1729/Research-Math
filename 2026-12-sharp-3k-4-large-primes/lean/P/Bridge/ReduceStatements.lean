import P.Bridge.Interfaces

/-!
# From a `GoodLimit` to a `CircleModel`

The reduction uses the window exclusions from `WindowsStatements.lean` as hypotheses.
See `P/Bridge/Reduce/` for the proofs.
-/

open Finset Filter Topology MeasureTheory
open scoped Pointwise

namespace BridgePlan

open LowDensity

variable {F : FailSeq}

/-- The window exclusions of §4 as one hypothesis: above four for the two smaller cores with length
`2α`, at four for all three cores with length `1/2`. -/
def NoCoreWindows (hG : GoodLimit F) : Prop :=
  ∀ χ : Character hG.L.G, ¬ ∀ i : Fin 3, Constrained hG.α i → InWindow (χ.χ '' hG.Cr.core i) (2 * hG.α)

/-! ### Sanity pass -/

/-- `winding_sections` needs a nonzero function: with all `f = 0` the set is empty. -/
example : {t : UnitAddCircle × UnitAddCircle |
      let g : Fin 3 → ℝ := ![(0 : ℝ), 0, 0]
      0 < g 0 + g 1 + g 2 ∧ ∀ i, 0 < g 0 + g 1 + g 2 + g i} = ∅ := by
  ext _; simp

end BridgePlan
