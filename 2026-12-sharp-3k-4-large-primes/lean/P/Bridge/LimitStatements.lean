import P.Bridge.HalfTurnStatements

/-!
# Block `Limit` (§3, l.299–486): statements

Compactness along the fixed ultrafilter `Uf`. The output is
`Nonempty (GoodLimit F)`. See `P/Bridge/Limit/`.
-/

open Finset Filter Topology MeasureTheory
open scoped Pointwise

namespace BridgePlan

open LowDensity

/-- **§3 output** (3.4–3.8: periods, regularity, FIRSTEXIT, trace identities). -/
abbrev goodLimit_existsStatement : Prop :=
  ∀ (F : FailSeq) (hHT : ∀ F' : FailSeq, ¬ HalfTurn F'),
    Nonempty (GoodLimit F)

/-! ### Sanity pass -/

/-- `LittleO` is not vacuous: the constant `1` is not `o(0)`. -/
example : ¬ LittleO (fun _ => (1 : ℝ)) (fun _ => 0) := by
  intro h
  have := (h 1 one_pos).exists
  obtain ⟨n, hn⟩ := this
  norm_num at hn

end BridgePlan
