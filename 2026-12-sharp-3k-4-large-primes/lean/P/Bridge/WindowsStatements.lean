import P.Bridge.Interfaces

/-!
# Block `Windows` (§4, l.487–789): statements

Hypothesis: a `GoodLimit` (output of §3). See `P/Bridge/Windows/`.
-/

open Finset Filter Topology MeasureTheory
open scoped Pointwise

namespace BridgePlan

open LowDensity

variable {F : FailSeq}

/-- **4.1** (l.500–540): above four no character puts both smaller cores in windows of length `2α`. -/
abbrev no_windows_above_fourStatement : Prop :=
  ∀ {F : FailSeq} (hG : GoodLimit F) (hα : hG.α < 1 / 4) (χ : Character hG.L.G),
    ¬ (InWindow (χ.χ '' hG.Cr.core 0) (2 * hG.α) ∧ InWindow (χ.χ '' hG.Cr.core 1) (2 * hG.α))

/-- **4.2–4.7** (l.541–789): at four no character puts the three cores in closed semicircles. -/
abbrev no_semicircles_at_fourStatement (F : FailSeq) : Prop :=
  ∀ (hG : GoodLimit F) (hα : hG.α = 1 / 4) (χ : Character hG.L.G),
    ¬ ∀ i : Fin 3, InWindow (χ.χ '' hG.Cr.core i) (1 / 2)

/-! ### Sanity pass -/

/-- Windows of length `≥ 1` are trivial, so the statements only have content for lengths `< 1`
(here `2α ≤ 1/2` and `1/2`). -/
example (S : Set UnitAddCircle) : InWindow S 1 := by
  refine ⟨0, fun x _ => ?_⟩
  obtain ⟨y, rfl⟩ := QuotientAddGroup.mk_surjective x
  refine ⟨Int.fract y, ⟨Int.fract_nonneg y, by linarith [Int.fract_lt_one y]⟩, ?_⟩
  rw [Int.fract, AddCircle.coe_sub]
  have : ((⌊y⌋ : ℝ) : UnitAddCircle) = 0 := by
    rw [show ((⌊y⌋ : ℤ) : ℝ) = (⌊y⌋ : ℤ) • (1 : ℝ) by simp]
    exact (AddCircle.coe_eq_zero_iff (p := (1:ℝ))).2 ⟨⌊y⌋, rfl⟩
  simp [this]

end BridgePlan
