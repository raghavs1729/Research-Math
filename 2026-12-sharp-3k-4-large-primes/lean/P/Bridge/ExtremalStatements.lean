import P.Bridge.Interfaces

/-!
# Extremal failures

The statements below use the definitions of the trio problem. The proofs are in
`P/Bridge/Extremal/`. The examples check degenerate cases.
-/

open Finset Filter
open scoped Pointwise

namespace BridgePlan

open LowDensity

variable {p : ℕ} [Fact p.Prime]

/-! ### Sanity pass (degenerate cases), all proved -/

/-- An empty side is never admissible, so `Extremal` excludes empty sets. -/
example (B C : Finset (ZMod p)) : ¬ Admissible ∅ B C := by
  rintro ⟨h, -⟩; simp at h

/-- Largest case: every set has `d`-diameter at most `p − 1` (the whole group is one progression), so
`diam_pair'` has content only for smaller diameters; check this trivial cover. -/
example (d : ZMod p) (hd : d ≠ 0) (X : Finset (ZMod p)) : DiamLE d X (p - 1) := by
  refine ⟨0, p, ?_, ?_⟩
  · have : 1 ≤ p := (Fact.out : p.Prime).one_lt.le
    push_cast [Nat.cast_sub this]; linarith
  · intro x _
    simp only [Finset.mem_image, Finset.mem_range]
    have hdu : IsUnit d := Ne.isUnit hd
    refine ⟨(x * d⁻¹).val, ZMod.val_lt _, ?_⟩
    rw [ZMod.natCast_zmod_val, zero_add, mul_assoc, inv_mul_cancel₀ hd, mul_one]

/-- Equal sets: `no_earlier_containing_two'` with the old trio itself is excluded by `hr` (no strict
decrease), so it does not claim that an extremal trio is impossible. -/
example (A B C : Finset (ZMod p)) : ¬ (trioR A B C < trioR A B C) := lt_irrefl _

/-- Smallest case of the hypothesis of `int_3k4_diam'`: singletons have `s = 1 > 1 + 1 + 1 − 3 − δ`, so the
hypothesis fails and the statement is vacuous there (as in the paper, which needs size ≥ 2 + δ). -/
example : ¬ ((({0} + {0} : Finset ℤ)).card : ℤ) ≤ 1 + 1 + min 1 1 - 3 - 0 := by decide

end BridgePlan
