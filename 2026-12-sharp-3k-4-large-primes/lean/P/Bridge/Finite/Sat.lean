import P.Bridge.Finite.Perm
import P.Bridge.Finite.W4bHyps

/-!
# Saturation of an extremal failure (`SaturatedHyp`)

`|A + B| = p − |C|`: nothing can be added to `C` (an added point keeps the trio admissible and
unsolved with a smaller `r`, against `Extremal.least`). Ported from the low-density library
(`lowdensity/LowDensity/Density.lean`, `Extremal.saturated`, `Extremal.eq_negCompl`); input-free.
-/

open Finset
open scoped Pointwise

namespace BridgePlan.Finite

open LowDensity

variable {p : ℕ} [Fact p.Prime]

theorem delta_nonneg' (r : ℤ) (X Y Z : Finset (ZMod p)) : 0 ≤ delta r X Y Z := by
  unfold delta; split_ifs <;> norm_num

theorem delta_le_one' (r : ℤ) (X Y Z : Finset (ZMod p)) : delta r X Y Z ≤ 1 := by
  unfold delta; split_ifs <;> norm_num

/-- Nothing can be added to the first side of an extremal failure. -/
theorem extremal_saturated {A B C : Finset (ZMod p)} (h : Extremal A B C) (x : ZMod p) (hx : x ∉ A) :
    ∃ b ∈ B, ∃ c ∈ C, x + b + c = 0 := by
  classical
  by_contra hno
  push Not at hno
  obtain ⟨⟨hA, hB, hC, hav, cA, cB, cC⟩, hns⟩ := h.bad
  have hcard : ((insert x A).card : ℤ) = A.card + 1 := by
    rw [card_insert_of_notMem hx]; push_cast; ring
  have hr : trioR (insert x A) B C = trioR A B C - 1 := by
    unfold trioR; rw [hcard]; ring
  have bad : Bad (insert x A) B C := by
    refine ⟨⟨insert_nonempty _ _, hB, hC, ?_, ?_, ?_, ?_⟩, ?_⟩
    · intro a ha b hb c hc
      rcases mem_insert.mp ha with rfl | ha
      · exact hno b hb c hc
      · exact hav a ha b hb c hc
    · have := delta_le_one' (trioR (insert x A) B C) (insert x A) B C
      have := delta_nonneg' (trioR A B C) A B C
      linarith
    · have := delta_le_one' (trioR (insert x A) B C) B (insert x A) C
      have := delta_nonneg' (trioR A B C) B A C
      linarith
    · have := delta_le_one' (trioR (insert x A) B C) C (insert x A) B
      have := delta_nonneg' (trioR A B C) C A B
      linarith
    · intro s
      apply hns
      rw [hr] at s
      obtain ⟨d, hd, ⟨a, n, hn, ha⟩, ⟨b, m, hm, hb⟩, ⟨c, k, hk, hc⟩⟩ := s
      exact ⟨d, hd, ⟨a, n, by linarith, (subset_insert x A).trans ha⟩,
        ⟨b, m, by linarith, hb⟩, ⟨c, k, by linarith, hc⟩⟩
  have := h.least _ _ _ bad
  linarith

/-- **Saturation**: `|A + B| = p − |C|`. -/
theorem saturated_proof : SaturatedHyp p := by
  classical
  intro A B C h
  have hav := h.bad.1.2.2.2.1
  -- `C` is exactly `−(A + B)ᶜ`
  have hC : C = ((A + B)ᶜ).image (fun x => -x) := by
    apply Subset.antisymm
    · intro c hc
      rw [mem_image]
      refine ⟨-c, ?_, neg_neg c⟩
      rw [mem_compl]
      intro hx
      obtain ⟨a, ha, b, hb, e⟩ := mem_add.mp hx
      exact hav a ha b hb c hc (by linear_combination e)
    · intro x hx
      by_contra hxC
      have h' : Extremal C A B := h.swap23.swap12
      obtain ⟨a, ha, b, hb, e⟩ := extremal_saturated h' x hxC
      obtain ⟨y, hy, rfl⟩ := mem_image.mp hx
      rw [mem_compl] at hy
      apply hy
      have : a + b = y := by linear_combination e
      rw [← this]; exact add_mem_add ha hb
  rw [hC, card_image_of_injective _ neg_injective, card_compl, ZMod.card]
  have := card_le_univ (A + B)
  rw [ZMod.card] at this
  push_cast [this]; ring

end BridgePlan.Finite
