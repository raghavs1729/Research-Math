import P.Bridge.HalfB.Defs
import P.Bridge.HalfB.Symm
import P.Bridge.HalfB.Sizes

/-!
# Block `HalfB`: extremality facts in normalized coordinates

* `extremal_saturated`: every side of an extremal failure is saturated (LARGEPRIMES §1; lowdensity
  `Extremal.saturated`, `Density.lean`).
* `sat_lift`: the same in the coordinates of a lift (`HalfAI.LiftCfg.IsLiftOf`): a position
  `0 ≤ s < p` missing from `S i` has `a ∈ S j`, `b ∈ S k` with `s + a + b ≡ q (mod p)`. This is the
  "by saturation" of QUARTERTRANSFER l.77, TAILPRICE l.18, HALFTURN l.22, LIMITFORMS l.47.

All proved, no hypotheses.
-/

open Finset
open scoped Pointwise

namespace BridgePlan.HalfB

open LowDensity

variable {p : ℕ} [Fact p.Prime]

set_option linter.unusedSectionVars false

theorem delta_le_one (r : ℤ) (X Y Z : Finset (ZMod p)) : delta r X Y Z ≤ 1 := by
  unfold delta; split_ifs <;> norm_num

/-- Saturation of the first side (lowdensity `Extremal.saturated`). -/
theorem extremal_saturated {A B C : Finset (ZMod p)} (h : Extremal A B C)
    (x : ZMod p) (hx : x ∉ A) : ∃ b ∈ B, ∃ c ∈ C, x + b + c = 0 := by
  classical
  by_contra hno
  push Not at hno
  obtain ⟨⟨hA, hB, hC, hav, cA, cB, cC⟩, hns⟩ := h.bad
  have hcard : ((insert x A).card : ℤ) = A.card + 1 := by
    rw [Finset.card_insert_of_notMem hx]; push_cast; ring
  have hr : trioR (insert x A) B C = trioR A B C - 1 := by
    unfold trioR; rw [hcard]; ring
  have bad : Bad (insert x A) B C := by
    refine ⟨⟨Finset.insert_nonempty _ _, hB, hC, ?_, ?_, ?_, ?_⟩, ?_⟩
    · intro a ha b hb c hc
      rcases Finset.mem_insert.mp ha with rfl | ha
      · exact hno b hb c hc
      · exact hav a ha b hb c hc
    · have := delta_le_one (trioR (insert x A) B C) (insert x A) B C
      have := delta_nonneg (trioR A B C) A B C
      linarith
    · have := delta_le_one (trioR (insert x A) B C) B (insert x A) C
      have := delta_nonneg (trioR A B C) B A C
      linarith
    · have := delta_le_one (trioR (insert x A) B C) C (insert x A) B
      have := delta_nonneg (trioR A B C) C A B
      linarith
    · intro s
      apply hns
      rw [hr] at s
      obtain ⟨d, hd, ⟨a, n, hn, ha⟩, ⟨b, m, hm, hb⟩, ⟨c, k, hk, hc⟩⟩ := s
      exact ⟨d, hd, ⟨a, n, by linarith, (Finset.subset_insert x A).trans ha⟩,
        ⟨b, m, by linarith, hb⟩, ⟨c, k, by linarith, hc⟩⟩
  have := h.least _ _ _ bad
  linarith

/-- Saturation of every side, with the partners in cyclic order. -/
theorem extremal_saturated_side {A B C : Finset (ZMod p)} (h : Extremal A B C) (i : Fin 3)
    (x : ZMod p) (hx : x ∉ side A B C i) :
    ∃ y ∈ side A B C (j3 i), ∃ z ∈ side A B C (k3 i), x + y + z = 0 := by
  fin_cases i
  · exact extremal_saturated h x hx
  · exact extremal_saturated (extremal_rot h) x hx
  · exact extremal_saturated (extremal_rot (extremal_rot h)) x hx

/-- Two integers in `[0, p)` with the same residue are equal. -/
theorem eq_of_cast_eq {s s' : ℤ} (h0 : 0 ≤ s) (hp : s < p) (h0' : 0 ≤ s') (hp' : s' < p)
    (h : (s : ZMod p) = s') : s = s' := by
  rw [ZMod.intCast_eq_intCast_iff_dvd_sub] at h
  obtain ⟨k, hk⟩ := h
  have : k = 0 := by
    by_contra hk0
    rcases lt_or_gt_of_ne hk0 with hk1 | hk1
    · have : (p : ℤ) * k ≤ -p := by nlinarith
      omega
    · have : (p : ℤ) ≤ p * k := by nlinarith
      omega
  subst this; omega

/-- **Saturation in a lift.** -/
theorem sat_lift {A B C : Finset (ZMod p)} (h : Extremal A B C) (c : HalfAI.LiftCfg p)
    (hl : c.IsLiftOf (side A B C)) (i : Fin 3) (s : ℤ) (hs0 : 0 ≤ s) (hsp : s < p)
    (hns : s ∉ c.S i) :
    ∃ a ∈ c.S (j3 i), ∃ b ∈ c.S (k3 i), (p : ℤ) ∣ s + a + b - c.q := by
  obtain ⟨d, hd, t, hX, hsum⟩ := hl
  have hx : d * (s : ZMod p) + t i ∉ side A B C i := by
    rw [hX i]
    simp only [Finset.mem_image, not_exists, not_and]
    intro s' hs' he
    have hs'b := c.sub i s' hs'
    have : (s' : ZMod p) = s := mul_left_cancel₀ hd (add_right_cancel he)
    have := eq_of_cast_eq hs'b.1 (lt_of_le_of_lt hs'b.2 (c.L_lt i)) hs0 hsp this
    exact hns (this ▸ hs')
  obtain ⟨y, hy, z, hz, hxyz⟩ := extremal_saturated_side h i _ hx
  rw [hX] at hy hz
  obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hy
  obtain ⟨b, hb, rfl⟩ := Finset.mem_image.1 hz
  refine ⟨a, ha, b, hb, ?_⟩
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
  have key : d * ((s + a + b - c.q : ℤ) : ZMod p) = 0 := by
    push_cast
    fin_cases i <;> simp only [j3, k3, Fin.isValue, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
      Fin.reduceAdd] at hxyz ⊢ <;> linear_combination hxyz - hsum
  exact (mul_eq_zero.1 key).resolve_left hd

end BridgePlan.HalfB
