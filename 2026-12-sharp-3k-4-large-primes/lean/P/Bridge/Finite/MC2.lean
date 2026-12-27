import P.Bridge.Finite.MC1

/-!
# The missing class: the points of `Z`, and all choices inner

For `y ∈ Q ∖ {0}` the class `q − y` has one hole; the choice is *inner* if `q − y + m ∈ T`
(then the hole is `q − y` for `y < q`, `q − y + 2m` for `y > q`) and *outer* otherwise (hole
`q − y + m`). `MC.zcases`: every point of `Z` is `−q`, `−q − m`, or the point of some `y`.
`MC.inner_false`: if every choice is inner, `Z + q ⊆ [0, m − 1]` and `X ⊆ [0, m − 1]`, so two
`1`-diameters sum to `2m − 2 < p`, against block B1's `diam_pair` (`DiamPairHyp`, Lemma 2.11(i)).
-/

open Finset
open scoped Pointwise

namespace BridgePlan.Finite

open LowDensity

set_option linter.unusedSectionVars false

variable {p : ℕ} [Fact p.Prime]

variable (p) in
/-- Block B1's `diam_pair` (auxiliary statement, Lemma 2.11(i)) as a named hypothesis. -/
def DiamPairHyp : Prop :=
  ∀ A B C : Finset (ZMod p), Extremal A B C → ∀ d : ZMod p, d ≠ 0 → ∀ n m : ℕ,
    DiamLE d B n → DiamLE d C m → p ≤ n + m

namespace MC

variable {X Y Z : Finset (ZMod p)} {A B : Finset ℤ} {m : ℤ} (h : MC X Y Z A B m)
include h

/-- A class `w ∉ P`, `w ≠ q`: one representative in `T`. -/
theorem class_rep {q : ℤ} (hq0 : 0 ≤ q) (hqm : q < m) (hqD : q ∉ resid (A + B) m)
    (hDall : ∀ s, 0 ≤ s → s < m → s ≠ q → s ∈ resid (A + B) m) {w : ℤ} (hw0 : 0 ≤ w)
    (hw1 : w < m) (hwq : w ≠ q) : w ∈ A + B ∨ w + m ∈ A + B := by
  obtain ⟨s, hs, es⟩ := mem_resid.1 (hDall w hw0 hw1 hwq)
  have hsb := h.T_bd hs
  have hm := h.mpos
  by_cases hsm : s < m
  · left; rw [Int.emod_eq_of_lt hsb.1 hsm] at es; rw [← es]; exact hs
  · right
    have e1 : (s - m) % m = s - m := Int.emod_eq_of_lt (by omega) (by omega)
    have e2 : (s - m) % m = s % m := by
      rw [Int.sub_emod, Int.emod_self, sub_zero, Int.emod_emod_of_dvd _ (dvd_refl m)]
    have : s % m = s - m := by omega
    rw [this] at es
    rw [show w + m = s by omega]; exact hs

theorem point_outer {q : ℤ} (hq0 : 0 ≤ q) (hqm : q < m) {y : ℤ} (hy1 : 1 ≤ y) (hym : y < m)
    (hout : q - y + m ∉ A + B) : ((y : ZMod p) - m - q) ∈ Z := by
  have := h.hole (t := q - y + m) (by omega) (by omega) hout
  convert this using 1; push_cast; ring

theorem point_inner_lt {q : ℤ} (hq0 : 0 ≤ q) (hqm : q < m) (hqD : q ∉ resid (A + B) m)
    {y : ℤ} (hyB : y ∈ resid B m) (hy1 : 1 ≤ y) (hyq : y < q) (hin : q - y + m ∈ A + B) :
    ((y : ZMod p) - q) ∈ Z := by
  have hwP : q - y ∉ resid A m := by
    rw [h.comp hq0 hqm hqD (by omega) (by omega), sub_sub_cancel,
      Int.emod_eq_of_lt (by omega) (by omega)]
    exact not_not.2 hyB
  have hwT : q - y ∉ A + B := fun hT => h.hdb (by omega) (by omega) hwP ⟨hT, hin⟩
  have := h.hole (t := q - y) (by omega) (by omega) hwT
  convert this using 1; push_cast; ring

theorem point_inner_gt {q : ℤ} (hq0 : 0 ≤ q) (hqm : q < m) (hqD : q ∉ resid (A + B) m)
    {y : ℤ} (hyB : y ∈ resid B m) (hyq : q < y) (hym : y < m) (hin : q - y + m ∈ A + B) :
    ((y : ZMod p) - 2 * m - q) ∈ Z := by
  have hwP : q - y + m ∉ resid A m := by
    rw [h.comp hq0 hqm hqD (by omega) (by omega),
      show q - (q - y + m) = y - m by ring, Int.sub_emod, Int.emod_self, sub_zero,
      Int.emod_emod_of_dvd _ (dvd_refl m), Int.emod_eq_of_lt (by omega) hym]
    exact not_not.2 hyB
  have hwT : q - y + m + m ∉ A + B := fun hT => h.hdb (by omega) (by omega) hwP ⟨hin, hT⟩
  have := h.hole (t := q - y + m + m) (by omega) (by omega) hwT
  convert this using 1; push_cast; ring

/-- **The points of `Z`.** -/
theorem zcases {q : ℤ} (hq0 : 0 ≤ q) (hqm : q < m) (hqD : q ∉ resid (A + B) m)
    (hDall : ∀ s, 0 ≤ s → s < m → s ≠ q → s ∈ resid (A + B) m) {z : ZMod p} (hz : z ∈ Z) :
    z = -(q : ZMod p) ∨ z = -((q : ZMod p) + m) ∨
      ∃ y ∈ resid B m, 1 ≤ y ∧ y < m ∧
        ((q - y + m ∉ A + B ∧ z = (y : ZMod p) - m - q) ∨
          (q - y + m ∈ A + B ∧ y < q ∧ z = (y : ZMod p) - q) ∨
          (q - y + m ∈ A + B ∧ q < y ∧ z = (y : ZMod p) - 2 * m - q)) := by
  have hm := h.mpos
  obtain ⟨t, ht0, ht1, htT, rfl⟩ := h.zhole hz
  -- the class of `t`
  obtain ⟨w, hw0, hw1, ht⟩ : ∃ w, 0 ≤ w ∧ w < m ∧ (t = w ∨ t = w + m) := by
    by_cases htm : t < m
    · exact ⟨t, ht0, htm, Or.inl rfl⟩
    · exact ⟨t - m, by omega, by omega, Or.inr (by ring)⟩
  have hwP : w ∉ resid A m := by
    intro hwP
    have hwA : w ∈ A := (h.memP hw0 hw1).1 hwP
    rcases ht with rfl | rfl
    · exact htT (by simpa using add_mem_add hwA h.wd.h0B)
    · exact htT (add_mem_add hwA h.wd.hmB)
  by_cases hwq : w = q
  · rcases ht with rfl | rfl
    · left; rw [hwq]
    · right; left; rw [hwq]; push_cast; ring
  · right; right
    have hyQ := (not_iff_not.2 (h.comp hq0 hqm hqD hw0 hw1)).1 hwP
    push Not at hyQ
    have hrep := h.class_rep hq0 hqm hqD hDall hw0 hw1 hwq
    have hw0' : w ≠ 0 := fun h0 => hwP (by rw [h0]; exact h.wd.zeroP)
    rcases lt_or_gt_of_ne hwq with hwlt | hwgt
    · -- `y = q − w < q`
      have hy : (q - w) % m = q - w := Int.emod_eq_of_lt (by omega) (by omega)
      rw [hy] at hyQ
      refine ⟨q - w, hyQ, by omega, by omega, ?_⟩
      rw [show q - (q - w) + m = w + m by ring]
      rcases ht with e | e
      · rw [e] at htT ⊢
        have hin : w + m ∈ A + B := hrep.resolve_left htT
        right; left; refine ⟨hin, by omega, ?_⟩; push_cast; ring
      · rw [e] at htT ⊢
        left; refine ⟨htT, ?_⟩; push_cast; ring
    · -- `y = q − w + m > q`
      have hy : (q - w) % m = q - w + m := by
        have e1 : (q - w + m) % m = q - w + m := Int.emod_eq_of_lt (by omega) (by omega)
        have e2 : (q - w + m) % m = (q - w) % m := Int.add_emod_right _ _
        omega
      rw [hy] at hyQ
      refine ⟨q - w + m, hyQ, by omega, by omega, ?_⟩
      rw [show q - (q - w + m) + m = w by ring]
      rcases ht with e | e
      · rw [e] at htT ⊢
        left; refine ⟨htT, ?_⟩; push_cast; ring
      · rw [e] at htT ⊢
        have hin : w ∈ A + B := hrep.resolve_right htT
        right; right; refine ⟨hin, by omega, ?_⟩; push_cast; ring

/-- **All choices inner is impossible.** -/
theorem inner_false (hDP : DiamPairHyp p) {q : ℤ} (hq0 : 0 ≤ q) (hqm : q < m)
    (hqD : q ∉ resid (A + B) m) (hDall : ∀ s, 0 ≤ s → s < m → s ≠ q → s ∈ resid (A + B) m)
    (hin : ∀ y ∈ resid B m, 1 ≤ y → q - y + m ∈ A + B) : False := by
  have hm := h.mpos
  have hp := h.hp
  have hpc : 2 * (m : ZMod p) - 1 = 0 := by
    have : ((2 * m - 1 : ℤ) : ZMod p) = 0 := by rw [← hp]; simp
    push_cast at this; exact this
  have hZcov : DiamLE 1 Z (m - 1).toNat := by
    refine ⟨-(q : ZMod p), m.toNat, by omega, fun z hz => ?_⟩
    rw [mem_image]
    rcases h.zcases hq0 hqm hqD hDall hz with rfl | rfl | ⟨y, hyB, hy1, hym, hc⟩
    · exact ⟨0, mem_range.2 (by omega), by simp⟩
    · refine ⟨(m - 1).toNat, mem_range.2 (by omega), ?_⟩
      rw [show (((m - 1).toNat : ℕ) : ZMod p) = ((m - 1 : ℤ) : ZMod p) by
        rw [← Int.cast_natCast, Int.toNat_of_nonneg (by omega)]]
      push_cast
      linear_combination hpc
    · rcases hc with ⟨hout, -⟩ | ⟨-, hyq, rfl⟩ | ⟨-, hyq, rfl⟩
      · exact absurd (hin y hyB hy1) hout
      · refine ⟨y.toNat, mem_range.2 (by omega), ?_⟩
        rw [show ((y.toNat : ℕ) : ZMod p) = ((y : ℤ) : ZMod p) by
          rw [← Int.cast_natCast, Int.toNat_of_nonneg (by omega)]]
        ring
      · refine ⟨(y - 1).toNat, mem_range.2 (by omega), ?_⟩
        rw [show (((y - 1).toNat : ℕ) : ZMod p) = ((y - 1 : ℤ) : ZMod p) by
          rw [← Int.cast_natCast, Int.toNat_of_nonneg (by omega)]]
        push_cast
        linear_combination hpc
  have hXcov : DiamLE 1 X (m - 1).toNat := by
    refine ⟨0, m.toNat, by omega, fun x hx => ?_⟩
    rw [← h.hA.1] at hx
    obtain ⟨a, ha, rfl⟩ := mem_image.1 hx
    have := h.wd.hA a ha
    refine mem_image.2 ⟨a.toNat, mem_range.2 (by omega), ?_⟩
    rw [show ((a.toNat : ℕ) : ZMod p) = ((a : ℤ) : ZMod p) by
      rw [← Int.cast_natCast, Int.toNat_of_nonneg this.1]]
    ring
  have := hDP Y X Z h.ext.swap12 1 one_ne_zero _ _ hXcov hZcov
  omega

end MC

end BridgePlan.Finite
