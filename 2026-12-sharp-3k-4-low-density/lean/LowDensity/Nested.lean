/-
Nested-support inequality (step S17 of PROOF-OUTLINE; the working note SHELL, display (5)).
A real function of total mass 1 supported on `Out`, with mass at least `v ≤ 1` on `In ⊆ Out`,
where `|In| ≤ W < H` and `|Out| ≤ H`, satisfies  H ‖f‖² ≥ 1 + (vH − W)₊² / (W (H − W)).
The sizes are allowed to be over-estimated, as in the note.
-/
import Mathlib

open Finset

namespace LowDensity

theorem nested_support {ι : Type*} [Fintype ι] [DecidableEq ι] (f : ι → ℝ)
    (In Out : Finset ι) (hsub : In ⊆ Out) (hsupp : ∀ x, x ∉ Out → f x = 0)
    (hmass : ∑ x, f x = 1) (v W H : ℝ) (hv : v ≤ ∑ x ∈ In, f x) (hv1 : v ≤ 1)
    (hW : 0 < W) (hWH : W < H) (hIn : (In.card : ℝ) ≤ W) (hOut : (Out.card : ℝ) ≤ H) :
    1 + (max 0 (v * H - W)) ^ 2 / (W * (H - W)) ≤ H * ∑ x, f x ^ 2 := by
  classical
  set S := ∑ x, f x ^ 2 with hS
  set m := ∑ x ∈ In, f x with hm
  have hS0 : 0 ≤ S := Finset.sum_nonneg (fun x _ => sq_nonneg (f x))
  have key : ∀ l : ℝ, 0 ≤ l → l ≤ 1 → 0 ≤ v + l * (1 - v) →
      (v + l * (1 - v)) ^ 2 ≤ S * (W + l ^ 2 * (H - W)) := by
    intro l hl0 hl1 hB
    set φ : ι → ℝ := fun x => if x ∈ In then 1 else if x ∈ Out then l else 0 with hφ
    have h1 : ∑ x, f x * φ x = (1 - l) * m + l := by
      have : ∀ x, f x * φ x = (1 - l) * (if x ∈ In then f x else 0) + l * f x := by
        intro x
        simp only [hφ]
        by_cases hx : x ∈ In
        · simp [hx]; ring
        · by_cases hx' : x ∈ Out
          · simp [hx, hx']; ring
          · simp [hx, hx', hsupp x hx']
      rw [Finset.sum_congr rfl (fun x _ => this x), Finset.sum_add_distrib, ← Finset.mul_sum,
        ← Finset.mul_sum, hmass, Finset.sum_ite_mem, Finset.univ_inter]
      ring
    have h2 : ∑ x, φ x ^ 2 = (1 - l ^ 2) * In.card + l ^ 2 * Out.card := by
      have : ∀ x, φ x ^ 2 = (1 - l ^ 2) * (if x ∈ In then (1:ℝ) else 0)
          + l ^ 2 * (if x ∈ Out then (1:ℝ) else 0) := by
        intro x
        simp only [hφ]
        by_cases hx : x ∈ In
        · simp [hx, hsub hx]
        · by_cases hx' : x ∈ Out
          · simp [hx, hx']
          · simp [hx, hx']
      rw [Finset.sum_congr rfl (fun x _ => this x), Finset.sum_add_distrib, ← Finset.mul_sum,
        ← Finset.mul_sum, Finset.sum_ite_mem, Finset.sum_ite_mem, Finset.univ_inter,
        Finset.univ_inter]
      simp
    have cs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ f φ
    rw [h1, h2] at cs
    have hl2 : l ^ 2 ≤ 1 := by nlinarith
    have hQ : (1 - l ^ 2) * In.card + l ^ 2 * Out.card ≤ W + l ^ 2 * (H - W) := by
      nlinarith [mul_le_mul_of_nonneg_left hIn (sub_nonneg.2 hl2),
        mul_le_mul_of_nonneg_left hOut (sq_nonneg l)]
    have hA : v + l * (1 - v) ≤ (1 - l) * m + l := by nlinarith
    calc (v + l * (1 - v)) ^ 2 ≤ ((1 - l) * m + l) ^ 2 := by nlinarith
      _ ≤ S * ((1 - l ^ 2) * In.card + l ^ 2 * Out.card) := cs
      _ ≤ S * (W + l ^ 2 * (H - W)) := mul_le_mul_of_nonneg_left hQ hS0
  have hHW : 0 < H - W := sub_pos.2 hWH
  rcases le_or_gt (v * H) W with hc | hc
  · have := key 1 zero_le_one le_rfl (by linarith)
    rw [max_eq_left (by linarith)]
    simp
    nlinarith
  · have hv0 : 0 < v := by
      by_contra h
      rw [not_lt] at h
      nlinarith
    have hden : 0 < v * (H - W) := mul_pos hv0 hHW
    set l := W * (1 - v) / (v * (H - W)) with hl
    have hl0 : 0 ≤ l := div_nonneg (mul_nonneg hW.le (by linarith)) hden.le
    have hl1 : l ≤ 1 := by
      rw [hl, div_le_one hden]; nlinarith
    have hB : 0 ≤ v + l * (1 - v) := by nlinarith
    have k := key l hl0 hl1 hB
    have hD : 0 < W + l ^ 2 * (H - W) := by positivity
    rw [max_eq_right (by linarith)]
    have e : (1 + (v * H - W) ^ 2 / (W * (H - W))) * (W + l ^ 2 * (H - W))
        = H * (v + l * (1 - v)) ^ 2 := by
      rw [hl]; field_simp; ring
    have : (1 + (v * H - W) ^ 2 / (W * (H - W))) * (W + l ^ 2 * (H - W))
        ≤ (H * S) * (W + l ^ 2 * (H - W)) := by
      rw [e]; nlinarith [mul_le_mul_of_nonneg_left k (hW.trans hWH).le]
    exact le_of_mul_le_mul_right this hD

end LowDensity

#print axioms LowDensity.nested_support
