import Mathlib.Tactic

/-!
# 6.4, Step 3: the arithmetic after Kneser (paper w5-contact.tex, Lemma classify, Step 3)

If `u ≤ i h`, `v ≤ j h` (`u, v ≥ 1`), `P + Q = 3` and `(i + j − 1) h ≤ min (P u, Q v)`, then
`(i, j) ∈ {(1,1), (1,2), (2,1), (2,2)}`, and outside `(1,1)` equality holds throughout:
`u = i h`, `v = j h`, `(i + j − 1) h = P u = Q v`.
-/

namespace BridgePlan.Contact

theorem kneser_arith {i j h : ℕ} {u v P Q : ℝ} (hi : 1 ≤ i) (hj : 1 ≤ j) (hh : 1 ≤ h)
    (hu1 : 1 ≤ u) (hv1 : 1 ≤ v) (hu : u ≤ i * h) (hv : v ≤ j * h) (hPQ : P + Q = 3)
    (hP : ((i : ℝ) + j - 1) * h ≤ P * u) (hQ : ((i : ℝ) + j - 1) * h ≤ Q * v) :
    (i ≤ 2 ∧ j ≤ 2) ∧ ((i, j) ≠ (1, 1) →
      u = i * h ∧ v = j * h ∧ ((i : ℝ) + j - 1) * h = P * u ∧ ((i : ℝ) + j - 1) * h = Q * v) := by
  set S : ℝ := ((i : ℝ) + j - 1) * h
  have hi' : (1 : ℝ) ≤ i := by exact_mod_cast hi
  have hj' : (1 : ℝ) ≤ j := by exact_mod_cast hj
  have hh' : (1 : ℝ) ≤ h := by exact_mod_cast hh
  have hu0 : 0 ≤ u := by linarith
  have hv0 : 0 ≤ v := by linarith
  have hh0 : (0 : ℝ) < h := by linarith
  have hpos : (0 : ℝ) < u + v := by linarith
  -- `S (u + v) ≤ 3 u v`
  have h1 : S * (u + v) ≤ 3 * u * v := by
    have a := mul_le_mul_of_nonneg_right hP hv0
    have b := mul_le_mul_of_nonneg_right hQ hu0
    have : P * u * v + Q * v * u = (P + Q) * u * v := by ring
    rw [hPQ] at this
    nlinarith
  -- `(i + j) u v ≤ i j h (u + v)`
  have huv : ((i : ℝ) + j) * u * v ≤ i * j * h * (u + v) := by
    have a : (i : ℝ) * u * v ≤ i * u * (j * h) :=
      mul_le_mul_of_nonneg_left hv (by positivity)
    have b : (j : ℝ) * v * u ≤ j * v * (i * h) :=
      mul_le_mul_of_nonneg_left hu (by positivity)
    nlinarith
  have hij : ((i : ℝ) + j - 1) * (i + j) ≤ 3 * i * j := by
    have c : ((i : ℝ) + j - 1) * (i + j) * (h * (u + v)) ≤ 3 * i * j * (h * (u + v)) := by
      have : S * (u + v) * (i + j) ≤ 3 * u * v * (i + j) :=
        mul_le_mul_of_nonneg_right h1 (by linarith)
      simp only [S] at this
      nlinarith
    exact le_of_mul_le_mul_right c (by positivity)
  have hbound : i ≤ 2 ∧ j ≤ 2 := by
    have h2 : ((i : ℤ) + j - 1) * (i + j) ≤ 3 * i * j := by exact_mod_cast hij
    have hi1 : (1 : ℤ) ≤ i := by exact_mod_cast hi
    have hj1 : (1 : ℤ) ≤ j := by exact_mod_cast hj
    constructor
    · by_contra hc
      have : (3 : ℤ) ≤ i := by omega
      nlinarith [sq_nonneg ((i : ℤ) - j), mul_nonneg (show (0:ℤ) ≤ i - 3 by omega)
        (show (0:ℤ) ≤ j - 1 by omega)]
    · by_contra hc
      have : (3 : ℤ) ≤ j := by omega
      nlinarith [sq_nonneg ((i : ℤ) - j), mul_nonneg (show (0:ℤ) ≤ j - 3 by omega)
        (show (0:ℤ) ≤ i - 1 by omega)]
  refine ⟨hbound, fun hne => ?_⟩
  have heq : ((i : ℝ) + j - 1) * (i + j) = 3 * i * j := by
    obtain ⟨hi2, hj2⟩ := hbound
    interval_cases i <;> interval_cases j <;> simp_all <;> norm_num
  -- `i j h (u + v) ≤ (i + j) u v`, hence equality
  have h3 : (i : ℝ) * j * h * (u + v) ≤ (i + j) * u * v := by
    have : S * (u + v) * (i + j) ≤ 3 * u * v * (i + j) :=
      mul_le_mul_of_nonneg_right h1 (by linarith)
    have e : S * (i + j) = 3 * i * j * h := by simp only [S]; rw [← heq]; ring
    nlinarith
  set α := (i : ℝ) * h - u
  set β := (j : ℝ) * h - v
  have hα : 0 ≤ α := by simp only [α]; linarith
  have hβ : 0 ≤ β := by simp only [β]; linarith
  have e1 : (i : ℝ) * i * h * β + j * j * h * α ≤ (i + j) * α * β := by
    have : ((i : ℝ) + j) * u * v - i * j * h * (u + v) =
        (i + j) * α * β - i * i * h * β - j * j * h * α := by simp only [α, β]; ring
    linarith
  have hβle : β ≤ j * h := by simp only [β]; linarith
  have hαle : α ≤ i * h := by simp only [α]; linarith
  have e2 : (i : ℝ) * β ≤ j * α := by
    have a : ((i : ℝ) + j) * α * β ≤ (i + j) * α * (j * h) :=
      mul_le_mul_of_nonneg_left hβle (by positivity)
    have b : (i : ℝ) * h * (i * β) ≤ i * h * (j * α) := by nlinarith
    exact le_of_mul_le_mul_left b (by positivity)
  have e3 : (j : ℝ) * α ≤ i * β := by
    have a : ((i : ℝ) + j) * α * β ≤ (i + j) * (i * h) * β :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hαle (by positivity)) hβ
    have b : (j : ℝ) * h * (j * α) ≤ j * h * (i * β) := by nlinarith
    exact le_of_mul_le_mul_left b (by positivity)
  have hαβ : (i : ℝ) * β = j * α := le_antisymm e2 e3
  have hα0 : α = 0 := by
    by_contra hne0
    have hαp : 0 < α := lt_of_le_of_ne hα (Ne.symm hne0)
    -- multiply `e1` by `i` and substitute `i β = j α`
    have a : (i : ℝ) * (i * i * h * β + j * j * h * α) ≤ i * ((i + j) * α * β) :=
      mul_le_mul_of_nonneg_left e1 (by positivity)
    have b : (j : ℝ) * α * (i * h * (i + j)) ≤ j * α * ((i + j) * α) := by
      have e : (i : ℝ) * (i * i * h * β + j * j * h * α) = j * α * (i * h * (i + j)) := by
        have : (i : ℝ) * (i * i * h * β) = i * i * h * (i * β) := by ring
        rw [mul_add, this, hαβ]; ring
      have e' : (i : ℝ) * ((i + j) * α * β) = j * α * ((i + j) * α) := by
        have : (i : ℝ) * ((i + j) * α * β) = (i + j) * α * (i * β) := by ring
        rw [this, hαβ]; ring
      rw [← e, ← e']; exact a
    have c : (i : ℝ) * h * (i + j) ≤ (i + j) * α := le_of_mul_le_mul_left b (by positivity)
    have d : (i : ℝ) * h ≤ α := by
      have : (0 : ℝ) < i + j := by linarith
      nlinarith
    simp only [α] at d
    linarith
  have hβ0 : β = 0 := by
    rw [hα0, mul_zero] at hαβ
    rcases mul_eq_zero.1 hαβ with h0 | h0
    · linarith
    · exact h0
  have hu' : u = i * h := by simp only [α] at hα0; linarith
  have hv' : v = j * h := by simp only [β] at hβ0; linarith
  refine ⟨hu', hv', ?_, ?_⟩
  · by_contra hne'
    have hlt : S < P * u := lt_of_le_of_ne hP hne'
    have a : S * v < P * u * v := mul_lt_mul_of_pos_right hlt (by linarith)
    have b := mul_le_mul_of_nonneg_right hQ hu0
    have e : S * (i + j) = 3 * i * j * h := by simp only [S]; rw [← heq]; ring
    have : S * (u + v) < 3 * u * v := by
      have : P * u * v + Q * v * u = (P + Q) * u * v := by ring
      rw [hPQ] at this; nlinarith
    rw [hu', hv'] at this
    nlinarith
  · by_contra hne'
    have hlt : S < Q * v := lt_of_le_of_ne hQ hne'
    have a : S * u < Q * v * u := mul_lt_mul_of_pos_right hlt (by linarith)
    have b := mul_le_mul_of_nonneg_right hP hv0
    have e : S * (i + j) = 3 * i * j * h := by simp only [S]; rw [← heq]; ring
    have : S * (u + v) < 3 * u * v := by
      have : P * u * v + Q * v * u = (P + Q) * u * v := by ring
      rw [hPQ] at this; nlinarith
    rw [hu', hv'] at this
    nlinarith

end BridgePlan.Contact
