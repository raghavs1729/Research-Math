import Mathlib

/-!
# LibBundle/HahnDer — order valuation and coefficientwise derivations of Hahn series over `ℚ`

* `valH`: the order valuation `HahnSeries ℚ L → ℚᵐ⁰`, `h ↦ exp(−order h)`.
* `dH δ`: a derivation `δ` of the coefficient field acting on coefficients; Leibniz rule (`dH_mul`), and it does
  not lower the order (`valH_dH_le`).
-/

open HahnSeries

noncomputable section

namespace LibBundle

variable {L : Type*} [Field L]

open Classical in
/-- the order valuation, `exp(−order)` -/
def valH : Valuation (HahnSeries ℚ L) (WithZero (Multiplicative ℚ)) where
  toFun h := if h = 0 then 0 else ((Multiplicative.ofAdd (-h.order) : Multiplicative ℚ) : WithZero _)
  map_zero' := by simp
  map_one' := by simp
  map_mul' x y := by
    by_cases hx : x = 0
    · simp [hx]
    by_cases hy : y = 0
    · simp [hy]
    have hxy : x * y ≠ 0 := mul_ne_zero hx hy
    rw [if_neg hx, if_neg hy, if_neg hxy, order_mul_of_ne_zero
      (mul_ne_zero (leadingCoeff_ne_zero.mpr hx) (leadingCoeff_ne_zero.mpr hy))]
    rw [← WithZero.coe_mul, ← ofAdd_add, neg_add]
  map_add_le_max' x y := by
    by_cases hxy : x + y = 0
    · simp [hxy]
    by_cases hx : x = 0
    · simp [hx]
    by_cases hy : y = 0
    · simp [hy]
    rw [if_neg hx, if_neg hy, if_neg hxy]
    have h := min_order_le_order_add hxy
    rcases le_total x.order y.order with h1 | h1
    · rw [min_eq_left h1] at h
      exact le_max_of_le_left (WithZero.coe_le_coe.mpr (Multiplicative.ofAdd_le.mpr (by linarith)))
    · rw [min_eq_right h1] at h
      exact le_max_of_le_right (WithZero.coe_le_coe.mpr (Multiplicative.ofAdd_le.mpr (by linarith)))

theorem valH_apply_ne {h : HahnSeries ℚ L} (hh : h ≠ 0) :
    valH h = ((Multiplicative.ofAdd (-h.order) : Multiplicative ℚ) : WithZero _) := by
  classical
  show (if h = 0 then 0 else _) = _
  rw [if_neg hh]

variable {k : Type*} [CommRing k] [Algebra k L]

/-- coefficientwise derivation -/
def dH (δ : Derivation k L L) (h : HahnSeries ℚ L) : HahnSeries ℚ L := h.map δ.toLinearMap

theorem dH_coeff (δ : Derivation k L L) (h : HahnSeries ℚ L) (q : ℚ) :
    (dH δ h).coeff q = δ (h.coeff q) := rfl

theorem dH_support (δ : Derivation k L L) (h : HahnSeries ℚ L) :
    (dH δ h).support ⊆ h.support := fun q hq => by
  rw [HahnSeries.mem_support] at hq ⊢
  intro h0; rw [dH_coeff, h0, map_zero] at hq; exact hq rfl

theorem dH_add (δ : Derivation k L L) (x y : HahnSeries ℚ L) : dH δ (x + y) = dH δ x + dH δ y := by
  ext q; simp only [dH_coeff, coeff_add, map_add]

theorem dH_sub (δ : Derivation k L L) (x y : HahnSeries ℚ L) : dH δ (x - y) = dH δ x - dH δ y := by
  ext q; simp only [dH_coeff, coeff_sub, map_sub]

theorem dH_mul (δ : Derivation k L L) (x y : HahnSeries ℚ L) :
    dH δ (x * y) = x * dH δ y + y * dH δ x := by
  ext q
  rw [coeff_add, dH_coeff, coeff_mul, coeff_mul_right' y.isPWO_support (dH_support δ y),
    mul_comm y, coeff_mul_left' x.isPWO_support (dH_support δ x), map_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun ij _ => ?_
  rw [Derivation.leibniz, dH_coeff, dH_coeff, smul_eq_mul, smul_eq_mul]
  ring

theorem dH_C (δ : Derivation k L L) (c : L) : dH δ (C c) = C (δ c) := by
  ext q
  rw [dH_coeff, C_apply, C_apply, coeff_single, coeff_single]
  split_ifs <;> simp

theorem dH_single (δ : Derivation k L L) (q : ℚ) (c : L) : dH δ (single q c) = single q (δ c) := by
  ext r
  rw [dH_coeff, coeff_single, coeff_single]
  split_ifs <;> simp

/-- the derivation does not lower the order -/
theorem valH_dH_le (δ : Derivation k L L) (h : HahnSeries ℚ L) : valH (dH δ h) ≤ valH h := by
  by_cases hd : dH δ h = 0
  · rw [hd, map_zero]; exact zero_le
  have hh : h ≠ 0 := by rintro rfl; apply hd; ext q; simp [dH_coeff]
  rw [valH_apply_ne hd, valH_apply_ne hh]
  refine WithZero.coe_le_coe.mpr (Multiplicative.ofAdd_le.mpr (neg_le_neg ?_))
  by_contra hlt
  push Not at hlt
  have h1 : (dH δ h).coeff (dH δ h).order ≠ 0 := fun h0 => hd (coeff_order_eq_zero.mp h0)
  rw [dH_coeff, coeff_eq_zero_of_lt_order hlt, map_zero] at h1
  exact h1 rfl

/-- `v(∂f/f) ≤ 1` for the order valuation -/
theorem valH_logDer_le (δ : Derivation k L L) (h : HahnSeries ℚ L) (hh : h ≠ 0) :
    valH (dH δ h / h) ≤ 1 := by
  rw [map_div₀]
  exact (div_le_one₀ (by simp [valH_apply_ne hh])).mpr (valH_dH_le δ h)

end LibBundle
