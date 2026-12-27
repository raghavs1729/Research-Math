import Mathlib.RingTheory.MvPowerSeries.NoZeroDivisors
import Mathlib.RingTheory.MvPowerSeries.Order
import Mathlib.RingTheory.Valuation.Discrete.Basic
import Mathlib.RingTheory.Valuation.ExtendToLocalization
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.RingTheory.Localization.FractionRing

/-!
# Mono/PointDVR — the order of vanishing at a point of `k^σ` as a discrete valuation

For `ξ₀ : σ → k`, `ordAt ξ₀ F` is the order at `0` of `F(ξ₀ + y)` (lowest total degree of a nonzero term).
It is additive on products (power series over a domain), so `vAt ξ₀ F = exp(−ordAt ξ₀ F)` is a valuation on
`k[σ]`; extended to `k(σ)` its valuation ring is a DVR. Facts used for the transposition: `vAt F = 1` iff
`F(ξ₀) ≠ 0`; `vAt F = exp(−1)` iff `F(ξ₀) = 0` and some `∂_k F(ξ₀) ≠ 0`; `F ≡ F(ξ₀)` modulo the maximal ideal.
-/

open MvPolynomial

noncomputable section

namespace CirclePlan.Mono

variable {σ k : Type*} [Field k] (ξ₀ : σ → k)

/-- translation `F ↦ F(ξ₀ + y)` -/
def transl : MvPolynomial σ k →ₐ[k] MvPolynomial σ k := aeval fun i => X i + C (ξ₀ i)

theorem transl_neg_transl (F : MvPolynomial σ k) : transl (-ξ₀) (transl ξ₀ F) = F := by
  have : (transl (-ξ₀)).comp (transl ξ₀) = AlgHom.id k _ := by
    ext i; simp [transl]
  exact congrArg (fun φ : MvPolynomial σ k →ₐ[k] MvPolynomial σ k => φ F) this

theorem transl_injective : Function.Injective (transl ξ₀ : MvPolynomial σ k → MvPolynomial σ k) :=
  Function.LeftInverse.injective (transl_neg_transl ξ₀)

theorem constantCoeff_transl (F : MvPolynomial σ k) : constantCoeff (transl ξ₀ F) = eval ξ₀ F := by
  have : (constantCoeff : MvPolynomial σ k →+* k).comp (transl ξ₀).toRingHom = eval ξ₀ := by
    ext i <;> simp [transl]
  exact congrArg (fun φ : MvPolynomial σ k →+* k => φ F) this

/-- the order of vanishing at `ξ₀` -/
def ordAt (F : MvPolynomial σ k) : ℕ∞ := ((transl ξ₀ F : MvPolynomial σ k) : MvPowerSeries σ k).order

theorem ordAt_mul (F G : MvPolynomial σ k) : ordAt ξ₀ (F * G) = ordAt ξ₀ F + ordAt ξ₀ G := by
  simp only [ordAt, map_mul, coe_mul, MvPowerSeries.order_mul]

theorem ordAt_add (F G : MvPolynomial σ k) : min (ordAt ξ₀ F) (ordAt ξ₀ G) ≤ ordAt ξ₀ (F + G) := by
  simp only [ordAt, map_add, coe_add]; exact MvPowerSeries.min_order_le_add

theorem ordAt_eq_top (F : MvPolynomial σ k) : ordAt ξ₀ F = ⊤ ↔ F = 0 := by
  rw [ordAt, MvPowerSeries.order_eq_top_iff, coe_eq_zero_iff,
    (map_eq_zero_iff _ (transl_injective ξ₀))]

theorem ordAt_eq_zero (F : MvPolynomial σ k) : ordAt ξ₀ F = 0 ↔ eval ξ₀ F ≠ 0 := by
  rw [← constantCoeff_transl]
  constructor
  · intro h h0
    have := MvPowerSeries.le_order (f := ((transl ξ₀ F : MvPolynomial σ k) : MvPowerSeries σ k))
      (n := 1) (fun d hd => by
        have hd0 : d = 0 := by
          have : d.degree = 0 := by exact_mod_cast Nat.lt_one_iff.mp (by exact_mod_cast hd)
          exact (Finsupp.degree_eq_zero_iff d).mp this
        subst hd0; rw [coeff_coe]; exact h0)
    rw [ordAt] at h; rw [h] at this; exact absurd this (by norm_num)
  · intro h
    have := MvPowerSeries.order_le (f := ((transl ξ₀ F : MvPolynomial σ k) : MvPowerSeries σ k))
      (d := 0) (by rw [coeff_coe]; exact h)
    simpa [ordAt] using this

/-- the coefficient of `y_i` in `F(ξ₀ + y)` is `∂_i F(ξ₀)` -/
theorem coeff_single_transl (i : σ) (F : MvPolynomial σ k) :
    (transl ξ₀ F).coeff (Finsupp.single i 1) = eval ξ₀ (pderiv i F) := by
  classical
  induction F using MvPolynomial.induction_on with
  | C a =>
    rw [show transl ξ₀ (C a) = C a by simp [transl], coeff_C,
      if_neg (Finsupp.single_ne_zero.mpr one_ne_zero)]
    simp
  | add p q hp hq => rw [map_add, MvPolynomial.coeff_add, hp, hq, map_add, map_add]
  | mul_X p n hp =>
    rw [map_mul, show transl ξ₀ (X n) = X n + C (ξ₀ n) by simp [transl], mul_add,
      MvPolynomial.coeff_add, mul_comm _ (C _), coeff_C_mul, coeff_mul_X', hp, pderiv_mul, map_add, map_mul, map_mul,
      pderiv_X, eval_X]
    by_cases hni : n = i
    · subst hni
      have h1 : Finsupp.single n 1 - Finsupp.single n 1 = 0 := tsub_self _
      rw [if_pos (by simp), h1, ← constantCoeff_eq, constantCoeff_transl, Pi.single_eq_same]
      simp; ring
    · have : n ∉ (Finsupp.single i 1).support := by
        rw [Finsupp.mem_support_iff, Finsupp.single_apply, if_neg hni]; simp
      rw [if_neg this, Pi.single_eq_of_ne hni]
      simp; ring

theorem ordAt_eq_one (F : MvPolynomial σ k) (h0 : eval ξ₀ F = 0) (i : σ)
    (hi : eval ξ₀ (pderiv i F) ≠ 0) : ordAt ξ₀ F = 1 := by
  refine le_antisymm ?_ ?_
  · have := MvPowerSeries.order_le (f := ((transl ξ₀ F : MvPolynomial σ k) : MvPowerSeries σ k))
      (d := Finsupp.single i 1) (by rw [coeff_coe, coeff_single_transl]; exact hi)
    simpa [ordAt] using this
  · have : ordAt ξ₀ F ≠ 0 := fun h => (ordAt_eq_zero ξ₀ F).mp h h0
    exact Order.one_le_iff_pos.mpr (pos_iff_ne_zero.mpr this)

open Classical in
/-- the valuation `exp(−ordAt)` on `k[σ]` -/
def vAt : Valuation (MvPolynomial σ k) (WithZero (Multiplicative ℤ)) where
  toFun F := if F = 0 then 0 else WithZero.exp (-((ordAt ξ₀ F).toNat : ℤ))
  map_zero' := by simp
  map_one' := by
    have : ordAt ξ₀ (1 : MvPolynomial σ k) = 0 := (ordAt_eq_zero ξ₀ 1).mpr (by simp)
    simp [this]
  map_mul' F G := by
    by_cases hF : F = 0
    · simp [hF]
    by_cases hG : G = 0
    · simp [hG]
    have hF' : ordAt ξ₀ F ≠ ⊤ := fun h => hF ((ordAt_eq_top ξ₀ F).mp h)
    have hG' : ordAt ξ₀ G ≠ ⊤ := fun h => hG ((ordAt_eq_top ξ₀ G).mp h)
    simp only [mul_ne_zero hF hG, hF, hG, if_false, ordAt_mul, ENat.toNat_add hF' hG', ← WithZero.exp_add]
    congr 1; push_cast; ring
  map_add_le_max' F G := by
    by_cases hF : F = 0
    · simp [hF]
    by_cases hG : G = 0
    · simp [hG]
    by_cases hFG : F + G = 0
    · simp [hFG]
    have hF' : ordAt ξ₀ F ≠ ⊤ := fun h => hF ((ordAt_eq_top ξ₀ F).mp h)
    have hG' : ordAt ξ₀ G ≠ ⊤ := fun h => hG ((ordAt_eq_top ξ₀ G).mp h)
    have hFG' : ordAt ξ₀ (F + G) ≠ ⊤ := fun h => hFG ((ordAt_eq_top ξ₀ _).mp h)
    simp only [hF, hG, hFG, if_false, le_max_iff, WithZero.exp_le_exp, neg_le_neg_iff, Nat.cast_le]
    have h := ordAt_add ξ₀ F G
    rcases le_total (ordAt ξ₀ F) (ordAt ξ₀ G) with hle | hle
    · left; rw [min_eq_left hle] at h; exact ENat.toNat_le_toNat h hFG'
    · right; rw [min_eq_right hle] at h; exact ENat.toNat_le_toNat h hFG'

open Classical in
theorem vAt_apply (F : MvPolynomial σ k) (hF : F ≠ 0) :
    vAt ξ₀ F = WithZero.exp (-((ordAt ξ₀ F).toNat : ℤ)) := if_neg hF

theorem vAt_eq_one_iff (F : MvPolynomial σ k) : vAt ξ₀ F = 1 ↔ eval ξ₀ F ≠ 0 := by
  by_cases hF : F = 0
  · simp [hF]
  rw [vAt_apply ξ₀ F hF, ← WithZero.exp_zero, WithZero.exp_inj, neg_eq_zero, Nat.cast_eq_zero,
    ← ordAt_eq_zero ξ₀ F]
  have hF' : ordAt ξ₀ F ≠ ⊤ := fun h => hF ((ordAt_eq_top ξ₀ F).mp h)
  exact ENat.toNat_eq_zero.trans (or_iff_left hF')

theorem vAt_le_one (F : MvPolynomial σ k) : vAt ξ₀ F ≤ 1 := by
  by_cases hF : F = 0
  · simp [hF]
  rw [vAt_apply ξ₀ F hF, WithZero.exp_le_one_iff]; omega

theorem vAt_eq_exp_neg_one (F : MvPolynomial σ k) (h0 : eval ξ₀ F = 0) (i : σ)
    (hi : eval ξ₀ (pderiv i F) ≠ 0) : vAt ξ₀ F = WithZero.exp (-1) := by
  have hF : F ≠ 0 := by rintro rfl; simp at hi
  rw [vAt_apply ξ₀ F hF, ordAt_eq_one ξ₀ F h0 i hi]; rfl

theorem vAt_lt_one_of_eval_eq_zero (F : MvPolynomial σ k) (h0 : eval ξ₀ F = 0) : vAt ξ₀ F < 1 :=
  lt_of_le_of_ne (vAt_le_one ξ₀ F) (fun h => (vAt_eq_one_iff ξ₀ F).mp h h0)

theorem vAt_ne_zero {F : MvPolynomial σ k} (hF : F ≠ 0) : vAt ξ₀ F ≠ 0 := by
  rw [vAt_apply ξ₀ F hF]; exact WithZero.exp_ne_zero

theorem nonZeroDivisors_le_primeCompl :
    nonZeroDivisors (MvPolynomial σ k) ≤ (vAt ξ₀).supp.primeCompl := fun x hx => by
  show x ∉ (vAt ξ₀).supp
  rw [Valuation.mem_supp_iff]; exact vAt_ne_zero ξ₀ (nonZeroDivisors.ne_zero hx)

/-- the order valuation at `ξ₀` on `k(σ)` -/
def VAt : Valuation (FractionRing (MvPolynomial σ k)) (WithZero (Multiplicative ℤ)) :=
  (vAt ξ₀).extendToLocalization (nonZeroDivisors_le_primeCompl ξ₀) _

theorem VAt_algebraMap (F : MvPolynomial σ k) :
    VAt ξ₀ (algebraMap _ (FractionRing (MvPolynomial σ k)) F) = vAt ξ₀ F :=
  Valuation.extendToLocalization_apply_map_apply _ _ _ _

instance VAt_isNontrivial [Nonempty σ] : (VAt (k := k) ξ₀).IsNontrivial := by
  obtain ⟨i⟩ := (inferInstance : Nonempty σ)
  refine ⟨⟨algebraMap _ _ (X i - C (ξ₀ i)), ?_, ?_⟩⟩
  · rw [VAt_algebraMap]; refine vAt_ne_zero ξ₀ fun h => ?_
    have := congrArg (fun p : MvPolynomial σ k => p.coeff (Finsupp.single i 1)) h
    classical
    simp [coeff_X, coeff_C, Finsupp.single_ne_zero] at this
  · rw [VAt_algebraMap, vAt_eq_exp_neg_one ξ₀ _ (by simp) i (by simp)]
    exact fun h => by simpa using h

/-- the valuation ring of the order valuation at `ξ₀` is a discrete valuation ring -/
instance VAt_isDVR [Nonempty σ] : IsDiscreteValuationRing (VAt (k := k) ξ₀).valuationSubring :=
  inferInstance

end CirclePlan.Mono
