import Mathlib

/-!
# Valuations on polynomial rings: divisibility from valuations, and valuation rings
of an algebraic closure of `k(T)` over a finite point and over `∞`.
-/

open Polynomial

noncomputable section

namespace Circle.QPV

/-- `(X − a)^n ∣ P` from the valuation -/
theorem dvd_of_val {R K Γ : Type*} [CommRing R] [Field K] [LinearOrderedCommGroupWithZero Γ]
    (v : Valuation K Γ) (e : R[X] →+* K) (a : R)
    (h2 : ∀ f : R[X], f.eval a ≠ 0 → v (e f) = 1) (h3 : v (e (X - C a)) < 1) (h0 : e (X - C a) ≠ 0)
    (n : ℕ) (P : R[X]) (hP : v (e P) ≤ v (e (X - C a)) ^ n) : (X - C a) ^ n ∣ P := by
  induction n generalizing P with
  | zero => simp
  | succ n ih =>
    have hπ0 : v (e (X - C a)) ≠ 0 := (Valuation.ne_zero_iff v).2 h0
    have hroot : P.eval a = 0 := by
      by_contra h
      rw [h2 P h] at hP
      exact absurd hP (not_le.2 (pow_lt_one₀ (pos_iff_ne_zero.2 hπ0).le h3 (Nat.succ_ne_zero n)))
    obtain ⟨Q, rfl⟩ := Polynomial.dvd_iff_isRoot.2 hroot
    rw [map_mul, map_mul, pow_succ'] at hP
    have := ih Q (le_of_mul_le_mul_left hP (pos_iff_ne_zero.2 hπ0))
    rw [pow_succ']; exact mul_dvd_mul_left _ this

theorem val_le_one {k K Γ : Type*} [Field k] [Field K] [LinearOrderedCommGroupWithZero Γ]
    (v : Valuation K Γ) (e : k[X] →+* K) (hc : ∀ c : k, v (e (C c)) ≤ 1) (hX : v (e X) ≤ 1)
    (g : k[X]) : v (e g) ≤ 1 := by
  induction g using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add]; exact (v.map_add _ _).trans (max_le hp hq)
  | monomial n c =>
    rw [← C_mul_X_pow_eq_monomial, map_mul, map_mul, map_pow, map_pow]
    exact mul_le_one (hc c) (pow_le_one hX n)

theorem val_C_eq_one {k K Γ : Type*} [Field k] [Field K] [LinearOrderedCommGroupWithZero Γ]
    (v : Valuation K Γ) (e : k[X] →+* K) (hc : ∀ c : k, v (e (C c)) ≤ 1)
    (c : k) (hc0 : c ≠ 0) : v (e (C c)) = 1 := by
  refine le_antisymm (hc c) ?_
  have h1 : v (e (C c)) * v (e (C c⁻¹)) = 1 := by
    rw [← map_mul, ← map_mul, ← C_mul, mul_inv_cancel₀ hc0, C_1, map_one, map_one]
  calc (1 : Γ) = v (e (C c)) * v (e (C c⁻¹)) := h1.symm
    _ ≤ v (e (C c)) * 1 := mul_le_mul' le_rfl (hc _)
    _ = v (e (C c)) := mul_one _

/-- at `0`: a polynomial with nonzero constant term is a unit -/
theorem val_eq_one_of_eval_zero_ne {k K Γ : Type*} [Field k] [Field K] [LinearOrderedCommGroupWithZero Γ]
    (v : Valuation K Γ) (e : k[X] →+* K) (hc : ∀ c : k, v (e (C c)) ≤ 1) (hX : v (e X) < 1)
    (f : k[X]) (hf : f.eval 0 ≠ 0) : v (e f) = 1 := by
  rw [← coeff_zero_eq_eval_zero] at hf
  have h1 : v (e (C (f.coeff 0))) = 1 := val_C_eq_one v e hc _ hf
  have h2 : v (e (X * divX f)) < v (e (C (f.coeff 0))) := by
    rw [h1, map_mul, map_mul]
    calc v (e X) * v (e (divX f)) ≤ v (e X) * 1 :=
          mul_le_mul' le_rfl (val_le_one v e hc hX.le _)
      _ = v (e X) := mul_one _
      _ < 1 := hX
  conv_lhs => rw [← X_mul_divX_add f, map_add]
  rw [Valuation.map_add_eq_of_lt_right v h2, h1]

theorem val_lt_pow {k K Γ : Type*} [Field k] [Field K] [LinearOrderedCommGroupWithZero Γ]
    (v : Valuation K Γ) (e : k[X] →+* K) (hc : ∀ c : k, v (e (C c)) ≤ 1) (hX : 1 < v (e X))
    (Q : k[X]) (n : ℕ) (hQ : Q.natDegree < n) : v (e Q) < v (e X) ^ n := by
  have h0 : (0 : Γ) < v (e X) := lt_trans zero_lt_one hX
  conv_lhs => rw [Q.as_sum_range_C_mul_X_pow, map_sum]
  refine Valuation.map_sum_lt v (pow_ne_zero _ h0.ne') fun i hi => ?_
  rw [Finset.mem_range] at hi
  rw [map_mul, map_mul, map_pow, map_pow]
  calc v (e (C (Q.coeff i))) * v (e X) ^ i ≤ 1 * v (e X) ^ i := mul_le_mul' (hc _) le_rfl
    _ = v (e X) ^ i := one_mul _
    _ < v (e X) ^ n := pow_lt_pow_right₀ hX (by omega)

/-- at `∞`: the valuation is the degree -/
theorem val_eq_pow_natDegree {k K Γ : Type*} [Field k] [Field K] [LinearOrderedCommGroupWithZero Γ]
    (v : Valuation K Γ) (e : k[X] →+* K) (hc : ∀ c : k, v (e (C c)) ≤ 1) (hX : 1 < v (e X))
    (P : k[X]) (hP : P ≠ 0) : v (e P) = v (e X) ^ P.natDegree := by
  have h0 : (0 : Γ) < v (e X) := lt_trans zero_lt_one hX
  have h1 : v (e (C P.leadingCoeff * X ^ P.natDegree)) = v (e X) ^ P.natDegree := by
    rw [map_mul, map_mul, map_pow, map_pow,
      val_C_eq_one v e hc _ (leadingCoeff_ne_zero.2 hP), one_mul]
  have h2 : v (e P.eraseLead) < v (e (C P.leadingCoeff * X ^ P.natDegree)) := by
    rw [h1]
    rcases eraseLead_natDegree_lt_or_eraseLead_eq_zero P with h | h
    · exact val_lt_pow v e hc hX _ _ h
    · rw [h, map_zero, map_zero]; exact pow_pos h0 _
  conv_lhs => rw [← eraseLead_add_C_mul_X_pow P, map_add]
  rw [Valuation.map_add_eq_of_lt_right v h2, h1]

/-- a valuation ring of a field over the point `a`, for an injective map from `k[X]` -/
theorem exists_val_gen {k K : Type*} [Field k] [Field K] (e : k[X] →+* K)
    (he : Function.Injective e) (a : k) :
    ∃ V : ValuationSubring K, (∀ f : k[X], V.valuation (e f) ≤ 1) ∧
      (∀ f : k[X], f.eval a ≠ 0 → V.valuation (e f) = 1) ∧ V.valuation (e (X - C a)) < 1 := by
  have hp : (Ideal.span {X - C a} : Ideal k[X]).IsPrime :=
    (Ideal.span_singleton_prime (X_sub_C_ne_zero a)).2 (prime_X_sub_C a)
  let A := Localization.AtPrime (Ideal.span {X - C a} : Ideal k[X])
  let θ : A →+* K := IsLocalization.lift (M := (Ideal.span {X - C a} : Ideal k[X]).primeCompl)
    (g := e) (fun y => IsUnit.mk0 _ (fun h => y.2 (by
      rw [he (h.trans (map_zero e).symm)]; exact zero_mem _)))
  have θ_alg : ∀ f, θ (algebraMap _ A f) = e f := fun f => IsLocalization.lift_eq _ _
  obtain ⟨V, hV, hloc⟩ := IsLocalRing.exists_factor_valuationRing θ
  refine ⟨V, fun f => ?_, fun f hf => ?_, ?_⟩
  · rw [ValuationSubring.valuation_le_one_iff, ← θ_alg]; exact hV _
  · have hu : IsUnit (algebraMap k[X] A f) :=
      IsLocalization.map_units A (⟨f, fun h => hf (by
        exact dvd_iff_isRoot.1 (Ideal.mem_span_singleton.1 h))⟩ :
        (Ideal.span {X - C a} : Ideal k[X]).primeCompl)
    have hu' := hu.map (θ.codRestrict V.toSubring hV)
    rw [← θ_alg]; exact (V.valuation_eq_one_iff _).1 hu'
  · have hm : algebraMap k[X] A (X - C a) ∈ IsLocalRing.maximalIdeal A := by
      rw [← Localization.AtPrime.map_eq_maximalIdeal]
      exact Ideal.mem_map_of_mem _ (Ideal.mem_span_singleton_self _)
    have hnu : ¬ IsUnit (algebraMap k[X] A (X - C a)) := hm
    have hnu' : ¬ IsUnit ((θ.codRestrict V.toSubring hV) (algebraMap _ _ (X - C a))) :=
      fun h => hnu (isUnit_of_map_unit _ _ h)
    rw [← θ_alg]
    have hle := (ValuationSubring.valuation_le_one_iff _ _).2 (hV (algebraMap k[X] A (X - C a)))
    refine lt_of_le_of_ne hle fun he' => hnu' ?_
    exact (V.valuation_eq_one_iff _).2 he'

variable (k : Type) [Field k]

/-- `k[X] → \overline{Frac k[T,T⁻¹]}`, `X ↦ T` -/
def emb : k[X] →+* AlgebraicClosure (FractionRing (LaurentPolynomial k)) :=
  (algebraMap (FractionRing (LaurentPolynomial k)) (AlgebraicClosure (FractionRing (LaurentPolynomial k)))).comp
    ((algebraMap (LaurentPolynomial k) (FractionRing (LaurentPolynomial k))).comp
      (Polynomial.toLaurent : k[X] →+* LaurentPolynomial k))

theorem emb_injective : Function.Injective (emb k) := by
  unfold emb
  rw [RingHom.coe_comp, RingHom.coe_comp]
  exact (algebraMap (FractionRing (LaurentPolynomial k))
    (AlgebraicClosure (FractionRing (LaurentPolynomial k)))).injective.comp
    ((IsFractionRing.injective (LaurentPolynomial k) (FractionRing (LaurentPolynomial k))).comp
      Polynomial.toLaurent_injective)

/-- a valuation ring of the algebraic closure over the point `a` -/
theorem exists_val_at (a : k) : ∃ V : ValuationSubring (AlgebraicClosure (FractionRing (LaurentPolynomial k))),
    (∀ f : k[X], V.valuation (emb k f) ≤ 1) ∧ (∀ f : k[X], f.eval a ≠ 0 → V.valuation (emb k f) = 1) ∧
      V.valuation (emb k (X - C a)) < 1 :=
  exists_val_gen (emb k) (emb_injective k) a

/-- `k[X] → \overline{Frac k[T,T⁻¹]}`, `X ↦ T⁻¹` -/
def embInv : k[X] →+* AlgebraicClosure (FractionRing (LaurentPolynomial k)) :=
  Polynomial.eval₂RingHom ((emb k).comp Polynomial.C) (emb k X)⁻¹

theorem embInv_injective : Function.Injective (embInv k) := by
  let : Algebra k (AlgebraicClosure (FractionRing (LaurentPolynomial k))) :=
    ((emb k).comp Polynomial.C).toAlgebra
  have haev : ∀ (x : AlgebraicClosure (FractionRing (LaurentPolynomial k))) (p : k[X]),
      aeval x p = eval₂ ((emb k).comp Polynomial.C) x p := fun x p => rfl
  have htr : Transcendental k (emb k X) := by
    rw [transcendental_iff_injective]
    intro p q h
    apply emb_injective k
    have key : ∀ p : k[X], aeval (emb k X) p = emb k p := fun p => by
      rw [haev, ← hom_eval₂, eval₂_C_X]
    exact (key p).symm.trans (h.trans (key q))
  rw [injective_iff_map_eq_zero]
  intro g hg
  by_contra hg0
  have halg : IsAlgebraic k (emb k X)⁻¹ := ⟨g, hg0, by rw [haev]; exact hg⟩
  exact htr (IsAlgebraic.inv_iff.1 halg)

/-- a valuation ring of the algebraic closure over `∞` -/
theorem exists_val_inf : ∃ V : ValuationSubring (AlgebraicClosure (FractionRing (LaurentPolynomial k))),
    (∀ c : k, V.valuation (emb k (C c)) ≤ 1) ∧ 1 < V.valuation (emb k X) := by
  obtain ⟨V, h1, -, h3⟩ := exists_val_gen (embInv k) (embInv_injective k) 0
  refine ⟨V, fun c => ?_, ?_⟩
  · have := h1 (C c)
    simpa [embInv] using this
  · have hX : embInv k (X - C 0) = (emb k X)⁻¹ := by simp [embInv]
    rw [hX, map_inv₀] at h3
    have hne : V.valuation (emb k X) ≠ 0 :=
      (Valuation.ne_zero_iff _).2 fun h => by
        have := emb_injective k (h.trans (map_zero _).symm)
        exact X_ne_zero this
    exact (inv_lt_one₀ (pos_iff_ne_zero.2 hne)).1 h3

end Circle.QPV

#print axioms Circle.QPV.dvd_of_val
#print axioms Circle.QPV.val_eq_one_of_eval_zero_ne
#print axioms Circle.QPV.val_eq_pow_natDegree
#print axioms Circle.QPV.emb_injective
#print axioms Circle.QPV.exists_val_at
#print axioms Circle.QPV.exists_val_inf
