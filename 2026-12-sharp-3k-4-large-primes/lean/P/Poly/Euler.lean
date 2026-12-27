import Mathlib

/-!
# Euler operators `θ_i = X_i ∂_i` and a Wronskian lemma

Used in the reduced-width lemma (B5.1, reducedwidth.md l.55–62: "dividing its polynomial by `E` gives
a rational function with every partial derivative zero. This is a constant in characteristic zero").

* `coeff_X_mul_pderiv`: `θ_i` multiplies the coefficient of `x^s` by `s_i`.
* `eq_C_mul_of_X_mul_pderiv`: over a field of characteristic zero, in finitely many variables, if
  `P ≠ 0` and `P θ_i Q = Q θ_i P` for all `i`, then `Q = c P` for a constant `c`. (This is the
  statement "`Q/P` has all partial derivatives zero, hence is constant", without fraction fields.)
  Proof: leading monomials for a monomial order; at the leading monomial `α + γ` both sides have
  coefficient `lc P · lc R` times `γ_i`, resp. `α_i`.
-/

open MvPolynomial

namespace CirclePlan.Poly

variable {σ R : Type*} [CommRing R]

/-- `θ_i = X_i ∂_i` multiplies the coefficient of `x^s` by `s_i`. -/
theorem coeff_X_mul_pderiv (i : σ) (P : MvPolynomial σ R) (s : σ →₀ ℕ) :
    (X i * pderiv i P).coeff s = (s i : R) * P.coeff s := by
  classical
  induction P using MvPolynomial.induction_on' with
  | monomial t a =>
    rw [pderiv_monomial, X, monomial_mul, one_mul, coeff_monomial, coeff_monomial]
    by_cases ht : t i = 0
    · simp only [ht, Nat.cast_zero, mul_zero, ite_self]
      split_ifs with h
      · subst h; simp [ht]
      · simp
    · have hle : Finsupp.single i 1 ≤ t := by
        rw [Finsupp.single_le_iff]; omega
      rw [add_tsub_cancel_of_le hle]
      split_ifs with h
      · subst h; ring
      · simp
  | add p q hp hq => simp only [map_add, mul_add, MvPolynomial.coeff_add, hp, hq]

theorem support_X_mul_pderiv_subset (i : σ) (P : MvPolynomial σ R) :
    (X i * pderiv i P).support ⊆ P.support := by
  intro s hs
  rw [mem_support_iff, coeff_X_mul_pderiv] at hs
  rw [mem_support_iff]
  intro h
  exact hs (by rw [h, mul_zero])

/-- **Wronskian lemma.** If `P ≠ 0` and `P θ_i Q = Q θ_i P` for all `i`, then `Q` is a constant
multiple of `P`. -/
theorem eq_C_mul_of_X_mul_pderiv {k : Type*} [Field k] [CharZero k] [Finite σ]
    {P Q : MvPolynomial σ k} (hP : P ≠ 0)
    (h : ∀ i, P * (X i * pderiv i Q) = Q * (X i * pderiv i P)) : ∃ c : k, Q = C c * P := by
  classical
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin σ
  let _ : LinearOrder σ := LinearOrder.lift' e e.injective
  haveI : WellFoundedGT σ := Finite.to_wellFoundedGT
  set m : MonomialOrder σ := MonomialOrder.degLex
  set α := m.degree P with hα
  have hPα : P.coeff α ≠ 0 := m.coeff_degree_ne_zero_iff.mpr hP
  set c := Q.coeff α / P.coeff α
  set S := Q - C c * P with hS
  have hSeq : ∀ i, P * (X i * pderiv i S) = S * (X i * pderiv i P) := by
    intro i
    simp only [hS, map_sub, Derivation.leibniz, pderiv_C, smul_eq_mul]
    linear_combination h i
  have hSα : S.coeff α = 0 := by
    rw [hS, MvPolynomial.coeff_sub, coeff_C_mul, div_mul_cancel₀ _ hPα, sub_self]
  refine ⟨c, ?_⟩
  by_contra hne
  have hS0 : S ≠ 0 := sub_ne_zero.mpr hne
  set γ := m.degree S with hγ
  have hSγ : S.coeff γ ≠ 0 := m.coeff_degree_ne_zero_iff.mpr hS0
  have hθdeg : ∀ (T : MvPolynomial σ k) i,
      m.toSyn (m.degree (X i * pderiv i T)) ≤ m.toSyn (m.degree T) := by
    intro T i
    rw [MonomialOrder.degree_le_iff]
    intro s hs
    exact m.le_degree (support_X_mul_pderiv_subset i T hs)
  have hcomp : ∀ i, γ i = α i := by
    intro i
    have h1 := congrArg (fun T => T.coeff (α + γ)) (hSeq i)
    rw [m.coeff_mul_of_add_of_degree_le le_rfl (hθdeg S i), add_comm α γ,
      m.coeff_mul_of_add_of_degree_le le_rfl (hθdeg P i), coeff_X_mul_pderiv,
      coeff_X_mul_pderiv] at h1
    have h2 : ((γ i : k) - α i) * (P.coeff α * S.coeff γ) = 0 := by linear_combination h1
    rcases mul_eq_zero.mp h2 with h3 | h3
    · exact_mod_cast sub_eq_zero.mp h3
    · exact absurd h3 (mul_ne_zero hPα hSγ)
  have : γ = α := Finsupp.ext hcomp
  rw [this] at hSγ
  exact hSγ hSα

end CirclePlan.Poly
