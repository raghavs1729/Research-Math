import P.QC.QIntDegDefs
import Mathlib.RingTheory.Valuation.LocalSubring

/-!
# QC/QIntNoSmall — proof of `Circle.QInt.NoSmall`

The intersection of the valuation rings of a field containing a subfield `k'` is the integral closure of `k'`
(`iInf_valuationSubring_superset`). Hence `ε` is algebraic over the constants, so `ε⁻¹` is integral as well and
`v ε = 1` at every valuation trivial on constants; and `T`, being transcendental, has a pole at some such valuation.
-/

open Polynomial

noncomputable section

namespace Circle.QInt

/-- abstract form: `f : k → A` fields, `t` transcendental over `k` -/
theorem noSmall_abs {k A : Type} [Field k] [Field A] (f : k →+* A) (t ε : A) (hε : ε ≠ 0)
    (ht : ∀ p : Polynomial k, p ≠ 0 → p.eval₂ f t ≠ 0)
    (h1 : ∀ (Γ : Type) [LinearOrderedCommGroupWithZero Γ] (v : Valuation A Γ),
      (∀ c : k, v (f c) ≤ 1) → v ε ≤ 1)
    (h2 : ∀ (Γ : Type) [LinearOrderedCommGroupWithZero Γ] (v : Valuation A Γ),
      (∀ c : k, v (f c) ≤ 1) → 1 < v t → v ε < 1) : False := by
  have hcl : Subring.closure (Set.range f) = f.fieldRange.toSubring :=
    le_antisymm (Subring.closure_le.2 (by rintro _ ⟨c, rfl⟩; exact ⟨c, rfl⟩))
      (fun x ⟨c, hc⟩ => Subring.subset_closure ⟨c, hc⟩)
  have hmem : ∀ x : A, IsIntegral f.fieldRange.toSubring x ↔
      ∀ V : ValuationSubring A, Set.range f ⊆ V.toSubring → x ∈ V := by
    intro x
    rw [← hcl]
    have := congrArg (fun S : Subring A => x ∈ S) (iInf_valuationSubring_superset (K := A) (s := Set.range f))
    simp only [Subring.mem_iInf, Subtype.forall] at this
    exact (Iff.of_eq this).symm
  have hεint : IsIntegral f.fieldRange ε := (hmem ε).2 fun V hV =>
    (V.valuation_le_one_iff ε).1 (h1 _ V.valuation fun c => (V.valuation_le_one_iff _).2 (hV ⟨c, rfl⟩))
  have hεinv : IsIntegral f.fieldRange ε⁻¹ := hεint.inv
  have htint : ¬ IsIntegral f.fieldRange t := by
    rintro ⟨p, hp, hpt⟩
    obtain ⟨q, rfl⟩ := Polynomial.map_surjective f.rangeRestrictField
      (fun ⟨_, c, hc⟩ => ⟨c, Subtype.ext hc⟩) p
    refine ht q ?_ ?_
    · rintro rfl
      exact hp.ne_zero (by simp)
    · rw [Polynomial.eval₂_map] at hpt
      exact hpt
  have htint' : ¬ IsIntegral f.fieldRange.toSubring t := htint
  rw [hmem] at htint'
  push Not at htint'
  obtain ⟨V, hV, htV⟩ := htint'
  have hc : ∀ c : k, V.valuation (f c) ≤ 1 := fun c => (V.valuation_le_one_iff _).2 (hV ⟨c, rfl⟩)
  have hlt : V.valuation ε < 1 := h2 _ V.valuation hc (by
    rw [← not_le, V.valuation_le_one_iff]; exact htV)
  have hinv : V.valuation ε⁻¹ ≤ 1 := (V.valuation_le_one_iff _).2 ((hmem ε⁻¹).1 hεinv V hV)
  have h1' : V.valuation ε * V.valuation ε⁻¹ = 1 := by
    rw [← map_mul, mul_inv_cancel₀ hε, map_one]
  have : V.valuation ε * V.valuation ε⁻¹ < 1 := by
    calc V.valuation ε * V.valuation ε⁻¹ ≤ V.valuation ε * 1 := mul_le_mul' le_rfl hinv
      _ < 1 := by rwa [mul_one]
  exact absurd h1' this.ne

set_option synthInstance.maxHeartbeats 400000 in
theorem noSmall : NoSmall := by
  intro m₁ m₂ m₃ ε hε h1 h2
  let f : Fp m₁ m₂ m₃ →+* AlgebraicClosure (FT m₁ m₂ m₃) :=
    (algebraMap (FT m₁ m₂ m₃) (AlgebraicClosure (FT m₁ m₂ m₃))).comp
      ((algebraMap (LaurentPolynomial (Fp m₁ m₂ m₃)) (FT m₁ m₂ m₃)).comp LaurentPolynomial.C)
  refine noSmall_abs f (algebraMap (FT m₁ m₂ m₃) _ TF) ε hε ?_ (fun Γ _ v hv => h1 Γ v hv)
    (fun Γ _ v hv => h2 Γ v hv)
  have e : ∀ p : Polynomial (Fp m₁ m₂ m₃), p.eval₂ f (algebraMap (FT m₁ m₂ m₃) _ TF) =
      algebraMap (FT m₁ m₂ m₃) (AlgebraicClosure (FT m₁ m₂ m₃))
        (algebraMap (LaurentPolynomial (Fp m₁ m₂ m₃)) (FT m₁ m₂ m₃) (Polynomial.toLaurent p)) := by
    intro p
    induction p using Polynomial.induction_on' with
    | add p q hp hq => rw [Polynomial.eval₂_add, map_add, map_add, map_add, hp, hq]
    | monomial n a =>
      rw [Polynomial.eval₂_monomial, Polynomial.toLaurent_C_mul_T]
      simp only [f, TF, RingHom.comp_apply, map_mul]
      rw [← map_pow, ← map_pow, LaurentPolynomial.T_pow]
      simp
  intro p hp h0
  rw [e p] at h0
  have h3 := (algebraMap (FT m₁ m₂ m₃) (AlgebraicClosure (FT m₁ m₂ m₃))).injective
    (h0.trans (map_zero _).symm)
  have h4 := IsFractionRing.injective (LaurentPolynomial (Fp m₁ m₂ m₃)) (FT m₁ m₂ m₃)
    (h3.trans (map_zero _).symm)
  exact hp (Polynomial.toLaurent_injective (h4.trans (map_zero _).symm))

end Circle.QInt

#print axioms Circle.QInt.noSmall
