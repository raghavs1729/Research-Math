import Mathlib

/-!
# Rational functions integral at every place are constant

An element of `Frac K[T;T⁻¹]` which has valuation `≤ 1` for every valuation of the algebraic
closure that is `≤ 1` on the constants is a constant.
-/

namespace Circle.QC2.CP

open LaurentPolynomial Polynomial

/-- An element of a field `L` lying in every valuation subring containing the image of a field
`K` is integral over `K`. -/
theorem isIntegral_of_forall_valuationSubring {K L : Type*} [Field K] [Field L] [Algebra K L]
    (y : L) (h : ∀ B : ValuationSubring L, (∀ c : K, algebraMap K L c ∈ B) → y ∈ B) :
    IsIntegral K y := by
  have h1 : y ∈ ⨅ V : {V : ValuationSubring L // Set.range (algebraMap K L) ⊆ V.toSubring},
      V.val.toSubring := by
    rw [Subring.mem_iInf]
    rintro ⟨V, hV⟩
    exact h V fun c => hV ⟨c, rfl⟩
  rw [iInf_valuationSubring_superset] at h1
  have h2 : (integralClosure (Subring.closure (Set.range (algebraMap K L))) L).toSubring ≤
      (integralClosure K L).toSubring := by
    rw [Subring.integralClosure_subring_le_iff]
    show Subring.closure _ ≤ _
    rw [Subring.closure_le]
    rintro _ ⟨c, rfl⟩
    exact isIntegral_algebraMap
  exact h2 h1

/-- An element of `Frac K[T;T⁻¹]` integral over `K` is a constant. -/
theorem const_of_isIntegral (K : Type) [Field K] (x : FractionRing K[T;T⁻¹])
    (hx : IsIntegral K x) :
    ∃ c : K, x = algebraMap K[T;T⁻¹] (FractionRing K[T;T⁻¹]) (C c) := by
  have hX : IsUnit (algebraMap K[X] (RatFunc K) (X : K[X])) := by
    rw [RatFunc.algebraMap_X]
    exact RatFunc.X_ne_zero.isUnit
  let g : K[T;T⁻¹] →+* RatFunc K := IsLocalization.Away.lift (X : K[X]) hX
  have hgC : ∀ c : K, g (C c) = RatFunc.C c := by
    intro c
    have h1 : (C c : K[T;T⁻¹]) = algebraMap K[X] K[T;T⁻¹] (Polynomial.C c) := by simp
    rw [h1, IsLocalization.Away.lift_eq, RatFunc.algebraMap_C]
  have hg : Function.Injective g := by
    apply (IsLocalization.lift_injective_iff (M := Submonoid.powers (X : K[X])) _).2
    intro a b
    rw [(FaithfulSMul.algebraMap_injective K[X] (RatFunc K)).eq_iff]
    exact (IsLocalization.injective K[T;T⁻¹]
      (powers_le_nonZeroDivisors_of_noZeroDivisors X_ne_zero)).eq_iff
  let ψ : FractionRing K[T;T⁻¹] →+* RatFunc K := IsFractionRing.lift hg
  have hK : ∀ c : K, algebraMap K (FractionRing K[T;T⁻¹]) c =
      algebraMap K[T;T⁻¹] (FractionRing K[T;T⁻¹]) (C c) := by
    intro c
    rw [IsScalarTower.algebraMap_apply K K[T;T⁻¹] (FractionRing K[T;T⁻¹])]
    rfl
  have hcomp : (algebraMap K (RatFunc K)).comp (RingHom.id K) =
      ψ.comp (algebraMap K (FractionRing K[T;T⁻¹])) := by
    ext c
    simp only [RingHom.comp_apply, RingHom.id_apply]
    rw [hK, IsFractionRing.lift_algebraMap, hgC, RatFunc.algebraMap_eq_C]
  have hint : IsIntegral K (ψ x) :=
    IsIntegral.map_of_comp_eq (RingHom.id K) ψ hcomp hx
  by_contra hne
  refine RatFunc.transcendental_of_ne_C (ψ x) ?_ hint.isAlgebraic
  rintro ⟨c, hc⟩
  refine hne ⟨c, ψ.injective ?_⟩
  rw [hc, IsFractionRing.lift_algebraMap, hgC]

theorem const_of_integral (K : Type) [Field K] (x : FractionRing K[T;T⁻¹])
    (h : ∀ (Γ : Type) [LinearOrderedCommGroupWithZero Γ]
        (v : Valuation (AlgebraicClosure (FractionRing K[T;T⁻¹])) Γ),
        (∀ c : K, v (algebraMap (FractionRing K[T;T⁻¹]) _
          (algebraMap K[T;T⁻¹] (FractionRing K[T;T⁻¹]) (C c))) ≤ 1) →
        v (algebraMap (FractionRing K[T;T⁻¹]) _ x) ≤ 1) :
    ∃ c : K, x = algebraMap K[T;T⁻¹] (FractionRing K[T;T⁻¹]) (C c) := by
  apply const_of_isIntegral
  have hy : IsIntegral K (algebraMap (FractionRing K[T;T⁻¹])
      (AlgebraicClosure (FractionRing K[T;T⁻¹])) x) := by
    apply isIntegral_of_forall_valuationSubring
    intro B hB
    rw [← B.valuation_le_one_iff]
    apply h
    intro c
    rw [B.valuation_le_one_iff]
    exact hB c
  exact isIntegral_algebraMap_iff.mp hy

end Circle.QC2.CP

#print axioms Circle.QC2.CP.const_of_integral
