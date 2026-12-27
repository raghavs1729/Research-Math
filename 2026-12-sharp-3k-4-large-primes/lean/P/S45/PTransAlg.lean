import P.S45.PderivDvd
import Mathlib.Basic.Complex.Basic
import Mathlib.RingTheory.Polynomial.GaussLemma
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import Mathlib.RingTheory.UniqueFactorizationDomain.GCDMonoid
import Mathlib.RingTheory.PrincipalIdealDomain
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.RingTheory.Localization.Integral

/-!
# S45/PTransAlg — elimination of one variable

For `f` irreducible involving `x_u` and `g` not divisible by `f`, the ideal `(f, g)` contains a nonzero
polynomial free of `x_u` (Gauss lemma over `ℂ[σ ∖ u]` + Bézout over its fraction field + clearing
denominators).
-/

namespace Circle
namespace S45
namespace PTrans

open MvPolynomial

/-- the one-variable statement: over a UFD `R`, for `F` irreducible of positive degree and `G` not
divisible by `F`, the ideal `(F, G)` of `R[X]` contains a nonzero constant -/
theorem exists_bezout_poly {R : Type*} [CommRing R] [IsDomain R] [UniqueFactorizationMonoid R]
    (F G : Polynomial R) (hF : Irreducible F) (hdeg : F.natDegree ≠ 0) (hG : ¬ F ∣ G) :
    ∃ (A B : Polynomial R) (r : R), r ≠ 0 ∧ A * F + B * G = Polynomial.C r := by
  classical
  let K := FractionRing R
  have hprim : F.IsPrimitive := hF.isPrimitive hdeg
  have hirr : Irreducible (F.map (algebraMap R K)) :=
    (hprim.irreducible_iff_irreducible_map_fraction_map (K := K)).1 hF
  have hnd : ¬ F.map (algebraMap R K) ∣ G.map (algebraMap R K) := fun h =>
    hG (hprim.dvd_of_fraction_map_dvd_fraction_map h)
  obtain ⟨a, b, hab⟩ : IsCoprime (F.map (algebraMap R K)) (G.map (algebraMap R K)) :=
    hirr.coprime_iff_not_dvd.2 hnd
  obtain ⟨c, c0, hc⟩ := IsLocalization.integerNormalization_spec (nonZeroDivisors R) a
  obtain ⟨d, d0, hd⟩ := IsLocalization.integerNormalization_spec (nonZeroDivisors R) b
  rw [Algebra.smul_def, Polynomial.algebraMap_apply] at hc hd
  rw [mem_nonZeroDivisors_iff_ne_zero] at c0 d0
  refine ⟨Polynomial.C d * IsLocalization.integerNormalization (nonZeroDivisors R) a,
    Polynomial.C c * IsLocalization.integerNormalization (nonZeroDivisors R) b, c * d,
    mul_ne_zero c0 d0, ?_⟩
  apply Polynomial.map_injective (algebraMap R K) (IsFractionRing.injective R K)
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C, hc, hd, map_mul]
  linear_combination (Polynomial.C (algebraMap R K c) * Polynomial.C (algebraMap R K d)) * hab

/-- **elimination of one variable**: for `f` irreducible involving `x_u` and `g` not divisible by `f`, the ideal
`(f, g)` contains a nonzero polynomial free of `x_u` -/
theorem exists_bezout {σ : Type*} [DecidableEq σ] (u : σ) (f g : MvPolynomial σ ℂ) (hf : Irreducible f)
    (hu : pderiv u f ≠ 0) (hg : ¬ f ∣ g) :
    ∃ A B r : MvPolynomial σ ℂ, r ≠ 0 ∧ pderiv u r = 0 ∧ A * f + B * g = r := by
  let e := PD.eqU (k := ℂ) u
  have hF : Irreducible (e f) := (MulEquiv.irreducible_iff e.toMulEquiv).2 hf
  have hdeg : (e f).natDegree ≠ 0 := by
    intro h0
    apply hu
    apply e.injective
    rw [PD.eqU_pderiv, map_zero, Polynomial.eq_C_of_natDegree_eq_zero h0, Polynomial.derivative_C]
  have hG : ¬ e f ∣ e g := by
    intro h
    apply hg
    have := map_dvd e.symm h
    simpa using this
  obtain ⟨A, B, r, hr, h⟩ := exists_bezout_poly (e f) (e g) hF hdeg hG
  refine ⟨e.symm A, e.symm B, e.symm (Polynomial.C r), ?_, ?_, ?_⟩
  · rw [Ne, map_eq_zero_iff _ e.symm.injective, Polynomial.C_eq_zero]; exact hr
  · apply e.injective
    rw [PD.eqU_pderiv, AlgEquiv.apply_symm_apply, Polynomial.derivative_C, map_zero]
  · apply e.injective
    rw [map_add, map_mul, map_mul, AlgEquiv.apply_symm_apply, AlgEquiv.apply_symm_apply,
      AlgEquiv.apply_symm_apply, h]

end PTrans
end S45
end Circle
