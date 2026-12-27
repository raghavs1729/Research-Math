import Mathlib

/-!
# QD/CPGauss — two algebra lemmas for the generic graph point (block B5)

* `dvd_of_eval_eq_zero` (Gauss step): `R` a UFD, `F ∈ R[X]` irreducible, `ev : R[X] → Ω` a ring map into a field,
  injective on `R`, with `ev F = 0`. Then `F ∣ G` for every `G` with `ev G = 0`.
* `injective_of_transcendental_of_algebraicIndependent`: `w` transcendental over `k`, `c` algebraically independent over
  a subfield `N ∋ k, w`; then `k[w][c]` embeds: `MvPolynomial ι (Polynomial k) → M` is injective.
-/

open Polynomial

noncomputable section

namespace Circle.CP

/-- **Gauss step** -/
theorem dvd_of_eval_eq_zero {R Ω : Type*} [CommRing R] [IsDomain R] [UniqueFactorizationMonoid R] [Field Ω]
    (ev : R[X] →+* Ω) (hinj : Function.Injective (ev.comp C)) {F : R[X]} (hF : Irreducible F)
    (hF0 : ev F = 0) {G : R[X]} (hG : ev G = 0) : F ∣ G := by
  classical
  letI : NormalizedGCDMonoid R := Classical.choice inferInstance
  let K := FractionRing R
  let ι : K →+* Ω := IsFractionRing.lift (g := ev.comp C) hinj
  have hι : ∀ r : R, ι (algebraMap R K r) = ev (C r) := fun r => IsFractionRing.lift_algebraMap hinj r
  let evK : K[X] →+* Ω := eval₂RingHom ι (ev X)
  have hev : ∀ P : R[X], evK (P.map (algebraMap R K)) = ev P := by
    intro P
    show eval₂ ι (ev X) (P.map (algebraMap R K)) = ev P
    rw [eval₂_map]
    have : (ι.comp (algebraMap R K)) = ev.comp C := RingHom.ext hι
    rw [this]
    conv_rhs => rw [← Polynomial.eval₂_C_X (p := P)]
    rw [Polynomial.hom_eval₂]
  -- `F` has positive degree, hence is primitive
  have hdeg : F.natDegree ≠ 0 := by
    intro h0
    obtain ⟨r, hr⟩ := natDegree_eq_zero.1 h0
    rw [← hr] at hF0
    have : r = 0 := hinj (by simpa using hF0)
    exact hF.ne_zero (by rw [← hr, this, map_zero])
  have hprim : F.IsPrimitive := hF.isPrimitive hdeg
  have hirrK : Irreducible (F.map (algebraMap R K)) :=
    (hprim.irreducible_iff_irreducible_map_fraction_map).1 hF
  have hdvd : F.map (algebraMap R K) ∣ G.map (algebraMap R K) := by
    by_contra hnd
    have hcop : IsCoprime (F.map (algebraMap R K)) (G.map (algebraMap R K)) :=
      (hirrK.coprime_iff_not_dvd).2 hnd
    obtain ⟨a, b, hab⟩ := hcop
    have := congrArg evK hab
    rw [map_add, map_mul, map_mul, hev, hev, hF0, hG, mul_zero, mul_zero, add_zero, map_one] at this
    exact zero_ne_one this
  exact hprim.dvd_of_fraction_map_dvd_fraction_map (K := K) hdvd

/-- **joint independence**: `w` transcendental over `k` and `c` algebraically independent over a subfield containing
`k` and `w` -/
theorem injective_of_transcendental_of_algebraicIndependent {k M ι : Type*} [Field k] [Field M] [Algebra k M]
    (N : Subfield M) (hk : ∀ a : k, algebraMap k M a ∈ N) (w : M) (hwN : w ∈ N)
    (hw : ∀ p : k[X], aeval w p = 0 → p = 0) (c : ι → M) (hc : AlgebraicIndependent N c) :
    Function.Injective (MvPolynomial.eval₂Hom ((aeval w : k[X] →ₐ[k] M) : k[X] →+* M) c) := by
  classical
  let φ : k[X] →+* N := ((aeval w : k[X] →ₐ[k] M) : k[X] →+* M).codRestrict N (by
    intro p
    show aeval w p ∈ N
    rw [aeval_def, eval₂_eq_sum_range]
    exact Subfield.sum_mem _ fun n _ => N.mul_mem (hk _) (N.pow_mem hwN n))
  have hφ : Function.Injective φ := by
    rw [injective_iff_map_eq_zero]
    intro p hp
    exact hw p (congrArg Subtype.val hp)
  rw [injective_iff_map_eq_zero]
  intro P hP
  have h1 : MvPolynomial.aeval c (MvPolynomial.map φ P) = 0 := by
    rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_map]
    exact hP
  have h2 := (algebraicIndependent_iff.1 hc) _ h1
  exact MvPolynomial.map_injective φ hφ (h2.trans (map_zero _).symm)

end Circle.CP
