import Mathlib.RingTheory.Polynomial.GaussLemma
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.RingTheory.RootsOfUnity.Complex

/-!
# QF/Bezout — from "no repeated factor but `X`" over `ℂ[ξ]` to generic simple nonzero roots

For `P ∈ ℂ[ξ][X]`, `P ≠ 0`, whose only repeated irreducible factor (if any) is `X`:
* over `K = ℂ(ξ)` every irreducible common factor of `P` and `P'` is associated to `X` (Gauss's lemma);
* so `gcd(P, P') ~ X^j` and `A P + B P' = X^j` over `K`; clearing denominators, `A₀ P + B₀ P' = c X^j`
  with `0 ≠ c ∈ ℂ[ξ]`;
* at every `ξ` with `c(ξ) ≠ 0`, `P_ξ` and `P_ξ'` have no common nonzero root (**`generic_simple`**).
-/

open Polynomial

noncomputable section

namespace Circle.QF

lemma sq_dvd_of_dvd_deriv {K : Type*} [Field K] [CharZero K] {p q : K[X]} (hq : Irreducible q)
    (h1 : q ∣ p) (h2 : q ∣ derivative p) : q ^ 2 ∣ p := by
  obtain ⟨h, rfl⟩ := h1
  rw [derivative_mul] at h2
  have h3 : q ∣ derivative q * h := (dvd_add_left (dvd_mul_right q _)).1 h2
  rcases hq.prime.dvd_or_dvd h3 with h4 | h4
  · exfalso
    have hdeg : q.natDegree ≠ 0 := by
      intro h0
      rw [Polynomial.eq_C_of_natDegree_eq_zero h0] at hq
      exact hq.not_isUnit (isUnit_C.2 (Ne.isUnit fun h => hq.ne_zero (by rw [h, C_0])))
    have hd0 : derivative q ≠ 0 := fun h => hdeg (natDegree_eq_zero_of_derivative_eq_zero h)
    have := Polynomial.natDegree_le_of_dvd h4 hd0
    have := natDegree_derivative_lt hdeg
    omega
  · obtain ⟨k, rfl⟩ := h4
    exact ⟨k, by ring⟩

variable {R : Type*} [CommRing R] [IsDomain R] [UniqueFactorizationMonoid R]

lemma exists_primitive_assoc {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K]
    [NormalizedGCDMonoid R] {q : K[X]} (hq : q ≠ 0) :
    ∃ g₀ : R[X], g₀.IsPrimitive ∧ Associated (g₀.map (algebraMap R K)) q := by
  set q₁ := IsLocalization.integerNormalization (nonZeroDivisors R) q
  obtain ⟨b, hb, hbq⟩ := IsLocalization.integerNormalization_spec (nonZeroDivisors R) q
  have hq₁ : q₁ ≠ 0 := by
    rw [Ne, IsFractionRing.integerNormalization_eq_zero_iff]; exact hq
  refine ⟨q₁.primPart, isPrimitive_primPart q₁, ?_⟩
  have hinj := IsFractionRing.injective R K
  have hc : algebraMap R K q₁.content ≠ 0 := by
    rw [Ne, map_eq_zero_iff _ hinj, content_eq_zero_iff]; exact hq₁
  have hb0 : algebraMap R K b ≠ 0 := by
    rw [Ne, map_eq_zero_iff _ hinj]; exact nonZeroDivisors.ne_zero hb
  have e : q₁.primPart.map (algebraMap R K) * C (algebraMap R K q₁.content) =
      q * C (algebraMap R K b) := by
    have := congrArg (Polynomial.map (algebraMap R K)) q₁.eq_C_content_mul_primPart
    rw [hbq, Polynomial.map_mul, map_C, Algebra.smul_def, algebraMap_apply] at this
    rw [mul_comm q, this]; ring
  exact (associated_mul_unit_right _ _ (isUnit_C.2 (Ne.isUnit hc))).trans
    (e ▸ associated_mul_unit_left _ _ (isUnit_C.2 (Ne.isUnit hb0)))

variable [IsGCDMonoid R]

/-- over the fraction field, common irreducible factors of `P` and `P'` are associated to `X` -/
lemma irreducible_common_assoc_X {K : Type*} [Field K] [CharZero K] [Algebra R K] [IsFractionRing R K]
    {P : R[X]}
    (hkey : ∀ g : R[X], Irreducible g → g ^ 2 ∣ P → Associated g X) {q : K[X]} (hq : Irreducible q)
    (h1 : q ∣ P.map (algebraMap R K)) (h2 : q ∣ derivative (P.map (algebraMap R K))) :
    Associated q X := by
  letI : NormalizedGCDMonoid R := Classical.arbitrary (NormalizedGCDMonoid R)
  have hsq := sq_dvd_of_dvd_deriv hq h1 h2
  obtain ⟨g₀, hg₀p, hg₀⟩ := exists_primitive_assoc (R := R) (K := K) hq.ne_zero
  have hg₀irr : Irreducible g₀ :=
    (hg₀p.irreducible_iff_irreducible_map_fraction_map (K := K)).2 (hg₀.symm.irreducible hq)
  have hsqP : g₀ ^ 2 ∣ P := by
    have hp2 : (g₀ ^ 2).IsPrimitive := by rw [sq]; exact hg₀p.mul hg₀p
    apply hp2.dvd_of_fraction_map_dvd_fraction_map (K := K)
    rw [Polynomial.map_pow]
    exact (hg₀.pow_pow (n := 2)).dvd.trans hsq
  have h3 := (hkey g₀ hg₀irr hsqP).map (Polynomial.mapRingHom (algebraMap R K))
  rw [coe_mapRingHom, Polynomial.map_X] at h3
  exact hg₀.symm.trans h3

/-- **generic simple nonzero roots** -/
theorem generic_simple {σ : Type*} (P : (MvPolynomial σ ℂ)[X]) (hP : P ≠ 0)
    (hkey : ∀ g : (MvPolynomial σ ℂ)[X], Irreducible g → g ^ 2 ∣ P → Associated g X) :
    ∃ c : MvPolynomial σ ℂ, c ≠ 0 ∧ ∀ ξ : σ → ℂ, MvPolynomial.eval ξ c ≠ 0 → ∀ r : ℂ, r ≠ 0 →
      (P.map (MvPolynomial.eval ξ)).IsRoot r → ¬ (derivative (P.map (MvPolynomial.eval ξ))).IsRoot r := by
  classical
  set K := FractionRing (MvPolynomial σ ℂ)
  have hinj := IsFractionRing.injective (MvPolynomial σ ℂ) K
  haveI : CharZero K := charZero_of_injective_algebraMap (algebraMap ℂ K).injective
  set PK := P.map (algebraMap (MvPolynomial σ ℂ) K)
  have hPK : PK ≠ 0 := (Polynomial.map_ne_zero_iff hinj).2 hP
  set d := EuclideanDomain.gcd PK (derivative PK)
  have hd0 : d ≠ 0 := fun h => hPK (EuclideanDomain.gcd_eq_zero_iff.1 h).1
  have hdiv : ∀ a : K[X], a ∣ d → ∃ j, Associated a (X ^ j) := by
    intro a
    induction a using UniqueFactorizationMonoid.induction_on_prime with
    | h₁ => intro h; exact absurd (zero_dvd_iff.1 h) hd0
    | h₂ x hx => intro _; exact ⟨0, by rw [pow_zero]; exact associated_one_iff_isUnit.2 hx⟩
    | h₃ a p _ hp ih =>
      intro h
      obtain ⟨j, hj⟩ := ih ((dvd_mul_left a p).trans h)
      have hpd := (dvd_mul_right p a).trans h
      have hpX := irreducible_common_assoc_X hkey hp.irreducible
        (hpd.trans (EuclideanDomain.gcd_dvd_left _ _)) (hpd.trans (EuclideanDomain.gcd_dvd_right _ _))
      exact ⟨j + 1, by rw [pow_succ']; exact hpX.mul_mul hj⟩
  obtain ⟨j, u, hu⟩ := hdiv d dvd_rfl
  -- `PK a + PK' b = X^j`
  set a := EuclideanDomain.gcdA PK (derivative PK) * (u : K[X])
  set b := EuclideanDomain.gcdB PK (derivative PK) * (u : K[X])
  have hab : PK * a + derivative PK * b = X ^ j := by
    rw [← hu, show d = EuclideanDomain.gcd PK (derivative PK) from rfl, EuclideanDomain.gcd_eq_gcd_ab]; ring
  -- clearing denominators
  obtain ⟨ba, hba, hba'⟩ := IsLocalization.integerNormalization_spec (nonZeroDivisors (MvPolynomial σ ℂ)) a
  obtain ⟨bb, hbb, hbb'⟩ := IsLocalization.integerNormalization_spec (nonZeroDivisors (MvPolynomial σ ℂ)) b
  set a₁ := IsLocalization.integerNormalization (nonZeroDivisors (MvPolynomial σ ℂ)) a
  set b₁ := IsLocalization.integerNormalization (nonZeroDivisors (MvPolynomial σ ℂ)) b
  set c : MvPolynomial σ ℂ := ba * bb
  have hc : c ≠ 0 := mul_ne_zero (nonZeroDivisors.ne_zero hba) (nonZeroDivisors.ne_zero hbb)
  have hid : P * (C (bb : MvPolynomial σ ℂ) * a₁) + derivative P * (C (ba : MvPolynomial σ ℂ) * b₁) =
      C c * X ^ j := by
    apply Polynomial.map_injective _ hinj
    simp only [Polynomial.map_add, Polynomial.map_mul, map_C, Polynomial.map_pow, Polynomial.map_X,
      ← derivative_map, hba', hbb', Algebra.smul_def, algebraMap_apply]
    rw [map_mul, C_mul, ← hab]
    ring
  refine ⟨c, hc, fun ξ hξ r hr h1 h2 => ?_⟩
  have h3 := congrArg (Polynomial.map (MvPolynomial.eval ξ)) hid
  simp only [Polynomial.map_add, Polynomial.map_mul, map_C, Polynomial.map_pow, Polynomial.map_X,
    ← derivative_map] at h3
  have h4 := congrArg (Polynomial.eval r) h3
  simp only [eval_add, eval_mul, h1.eq_zero, h2.eq_zero, zero_mul, add_zero, eval_C, eval_pow,
    eval_X] at h4
  exact mul_ne_zero hξ (pow_ne_zero _ hr) h4.symm

end Circle.QF
