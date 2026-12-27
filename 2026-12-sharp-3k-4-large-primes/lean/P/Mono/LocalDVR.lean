import Mathlib.RingTheory.DiscreteValuationRing.Basic
import Mathlib.RingTheory.UniqueFactorizationDomain.Multiplicity
import Mathlib.RingTheory.Localization.AtPrime.Basic

/-!
# Mono/LocalDVR — the localization of a UFD at a prime element is a DVR

`A` a domain in which every nonzero element has finite multiplicity for the prime `π` (e.g. a UFD); then
`A_(π)` is a discrete valuation ring with uniformizer `π` (`isDVR_atPrime`), and elements prime to `π` become
units (`isUnit_algebraMap_of_not_dvd`). No Noetherian hypothesis (used for `ℂ[ξ]` in infinitely many
variables).
-/

open IsLocalRing

namespace CirclePlan.Mono

variable {A : Type*} [CommRing A] [IsDomain A] [UniqueFactorizationMonoid A] (π : A) (hπ : Prime π)
  [(Ideal.span {π}).IsPrime]


omit [IsDomain A] [UniqueFactorizationMonoid A] in
theorem isUnit_algebraMap_of_not_dvd {b : A} (hb : ¬ π ∣ b) : IsUnit (algebraMap A (Localization.AtPrime (Ideal.span {π})) b) :=
  (IsLocalization.AtPrime.isUnit_to_map_iff (Localization.AtPrime (Ideal.span {π})) (Ideal.span {π}) b).mpr
    (by rwa [Ideal.primeCompl, Submonoid.mem_mk, Subsemigroup.mem_mk, Set.mem_compl_iff,
      SetLike.mem_coe, Ideal.mem_span_singleton])

omit [(Ideal.span {π}).IsPrime] in
include hπ in
theorem exists_pow_mul_of_ne_zero {a : A} (ha : a ≠ 0) : ∃ (n : ℕ) (b : A), a = π ^ n * b ∧ ¬ π ∣ b := by
  have hfin := FiniteMultiplicity.of_prime_left hπ ha
  obtain ⟨b, hb⟩ := pow_multiplicity_dvd π a
  refine ⟨multiplicity π a, b, hb, fun ⟨c, hc⟩ => ?_⟩
  have : π ^ (multiplicity π a + 1) ∣ a := ⟨c, by
    calc a = π ^ multiplicity π a * b := hb
      _ = π ^ (multiplicity π a + 1) * c := by rw [hc, pow_succ]; ring⟩
  exact hfin.not_pow_dvd_of_multiplicity_lt (Nat.lt_succ_self _) this

omit [IsDomain A] [UniqueFactorizationMonoid A] in
theorem maximalIdeal_atPrime : maximalIdeal (Localization.AtPrime (Ideal.span {π})) = Ideal.span {algebraMap A (Localization.AtPrime (Ideal.span {π})) π} := by
  rw [← IsLocalization.AtPrime.map_eq_maximalIdeal (Ideal.span {π}) (Localization.AtPrime (Ideal.span {π})), Ideal.map_span,
    Set.image_singleton]

omit [UniqueFactorizationMonoid A] in
include hπ in
theorem irreducible_algebraMap_atPrime : Irreducible (algebraMap A (Localization.AtPrime (Ideal.span {π})) π) := by
  have h0 : algebraMap A (Localization.AtPrime (Ideal.span {π})) π ≠ 0 := by
    rw [Ne, ← map_zero (algebraMap A (Localization.AtPrime (Ideal.span {π})))]
    exact fun h => hπ.ne_zero (IsLocalization.injective (M := (Ideal.span {π}).primeCompl)
      (Localization.AtPrime (Ideal.span {π})) (Ideal.primeCompl_le_nonZeroDivisors _) h)
  have hprime : (Ideal.span {algebraMap A (Localization.AtPrime (Ideal.span {π})) π}).IsPrime := by
    rw [← maximalIdeal_atPrime π]; infer_instance
  exact ((Ideal.span_singleton_prime h0).mp hprime).irreducible

include hπ in
theorem isDVR_atPrime : IsDiscreteValuationRing (Localization.AtPrime (Ideal.span {π})) := by
  refine IsDiscreteValuationRing.ofHasUnitMulPowIrreducibleFactorization
    ⟨algebraMap A (Localization.AtPrime (Ideal.span {π})) π, irreducible_algebraMap_atPrime π hπ, fun {x} hx => ?_⟩
  obtain ⟨⟨a, s⟩, rfl⟩ := IsLocalization.mk'_surjective (Ideal.span {π}).primeCompl x
  have ha : a ≠ 0 := by
    rintro rfl; exact hx (by simp)
  obtain ⟨n, b, rfl, hb⟩ := exists_pow_mul_of_ne_zero π hπ ha
  set ub := (isUnit_algebraMap_of_not_dvd π hb).unit
  set us := (IsLocalization.map_units (Localization.AtPrime (Ideal.span {π})) s).unit
  refine ⟨n, ub * us⁻¹, ?_⟩
  rw [eq_comm, IsLocalization.mk'_eq_iff_eq_mul, map_mul, map_pow, Units.val_mul, mul_assoc, mul_assoc]
  congr 1
  have h1 : (ub : Localization.AtPrime (Ideal.span {π})) = algebraMap A _ b := IsUnit.unit_spec _
  have h2 : (us : Localization.AtPrime (Ideal.span {π})) = algebraMap A _ s := IsUnit.unit_spec _
  rw [← h1, ← h2, Units.inv_mul, mul_one]
