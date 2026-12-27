import P.Curve.MinorProd

/-!
# Roots at the generic point and at generic specializations (for `MonodromyTransfer`)

`A` a domain with fraction field `K`, `P₀ ∈ A[X]` separable over `K`. A certificate `a P₀ + b P₀' = r`, `r ≠ 0`
in `A` (`exists_sep_cert`); at any `φ : A → L` with `φ r ≠ 0`, `φ(P₀)` is separable. Enumerations of the `N`
distinct roots of a separable split polynomial (`exists_enum`).
-/

open Polynomial

namespace CirclePlan.Curve

variable {A : Type*} [CommRing A] [IsDomain A]

/-- a separability certificate with coefficients in `A` -/
theorem exists_sep_cert (P₀ : A[X]) (hsep : (P₀.map (algebraMap A (FractionRing A))).Separable) :
    ∃ (a b : A[X]) (r : A), r ≠ 0 ∧ a * P₀ + b * derivative P₀ = C r := by
  obtain ⟨a₀, b₀, h⟩ := (separable_def' _).mp hsep
  obtain ⟨u, hu, hua⟩ := IsLocalization.integerNormalization_spec (nonZeroDivisors A) a₀
  obtain ⟨v, hv, hvb⟩ := IsLocalization.integerNormalization_spec (nonZeroDivisors A) b₀
  set a := IsLocalization.integerNormalization (nonZeroDivisors A) a₀
  set b := IsLocalization.integerNormalization (nonZeroDivisors A) b₀
  refine ⟨C v * a, C u * b, u * v, mul_ne_zero (nonZeroDivisors.ne_zero hu) (nonZeroDivisors.ne_zero hv),
    ?_⟩
  apply Polynomial.map_injective (algebraMap A (FractionRing A)) (IsFractionRing.injective _ _)
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C, hua, hvb]
  rw [Algebra.smul_def, Algebra.smul_def]
  simp only [Polynomial.algebraMap_apply, map_mul]
  have : C (algebraMap A (FractionRing A) v) * (C (algebraMap A (FractionRing A) u) * a₀) *
      P₀.map (algebraMap A (FractionRing A)) + C (algebraMap A (FractionRing A) u) *
      (C (algebraMap A (FractionRing A) v) * b₀) * derivative (P₀.map (algebraMap A (FractionRing A))) =
      C (algebraMap A (FractionRing A) u) * C (algebraMap A (FractionRing A) v) *
        (a₀ * P₀.map (algebraMap A (FractionRing A)) + b₀ * derivative (P₀.map (algebraMap A (FractionRing A)))) := by
    ring
  rw [← Polynomial.derivative_map, this, h, mul_one]

omit [IsDomain A] in
/-- separability survives specialization where the certificate's constant does not vanish -/
theorem separable_map_of_cert {L : Type*} [Field L] (φ : A →+* L) {P₀ a b : A[X]} {r : A}
    (hab : a * P₀ + b * derivative P₀ = C r) (hr : φ r ≠ 0) : (P₀.map φ).Separable := by
  rw [separable_def']
  refine ⟨C (φ r)⁻¹ * a.map φ, C (φ r)⁻¹ * b.map φ, ?_⟩
  have := congrArg (Polynomial.map φ) hab
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C, ← derivative_map] at this
  rw [mul_assoc, mul_assoc, ← mul_add, this, ← C_mul, inv_mul_cancel₀ hr, C_1]

/-- an enumeration of the `N` distinct roots of a separable split polynomial of degree `N` -/
theorem exists_enum {L : Type*} [Field L] (q : L[X]) (hsep : q.Separable) (hsplit : q.Splits) :
    ∃ y : Fin q.natDegree → L, Function.Injective y ∧ Finset.univ.val.map y = q.roots := by
  classical
  have hnd := nodup_roots hsep
  have hcard : q.roots.toFinset.card = q.natDegree := by
    rw [Multiset.toFinset_card_of_nodup hnd, ← hsplit.natDegree_eq_card_roots]
  set e := q.roots.toFinset.equivFin
  refine ⟨fun i => (e.symm (Fin.cast hcard.symm i) : L), fun i j hij => ?_, ?_⟩
  · have := Subtype.ext hij
    simpa using this
  · have : Finset.univ.val.map (fun i : Fin q.natDegree => (e.symm (Fin.cast hcard.symm i) : L)) =
        q.roots.toFinset.val := by
      refine (Multiset.Nodup.ext ((Multiset.nodup_map_iff_of_injective (fun i j hij => by
          have := Subtype.ext hij; simpa using this)).mpr Finset.univ.nodup)
        q.roots.toFinset.nodup).mpr fun t => ?_
      simp only [Multiset.mem_map, Finset.mem_val, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨i, rfl⟩; exact (e.symm _).2
      · intro ht
        refine ⟨Fin.cast hcard (e ⟨t, ht⟩), ?_⟩
        simp
    rw [this, Multiset.toFinset_val, hnd.dedup]

end CirclePlan.Curve
