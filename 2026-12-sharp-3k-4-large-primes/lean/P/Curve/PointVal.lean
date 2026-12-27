import Mathlib

/-!
# Valuations of a function field centred at a point of the line
-/

namespace CirclePlan.Curve

open Polynomial

/-- a valuation ring of `Ω` centred at the point `X = ζ` of the line over `k` -/
theorem exists_valuationSubring_at {k Ω : Type*} [Field k] [Field Ω] (φ : k[X] →+* Ω)
    (hφ : Function.Injective φ) (ζ : k) :
    ∃ B : ValuationSubring Ω, (∀ x : k, x ≠ 0 → B.valuation (φ (C x)) = 1) ∧
      B.valuation (φ (X - C ζ)) < 1 := by
  classical
  let J : Ideal k[X] := RingHom.ker (evalRingHom ζ)
  have : J.IsPrime := RingHom.ker_isPrime _
  have hunit : ∀ y : J.primeCompl, IsUnit (φ y) := by
    rintro ⟨y, hy⟩
    refine IsUnit.mk0 _ fun h => hy ?_
    have : y = 0 := hφ (by rw [h, map_zero])
    rw [this]; exact J.zero_mem
  let f :=
    IsLocalization.lift (M := J.primeCompl) (S := Localization.AtPrime J) (g := φ) hunit
  have hf : ∀ r, f (algebraMap _ _ r) = φ r := fun r => IsLocalization.lift_eq _ _
  obtain ⟨W, hle, hloc⟩ :=
    (LocalSubring.range (R := Localization.AtPrime J) (S := Ω) f).exists_le_valuationSubring
  have hrange : ∀ x, f x ∈ W := fun x => hle ⟨x, rfl⟩
  have key1 : ∀ r, φ r ∈ W := fun r => hf r ▸ hrange _
  have key2 : ∀ r, r ∉ J → (φ r)⁻¹ ∈ W := by
    intro r hr
    have hu : IsUnit (algebraMap _ (Localization.AtPrime J) r) :=
      (IsLocalization.AtPrime.isUnit_to_map_iff _ J r).mpr hr
    obtain ⟨y, hy⟩ := isUnit_iff_exists_inv.mp hu
    have h1 : φ r * f y = 1 := by rw [← hf, ← map_mul, hy, map_one]
    have : (φ r)⁻¹ = f y := (eq_inv_of_mul_eq_one_right h1).symm
    rw [this]; exact hrange _
  have key3 : ∀ r, r ∈ J → φ r ≠ 0 → (φ r)⁻¹ ∈ W → False := by
    intro r hr h0 hinv
    let x : (LocalSubring.range (R := Localization.AtPrime J) (S := Ω) f).toSubring :=
      ⟨φ r, ⟨algebraMap _ _ r, hf r⟩⟩
    have hxu : IsUnit (Subring.inclusion hle x) :=
      isUnit_iff_exists_inv.mpr ⟨⟨(φ r)⁻¹, hinv⟩, Subtype.ext (mul_inv_cancel₀ h0)⟩
    have hxu' : IsUnit x := hloc.map_nonunit _ hxu
    obtain ⟨⟨_, y, rfl⟩, hy⟩ := isUnit_iff_exists_inv.mp hxu'
    have h1 : f (algebraMap _ _ r * y) = 1 := by
      rw [map_mul, hf]; exact congrArg Subtype.val hy
    have hm : algebraMap _ (Localization.AtPrime J) r * y ∈
        IsLocalRing.maximalIdeal (Localization.AtPrime J) :=
      Ideal.mul_mem_right _ _ ((IsLocalization.AtPrime.to_map_mem_maximal_iff _ J r).mpr hr)
    have hu : IsUnit (1 - algebraMap _ (Localization.AtPrime J) r * y) := by
      convert IsLocalRing.isUnit_one_sub_self_of_mem_nonunits (R := Localization.AtPrime J) _
        ((IsLocalRing.mem_maximalIdeal _).mp hm)
    have := hu.map f
    rw [map_sub, map_one, h1, sub_self] at this
    exact not_isUnit_zero this
  refine ⟨W, fun x hx => ?_, ?_⟩
  · have hxJ : C x ∉ J := by
      intro h
      have : eval ζ (C x) = 0 := h
      rw [eval_C] at this; exact hx this
    have h1 : W.valuation (φ (C x)) ≤ 1 := (W.valuation_le_one_iff _).mpr (key1 _)
    have h2 : W.valuation (φ (C x))⁻¹ ≤ 1 := (W.valuation_le_one_iff _).mpr (key2 _ hxJ)
    have h0 : φ (C x) ≠ 0 := fun h => hx (C_eq_zero.mp (hφ (by rw [h, map_zero])))
    have hpos : 0 < W.valuation (φ (C x)) := by
      rw [pos_iff_ne_zero]; exact (Valuation.ne_zero_iff _).mpr h0
    rw [map_inv₀, inv_le_one₀ hpos] at h2
    exact le_antisymm h1 h2
  · have hJ : X - C ζ ∈ J := by
      change eval ζ (X - C ζ) = 0
      simp
    have h0 : φ (X - C ζ) ≠ 0 := fun h => X_sub_C_ne_zero ζ (hφ (by rw [h, map_zero]))
    have h1 : W.valuation (φ (X - C ζ)) ≤ 1 := (W.valuation_le_one_iff _).mpr (key1 _)
    refine lt_of_le_of_ne h1 fun h => key3 _ hJ h0 ?_
    rw [← W.valuation_le_one_iff, map_inv₀, h, inv_one]

/-- a valuation trivial on `k` is at most one on polynomials when it is so on `X - ζ` -/
private theorem val_poly_le_one {k Ω Γ : Type*} [Field k] [Field Ω]
    [LinearOrderedCommGroupWithZero Γ]
    (φ : k[X] →+* Ω) (w : Valuation Ω Γ) (ζ : k) (hc : ∀ x : k, x ≠ 0 → w (φ (C x)) = 1)
    (hζ : w (φ (X - C ζ)) < 1) (a : k[X]) : w (φ a) ≤ 1 := by
  have hC : ∀ x : k, w (φ (C x)) ≤ 1 := by
    intro x
    by_cases hx : x = 0
    · simp [hx]
    · exact (hc x hx).le
  have hX : w (φ X) ≤ 1 := by
    have : (X : k[X]) = (X - C ζ) + C ζ := by ring
    rw [this, map_add]
    exact w.map_add_le hζ.le (hC ζ)
  induction a using Polynomial.induction_on with
  | C a => exact hC a
  | add p q hp hq => rw [map_add]; exact w.map_add_le hp hq
  | monomial n a h =>
    rw [pow_succ, ← mul_assoc, map_mul, map_mul]
    exact mul_le_one h hX

/-- at a valuation trivial on `k` and centred at `ζ`, a polynomial has the valuation of its order at `ζ` -/
theorem val_poly_eq_pow {k Ω Γ : Type*} [Field k] [Field Ω] [LinearOrderedCommGroupWithZero Γ]
    (φ : k[X] →+* Ω) (w : Valuation Ω Γ) (ζ : k) (hc : ∀ x : k, x ≠ 0 → w (φ (C x)) = 1)
    (hζ : w (φ (X - C ζ)) < 1) (a : k[X]) (ha : a ≠ 0) :
    w (φ a) = w (φ (X - C ζ)) ^ (a.rootMultiplicity ζ) := by
  obtain ⟨q, hq, hnd⟩ := exists_eq_pow_rootMultiplicity_mul_and_not_dvd a ha ζ
  have hev : q.eval ζ ≠ 0 := fun h => hnd (dvd_iff_isRoot.mpr h)
  have hd : X - C ζ ∣ q - C (q.eval ζ) := dvd_iff_isRoot.mpr (by simp)
  obtain ⟨s, hs⟩ := hd
  have hq' : q = C (q.eval ζ) + (X - C ζ) * s := by rw [← hs]; ring
  have hwq : w (φ q) = 1 := by
    have hlt : w (φ ((X - C ζ) * s)) < w (φ (C (q.eval ζ))) := by
      rw [hc _ hev, map_mul, map_mul]
      calc w (φ (X - C ζ)) * w (φ s) ≤ w (φ (X - C ζ)) * 1 :=
            mul_le_mul_right (val_poly_le_one φ w ζ hc hζ s) _
        _ < 1 := by rwa [mul_one]
    conv_lhs => rw [hq', map_add]
    rw [w.map_add_eq_of_lt_left hlt, hc _ hev]
  conv_lhs => rw [hq]
  rw [map_mul, map_mul, hwq, mul_one, map_pow, map_pow]

/-- a root of unity is a simple root of `X^Q − 1` -/
theorem val_X_pow_sub_one {k Ω Γ : Type*} [Field k] [Field Ω] [LinearOrderedCommGroupWithZero Γ]
    (φ : k[X] →+* Ω) (w : Valuation Ω Γ) (ζ : k) (hc : ∀ x : k, x ≠ 0 → w (φ (C x)) = 1)
    (hζ : w (φ (X - C ζ)) < 1) (Q : ℕ) (hQ : (Q : k) ≠ 0) (h1 : ζ ^ Q = 1) :
    w (φ (X ^ Q - 1)) = w (φ (X - C ζ)) := by
  have hsep : (X ^ Q - 1 : k[X]).Separable := X_pow_sub_one_separable_iff.mpr hQ
  have hne : (X ^ Q - 1 : k[X]) ≠ 0 := hsep.ne_zero
  have hle := rootMultiplicity_le_one_of_separable hsep ζ
  have hpos : 0 < (X ^ Q - 1 : k[X]).rootMultiplicity ζ :=
    (rootMultiplicity_pos hne).mpr (by simp [IsRoot, h1])
  have hm : (X ^ Q - 1 : k[X]).rootMultiplicity ζ = 1 := by omega
  rw [val_poly_eq_pow φ w ζ hc hζ _ hne, hm, pow_one]

/-- the value group on `Frac k[T, T⁻¹]` at a valuation trivial on `k` centred at `T = ζ ≠ 0` -/
theorem val_laurentFrac {k Ω Γ : Type*} [Field k] [Field Ω] [LinearOrderedCommGroupWithZero Γ]
    (j : FractionRing (LaurentPolynomial k) →+* Ω) (w : Valuation Ω Γ) (ζ : k) (hζ0 : ζ ≠ 0)
    (hc : ∀ x : k, x ≠ 0 →
      w (j (algebraMap (LaurentPolynomial k) _ (LaurentPolynomial.C x))) = 1)
    (hζ : w (j (algebraMap (LaurentPolynomial k) _ (LaurentPolynomial.T 1 - LaurentPolynomial.C ζ))) < 1)
    (y : FractionRing (LaurentPolynomial k)) (hy : y ≠ 0) :
    ∃ m : ℤ, w (j y) =
      w (j (algebraMap (LaurentPolynomial k) _ (LaurentPolynomial.T 1 - LaurentPolynomial.C ζ))) ^ m := by
  set g : LaurentPolynomial k →+* Ω :=
    j.comp (algebraMap (LaurentPolynomial k) (FractionRing (LaurentPolynomial k))) with hg
  have hg_inj : Function.Injective g :=
    j.injective.comp (IsFractionRing.injective _ _)
  set φ : k[X] →+* Ω := g.comp Polynomial.toLaurent with hφdef
  have hφ_inj : Function.Injective φ := hg_inj.comp Polynomial.toLaurent_injective
  have hφC : ∀ x : k, φ (C x) = g (LaurentPolynomial.C x) := fun x => by
    simp [hφdef]
  have hφX : φ (X - C ζ) = g (LaurentPolynomial.T 1 - LaurentPolynomial.C ζ) := by
    simp [hφdef]
  set π := w (g (LaurentPolynomial.T 1 - LaurentPolynomial.C ζ)) with hπ
  have hc' : ∀ x : k, x ≠ 0 → w (φ (C x)) = 1 := fun x hx => by rw [hφC]; exact hc x hx
  have hζ' : w (φ (X - C ζ)) < 1 := by rw [hφX]; exact hζ
  have hπ0 : π ≠ 0 := by
    rw [hπ, ← hφX]
    exact (Valuation.ne_zero_iff _).mpr fun h => X_sub_C_ne_zero ζ (hφ_inj (by rw [h, map_zero]))
  have hT1 : w (g (LaurentPolynomial.T 1)) = 1 := by
    have : (LaurentPolynomial.T 1 : LaurentPolynomial k) =
        LaurentPolynomial.C ζ + (LaurentPolynomial.T 1 - LaurentPolynomial.C ζ) := by ring
    have h1 : w (g (LaurentPolynomial.C ζ)) = 1 := hc ζ hζ0
    have h2 : w (g (LaurentPolynomial.T 1 - LaurentPolynomial.C ζ)) < 1 := hζ
    rw [this, map_add, w.map_add_eq_of_lt_left (h2.trans_eq h1.symm)]
    exact h1
  have hTn : ∀ n : ℕ, w (g (LaurentPolynomial.T (n : ℤ))) = 1 := by
    intro n
    have : (LaurentPolynomial.T (n : ℤ) : LaurentPolynomial k) = LaurentPolynomial.T 1 ^ n := by
      rw [LaurentPolynomial.T_pow, mul_one]
    rw [this, map_pow, map_pow, hT1, one_pow]
  have key : ∀ f : LaurentPolynomial k, f ≠ 0 → ∃ m : ℕ, w (g f) = π ^ m := by
    intro f hf
    obtain ⟨n, f', hf'⟩ := f.exists_T_pow
    have hgf : w (g f) = w (φ f') := by
      have : φ f' = g f * g (LaurentPolynomial.T n) := by
        rw [← map_mul, ← hf']; rfl
      rw [this, map_mul, hTn, mul_one]
    have hf'0 : f' ≠ 0 := by
      rintro rfl
      rw [map_zero, map_zero] at hgf
      exact hf (hg_inj (by rw [map_zero]; exact (Valuation.zero_iff _).mp hgf))
    exact ⟨f'.rootMultiplicity ζ, by rw [hgf, val_poly_eq_pow φ w ζ hc' hζ' f' hf'0, hφX]⟩
  obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective (A := LaurentPolynomial k) y
  have hb0 : b ≠ 0 := nonZeroDivisors.ne_zero hb
  have ha0 : a ≠ 0 := by
    rintro rfl
    simp at hy
  obtain ⟨m, hm⟩ := key a ha0
  obtain ⟨n, hn⟩ := key b hb0
  refine ⟨(m : ℤ) - n, ?_⟩
  change w (j _) = π ^ _
  rw [map_div₀, map_div₀, zpow_sub₀ hπ0, zpow_natCast, zpow_natCast, ← hm, ← hn]
  rfl

end CirclePlan.Curve

#print axioms CirclePlan.Curve.exists_valuationSubring_at
#print axioms CirclePlan.Curve.val_poly_eq_pow
#print axioms CirclePlan.Curve.val_X_pow_sub_one
#print axioms CirclePlan.Curve.val_laurentFrac
