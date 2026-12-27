import P.S45.OnePoleEmbed

/-!
# S45/OnePoleFam — block T, coefficients: `λ_{s₀}(Y)(T^Q, G(T)ᵗ p)` as a polynomial in `p` over `𝕃[T]/(T^Q − z)`

`exists_coeff_family`: an element `Λ` of `CzbarX` lying in the eigen field is, under every compatible pair of
embeddings, the value of one polynomial `g` in `p` with coefficients in `𝕃[T]/(T^Q − z)`.
(`Λ = Σ ℓ_γ x^γ` with `ℓ_γ ∈ 𝕃`, `exists_LField_coeffs`; substitute `x = Ĝᵗ p`, where `Ĝ` is the grid matrix
evaluated at the root `r` of `T^Q = z`, a unit of `𝕃[T]/(T^Q − z)`.)
-/

noncomputable section

namespace Circle

namespace S45

namespace Sep

variable {m₁ m₂ m₃ : ℕ}

/-- a ring homomorphism from Laurent polynomials to a field sends `T^u` to the `u`-th power of the image of `T` -/
theorem laurent_map_T {R Ω : Type*} [CommSemiring R] [Field Ω] (h : LaurentPolynomial R →+* Ω) (u : ℤ) :
    h (LaurentPolynomial.T u) = h (LaurentPolynomial.T 1) ^ u := by
  have hn : ∀ n : ℕ, h (LaurentPolynomial.T (n : ℤ)) = h (LaurentPolynomial.T 1) ^ n := by
    intro n
    rw [← map_pow, LaurentPolynomial.T_pow, mul_one]
  obtain ⟨n, rfl | rfl⟩ := u.eq_nat_or_neg
  · rw [zpow_natCast, hn]
  · have h1 : h (LaurentPolynomial.T (-(n : ℤ))) * h (LaurentPolynomial.T (n : ℤ)) = 1 := by
      rw [← map_mul, ← LaurentPolynomial.T_add, neg_add_cancel, LaurentPolynomial.T_zero, map_one]
    rw [zpow_neg, zpow_natCast, ← hn]
    exact eq_inv_of_mul_eq_one_left h1

/-- the root of `T^Q = z` is a unit when `z ≠ 0` and `Q ≥ 1` -/
theorem exists_root_unit {𝕃 : Type*} [Field 𝕃] (z : 𝕃) (hz : z ≠ 0) (Q : ℕ) [NeZero Q] :
    ∃ rU : (AdjoinRoot (Polynomial.X ^ Q - Polynomial.C z : Polynomial 𝕃))ˣ,
      (rU : AdjoinRoot (Polynomial.X ^ Q - Polynomial.C z : Polynomial 𝕃)) = AdjoinRoot.root _ := by
  have h4 := AdjoinRoot.eval₂_root (Polynomial.X ^ Q - Polynomial.C z : Polynomial 𝕃)
  rw [Polynomial.eval₂_sub, Polynomial.eval₂_pow, Polynomial.eval₂_X, Polynomial.eval₂_C, sub_eq_zero] at h4
  refine ⟨Units.mkOfMulEqOne (AdjoinRoot.root _)
    (AdjoinRoot.root _ ^ (Q - 1) * AdjoinRoot.of _ z⁻¹) ?_, rfl⟩
  rw [← mul_assoc, ← pow_succ', Nat.sub_add_cancel (NeZero.pos Q), h4, ← map_mul, mul_inv_cancel₀ hz, map_one]

set_option synthInstance.maxHeartbeats 200000 in
set_option maxHeartbeats 1000000 in
open Polynomial in
/-- **block T, coefficients**: `λ_{s₀}(Y)(T^Q, G(T)ᵗ p)` is a polynomial `g` in `p` with coefficients in
`𝕃[T]/(T^Q − z)`, compatibly with every embedding -/
theorem exists_coeff_family {m₁ m₂ m₃ : ℕ} {T : Trio m₁ m₂ m₃} (ED : EigenData T) (s₀ : Fin ED.n)
    (Q : ℕ) [NeZero Q] (cl : Fin 3 → Bool) (Λ : Kbar m₁ m₂ m₃)
    (h1 : Λ ∈ CzbarX m₁ m₂ m₃) (h2 : Λ ∈ eigenField ED s₀) :
    ∃ g : MvPolynomial (Idx m₁ m₂ m₃) (AdjoinRoot (X ^ Q - C (zL ED s₀) : (LField ED s₀)[X])),
      ∀ (L : Type) [Field L] (φ : AdjoinRoot (X ^ Q - C (zL ED s₀) : (LField ED s₀)[X]) →+* L)
        (Ω : Type) [Field Ω] (ι : FTA m₁ m₂ m₃ →+* Ω) (ψb : Kbar m₁ m₂ m₃ →+* Ω) (j : L →+* Ω),
        (∀ f : MvPolynomial (ZX m₁ m₂ m₃) ℂ, ψb (polyBar f) = ι (substA T Q cl f)) →
        (∀ x : LField ED s₀, ψb (x : Kbar m₁ m₂ m₃) = j (φ (AdjoinRoot.of _ x))) →
        ι TF = j (φ (AdjoinRoot.root _)) →
        ψb Λ = MvPolynomial.eval₂ (j.comp φ) (fun a => ι (pF a)) g := by
  classical
  obtain ⟨S, ℓ, hΛ⟩ := exists_LField_coeffs ED s₀ Λ h1 h2
  have hz0 : zL ED s₀ ≠ 0 := fun h0 => zL_transcendental ED s₀ (h0 ▸ isAlgebraic_zero)
  obtain ⟨rU, hrU⟩ := exists_root_unit (zL ED s₀) hz0 Q
  let A := AdjoinRoot (X ^ Q - C (zL ED s₀) : (LField ED s₀)[X])
  let Gh : Idx m₁ m₂ m₃ → Idx m₁ m₂ m₃ → A := fun a' a =>
    if listOf a' = listOf a then
      ∑ u ∈ T.digitsOfArc Q cl a,
        AdjoinRoot.of _ (algebraMap ℂ (LField ED s₀)
          (zeta Q ^ ((jIndex a' : ℤ) * u) / T.Dprime Q cl (listOf a) u)) * ((rU ^ u : Aˣ) : A)
    else 0
  let xh : Idx m₁ m₂ m₃ → MvPolynomial (Idx m₁ m₂ m₃) A := fun a =>
    ∑ a', MvPolynomial.X a' * MvPolynomial.C (Gh a' a)
  refine ⟨∑ γ ∈ S, MvPolynomial.C (AdjoinRoot.of _ (ℓ γ)) * γ.prod fun a e => xh a ^ e, ?_⟩
  intro L _ φ Ω _ ι ψb j hS hL hT
  let h : A →+* Ω := j.comp φ
  have hc : ∀ c : ℂ, ι (cC c) = h (AdjoinRoot.of _ (algebraMap ℂ (LField ED s₀) c)) := by
    intro c
    have e1 : substA T Q cl (MvPolynomial.C c) = cC c := MvPolynomial.eval₂Hom_C _ _ _
    have e2 : (polyBar (MvPolynomial.C c) : Kbar m₁ m₂ m₃) =
        ((algebraMap ℂ (LField ED s₀) c : LField ED s₀) : Kbar m₁ m₂ m₃) := by
      show (polyZ (MvPolynomial.C c) : Kbar m₁ m₂ m₃) = _
      rw [← MvPolynomial.algebraMap_eq, AlgHom.commutes]
      rfl
    rw [← e1, ← hS, e2, hL]
    rfl
  have hTu : ∀ u : ℤ, ι (algebraMap (LaurentPolynomial (Fp m₁ m₂ m₃)) (FTA m₁ m₂ m₃) (LaurentPolynomial.T u)) =
      h ((rU ^ u : Aˣ) : A) := by
    intro u
    have e1 := laurent_map_T (ι.comp (algebraMap (LaurentPolynomial (Fp m₁ m₂ m₃)) (FTA m₁ m₂ m₃))) u
    have e2 : (ι.comp (algebraMap (LaurentPolynomial (Fp m₁ m₂ m₃)) (FTA m₁ m₂ m₃))) (LaurentPolynomial.T 1) =
        h (rU : A) := by
      rw [hrU]
      exact hT
    have e3 := congrArg Units.val (map_zpow (Units.map (h : A →* Ω)) rU u)
    rw [Units.val_zpow_eq_zpow_val] at e3
    rw [e2] at e1
    exact e1.trans e3.symm
  let k : LaurentPolynomial (Fp m₁ m₂ m₃) →+* Ω :=
    ι.comp (algebraMap (LaurentPolynomial (Fp m₁ m₂ m₃)) (FTA m₁ m₂ m₃))
  have hG : ∀ a' a, ι (GA T Q cl a' a) = h (Gh a' a) := by
    intro a' a
    show k (gridL T Q cl a' a) = h (Gh a' a)
    unfold gridL
    simp only [Gh]
    split_ifs
    · rw [map_sum k, map_sum h]
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [map_mul k, map_mul h, ← hTu, ← hc]
      rfl
    · rw [map_zero k, map_zero h]
  let E : MvPolynomial (Idx m₁ m₂ m₃) A →+* Ω := MvPolynomial.eval₂Hom h (fun a => ι (pF a))
  have hx : ∀ a, ψb (xBar a) = E (xh a) := by
    intro a
    have e1 : (xBar a : Kbar m₁ m₂ m₃) = polyBar (MvPolynomial.X (some a)) := rfl
    have e2 : substA T Q cl (MvPolynomial.X (some a)) = xA T Q cl a := MvPolynomial.eval₂Hom_X' _ _ _
    rw [e1, hS, e2]
    unfold xA
    simp only [xh]
    rw [map_sum ι, map_sum E]
    refine Finset.sum_congr rfl fun a' _ => ?_
    rw [map_mul ι, map_mul E, hG]
    congr 1
    · exact (MvPolynomial.eval₂Hom_X' h (fun a => ι (pF a)) a').symm
    · exact (MvPolynomial.eval₂Hom_C h (fun a => ι (pF a)) (Gh a' a)).symm
  show ψb Λ = E _
  rw [hΛ, map_sum ψb, map_sum E]
  refine Finset.sum_congr rfl fun γ _ => ?_
  rw [map_mul ψb, map_mul E, hL, polyBar_monomial_some, map_finsuppProd ψb, map_finsuppProd E]
  congr 1
  · exact (MvPolynomial.eval₂Hom_C h (fun a => ι (pF a)) _).symm
  · refine Finsupp.prod_congr fun a _ => ?_
    rw [map_pow ψb, map_pow E, hx]

end Sep

end S45

end Circle

#print axioms Circle.S45.Sep.exists_coeff_family
