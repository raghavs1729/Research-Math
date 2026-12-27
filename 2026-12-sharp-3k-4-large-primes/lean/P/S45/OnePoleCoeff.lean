import P.S45.PCoverGrid

/-!
# S45/OnePoleCoeff — the coefficients of an element of `\overline{ℂ(z)}[x]` in the eigen field lie in `𝕃`

`exists_LField_coeffs`: an element of `CzbarX` lying in `eigenField ED s` is a polynomial in the `x_a` with
coefficients in `𝕃 = LField ED s`. (Write it as a polynomial in `x̄` with coefficients algebraic over `ℂ[z]`,
`CzbarX_le`; an automorphism fixing the eigen field fixes the element and the monomials, hence the coefficients,
since the `x̄_a` are algebraically independent over the algebraic elements, `indep_algZ`.)
-/

open MvPolynomial Module

noncomputable section

namespace Circle

namespace S45

namespace Sep

variable {m₁ m₂ m₃ : ℕ}

local notation "𝕂" => Kbar m₁ m₂ m₃

/-- the monomial `x^γ` in `K̄` -/
theorem polyBar_monomial_some (γ : Idx m₁ m₂ m₃ →₀ ℕ) :
    (polyBar (MvPolynomial.monomial (γ.mapDomain some) (1 : ℂ)) : 𝕂) = γ.prod fun a e => xBar a ^ e := by
  classical
  show (polyZ (MvPolynomial.monomial (γ.mapDomain some) (1 : ℂ)) : 𝕂) = _
  rw [MvPolynomial.monomial_eq, map_mul, Finsupp.prod_mapDomain_index_inj (Option.some_injective _)]
  have h1 : (polyZ (MvPolynomial.C (1 : ℂ) : MvPolynomial (ZX m₁ m₂ m₃) ℂ) : 𝕂) = 1 := by
    rw [MvPolynomial.C_1, map_one]
  rw [h1, one_mul, Finsupp.prod, map_prod, Finsupp.prod]
  refine Finset.prod_congr rfl fun a _ => ?_
  rw [map_pow]
  rfl

/-- an element of `CzbarX` lying in the eigen field is a polynomial in `x` with coefficients in
`𝕃 = LField ED s` -/
theorem exists_LField_coeffs {m₁ m₂ m₃ : ℕ} {T : Trio m₁ m₂ m₃} (ED : EigenData T) (s : Fin ED.n)
    (Λ : Kbar m₁ m₂ m₃) (h1 : Λ ∈ CzbarX m₁ m₂ m₃) (h2 : Λ ∈ eigenField ED s) :
    ∃ (S : Finset (Idx m₁ m₂ m₃ →₀ ℕ)) (ℓ : (Idx m₁ m₂ m₃ →₀ ℕ) → LField ED s),
      Λ = ∑ γ ∈ S, ((ℓ γ : LField ED s) : Kbar m₁ m₂ m₃) *
        polyBar (MvPolynomial.monomial (γ.mapDomain some) (1 : ℂ)) := by
  classical
  obtain ⟨P, hP⟩ := CzbarX_le h1
  change MvPolynomial.aeval xBar P = Λ at hP
  have hfix : ∀ m, ((P.coeff m : algZ m₁ m₂ m₃) : Kbar m₁ m₂ m₃) ∈ eigenField ED s := by
    intro m
    rw [← InfiniteGalois.fixedField_fixingSubgroup (eigenField ED s), IntermediateField.mem_fixedField_iff]
    intro σ hσ
    have hσg : σ Λ = Λ := (IntermediateField.mem_fixingSubgroup_iff _ _).1 hσ Λ h2
    have h1 : MvPolynomial.aeval xBar (P.map (conjZ σ)) = MvPolynomial.aeval xBar P := by
      rw [← conj_aeval, hP, hσg]
    have h2 := indep_algZ.eq_iff.1 h1
    have h3 := congrArg (fun Q : MvPolynomial (Idx m₁ m₂ m₃) (algZ m₁ m₂ m₃) => Q.coeff m) h2
    simp only [MvPolynomial.coeff_map] at h3
    exact congrArg Subtype.val h3
  refine ⟨P.support, fun γ => ⟨((P.coeff γ : algZ m₁ m₂ m₃) : Kbar m₁ m₂ m₃),
    mem_LField.2 ⟨hfix γ, (P.coeff γ).2⟩⟩, ?_⟩
  rw [← hP]
  conv_lhs => rw [P.as_sum]
  rw [map_sum]
  refine Finset.sum_congr rfl fun γ _ => ?_
  rw [MvPolynomial.aeval_monomial, polyBar_monomial_some]
  rfl

end Sep

end S45

end Circle

#print axioms Circle.S45.Sep.exists_LField_coeffs
