import P.S45.FieldGen

/-!
# S45/PCoverLD — the elements algebraic over `ℂ[z]` are linearly disjoint from `ℂ(z,x)` over `ℂ[z]`

`linearIndependent_Kzx_of_algZ`: a finite family of elements of `K̄` algebraic over `ℂ[z]` which is linearly
independent over `ℂ[z]` is linearly independent over `ℂ(z,x)`. (Clear denominators; a polynomial in `(z,x)` is a
polynomial in `x` with coefficients in `ℂ[z]`; the `x̄_a` are algebraically independent over the algebraic elements,
`indep_algZ`.) Used for: the algebraic closure of `ℂ(z)` in the field of `ℓ` is finite over `ℂ(z)`.
-/

open MvPolynomial Module

noncomputable section

namespace Circle

namespace S45

variable {m₁ m₂ m₃ : ℕ}

local notation "𝕂" => Kbar m₁ m₂ m₃

/-- `z̄` as an element of `algZ` -/
def zAlg (m₁ m₂ m₃ : ℕ) : algZ m₁ m₂ m₃ :=
  ⟨zBar m₁ m₂ m₃, Rz_le_algZ (Algebra.subset_adjoin rfl)⟩

/-- `ℂ[z,x] → (algZ)[x]`, sending `z ↦ z̄` (a constant) and `x_a ↦ x_a` -/
def PhiZ (m₁ m₂ m₃ : ℕ) : MvPolynomial (ZX m₁ m₂ m₃) ℂ →+* MvPolynomial (Idx m₁ m₂ m₃) (algZ m₁ m₂ m₃) :=
  (MvPolynomial.map
      ((Polynomial.aeval (zAlg m₁ m₂ m₃) : Polynomial ℂ →ₐ[ℂ] algZ m₁ m₂ m₃) : Polynomial ℂ →+* algZ m₁ m₂ m₃)).comp
    ((MvPolynomial.optionEquivRight ℂ (Idx m₁ m₂ m₃) : MvPolynomial (ZX m₁ m₂ m₃) ℂ ≃ₐ[ℂ] _) :
      MvPolynomial (ZX m₁ m₂ m₃) ℂ →+* MvPolynomial (Idx m₁ m₂ m₃) (Polynomial ℂ))

theorem aeval_PhiZ (p : MvPolynomial (ZX m₁ m₂ m₃) ℂ) :
    MvPolynomial.aeval (R := algZ m₁ m₂ m₃) (xBar : Idx m₁ m₂ m₃ → 𝕂) (PhiZ m₁ m₂ m₃ p) = polyZ p := by
  have h : ((MvPolynomial.aeval (R := algZ m₁ m₂ m₃) (xBar : Idx m₁ m₂ m₃ → 𝕂) :
        MvPolynomial (Idx m₁ m₂ m₃) (algZ m₁ m₂ m₃) →ₐ[algZ m₁ m₂ m₃] 𝕂) :
        MvPolynomial (Idx m₁ m₂ m₃) (algZ m₁ m₂ m₃) →+* 𝕂).comp (PhiZ m₁ m₂ m₃) =
      ((polyZ : MvPolynomial (ZX m₁ m₂ m₃) ℂ →ₐ[ℂ] 𝕂) : MvPolynomial (ZX m₁ m₂ m₃) ℂ →+* 𝕂) := by
    refine MvPolynomial.ringHom_ext (fun c => ?_) (fun o => ?_)
    · have h1 : (polyZ (MvPolynomial.C c : MvPolynomial (ZX m₁ m₂ m₃) ℂ) : 𝕂) = algebraMap ℂ 𝕂 c :=
        polyZ.commutes c
      simp only [RingHom.comp_apply, RingHom.coe_coe, PhiZ, h1]
      erw [MvPolynomial.optionEquivRight_C]
      rw [MvPolynomial.map_C, MvPolynomial.aeval_C, RingHom.coe_coe, Polynomial.aeval_C]
      rfl
    · rcases o with _ | a
      · simp only [RingHom.comp_apply, RingHom.coe_coe, PhiZ]
        erw [MvPolynomial.optionEquivRight_X_none]
        rw [MvPolynomial.map_C, MvPolynomial.aeval_C, RingHom.coe_coe, Polynomial.aeval_X]
        rfl
      · simp only [RingHom.comp_apply, RingHom.coe_coe, PhiZ]
        erw [MvPolynomial.optionEquivRight_X_some]
        rw [MvPolynomial.map_X, MvPolynomial.aeval_X]
        rfl
  exact congrArg (fun f : MvPolynomial (ZX m₁ m₂ m₃) ℂ →+* 𝕂 => f p) h

theorem linearIndependent_Kzx_of_algZ {n : ℕ} (a : Fin n → 𝕂) (ha : ∀ i, a i ∈ algZ m₁ m₂ m₃)
    (hind : ∀ r : Fin n → Polynomial ℂ,
      ∑ i, Polynomial.aeval (zBar m₁ m₂ m₃) (r i) * a i = 0 → ∀ i, r i = 0) :
    LinearIndependent (Kzx m₁ m₂ m₃) a := by
  classical
  rw [Fintype.linearIndependent_iff]
  intro c hc
  obtain ⟨b, hb⟩ := IsLocalization.exist_integer_multiples_of_finset
    (nonZeroDivisors (MvPolynomial (ZX m₁ m₂ m₃) ℂ)) (Finset.univ.image c)
  choose p hp using fun i => hb (c i) (Finset.mem_image_of_mem c (Finset.mem_univ i))
  set q : Kzx m₁ m₂ m₃ := algebraMap _ _ (b : MvPolynomial (ZX m₁ m₂ m₃) ℂ) with hqdef
  have hq : q ≠ 0 := by
    intro h0
    exact nonZeroDivisors.ne_zero b.2 (IsFractionRing.injective _ (Kzx m₁ m₂ m₃)
      (by rw [map_zero]; exact h0))
  have hp' : ∀ i, algebraMap _ (Kzx m₁ m₂ m₃) (p i) = q * c i := by
    intro i; rw [hp i, Algebra.smul_def]
  have hpoly : ∀ i, (polyZ (p i) : 𝕂) = algebraMap (Kzx m₁ m₂ m₃) 𝕂 (q * c i) := by
    intro i; rw [← hp' i]; rfl
  have hsum : ∑ i, a i * polyZ (p i) = 0 := by
    have : ∑ i, a i * polyZ (p i) = algebraMap (Kzx m₁ m₂ m₃) 𝕂 q * ∑ i, c i • a i := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [hpoly i, map_mul, Algebra.smul_def]; ring
    rw [this, hc, mul_zero]
  set Q : MvPolynomial (Idx m₁ m₂ m₃) (algZ m₁ m₂ m₃) :=
    ∑ i, MvPolynomial.C (⟨a i, ha i⟩ : algZ m₁ m₂ m₃) * PhiZ m₁ m₂ m₃ (p i) with hQ
  have hQ0 : Q = 0 := by
    apply algebraicIndependent_iff_injective_aeval.1 (indep_algZ (m₁ := m₁) (m₂ := m₂) (m₃ := m₃))
    rw [map_zero, hQ, map_sum, ← hsum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_mul, MvPolynomial.aeval_C, aeval_PhiZ]; rfl
  have hr : ∀ m i, ((MvPolynomial.optionEquivRight ℂ (Idx m₁ m₂ m₃)) (p i)).coeff m = 0 := by
    intro m
    apply hind
    have h1 : (algZ m₁ m₂ m₃).val (Q.coeff m) = 0 := by rw [hQ0]; simp
    rw [hQ, MvPolynomial.coeff_sum, map_sum] at h1
    simp only [MvPolynomial.coeff_C_mul, map_mul, Subalgebra.coe_val] at h1
    rw [← h1]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [mul_comm]
    congr 1
    show _ = (((MvPolynomial.map _ _).coeff m : algZ m₁ m₂ m₃) : 𝕂)
    rw [MvPolynomial.coeff_map]
    exact (Polynomial.aeval_subalgebra_coe _ (algZ m₁ m₂ m₃) (zAlg m₁ m₂ m₃)).symm
  intro i
  have hpi : p i = 0 := by
    apply (MvPolynomial.optionEquivRight ℂ (Idx m₁ m₂ m₃)).injective
    rw [map_zero]
    ext m
    rw [hr m i]; simp
  have h2 := hp' i
  rw [hpi, map_zero] at h2
  exact (mul_eq_zero.1 h2.symm).resolve_left hq

end S45

end Circle
