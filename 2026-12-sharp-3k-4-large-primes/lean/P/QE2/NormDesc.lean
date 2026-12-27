import P.QE2.Counts1
import P.S45.Width

/-!
# QE2/NormDesc — a phase does not divide `g(w^d, x)` when `f ∤ g`

Paper: proof of `thm:w3-roots`, w3-roots.tex l.154–156 ("the root incidence of each phase dominates `{f(z,x_i) = 0}`
under `(t,x) ↦ (t^Q,x)`"). Algebraic form: if `F(ζ_j w, x) ∣ g(w^d, x)`, then, `g(w^d, x)` being invariant under
`w ↦ ζ w`, the norm `∏_k F(ζ_k w, x) = c^{-1} w^{r₂-r₁} f(w^d, x)` divides `g(w^d, x)^d`; descending from `w^d` to
`z` (`coverSubst_dvd`), `f ∣ z^r g^d`, so `f ∣ g` (`f` prime, `z ∤ f`).
-/

open MvPolynomial Finset

noncomputable section

namespace Circle.QE2

open Circle Circle.S45 Circle.QB Circle.QE

variable {m₁ m₂ m₃ : ℕ}

theorem coverSubst_eq_sum (d : ℕ) (A : MvPolynomial (ZX m₁ m₂ m₃) ℂ) :
    coverSubst d A = ∑ s ∈ A.support, monomial (expandExp d s) ((A).coeff s) := by
  conv_lhs => rw [A.as_sum]
  rw [coverSubst, map_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  have := coverSubst_monomial d s ((A).coeff s)
  rw [one_mul] at this
  exact this

theorem coeff_coverSubst_expand {d : ℕ} (hd : 0 < d) (A : MvPolynomial (ZX m₁ m₂ m₃) ℂ)
    (s : ZX m₁ m₂ m₃ →₀ ℕ) : ((coverSubst d A)).coeff (expandExp d s) = (A).coeff s := by
  classical
  rw [coverSubst_eq_sum, coeff_sum]
  simp only [coeff_monomial, (expandExp_injective hd).eq_iff]
  rw [Finset.sum_ite_eq]
  split_ifs with h
  · rfl
  · exact (notMem_support_iff.mp h).symm

theorem coverSubst_injective {d : ℕ} (hd : 0 < d) :
    Function.Injective (coverSubst (m₁ := m₁) (m₂ := m₂) (m₃ := m₃) d) := by
  intro A B h
  ext s
  rw [← coeff_coverSubst_expand hd A s, ← coeff_coverSubst_expand hd B s, h]

theorem coverSubst_mul (d : ℕ) (A B : MvPolynomial (ZX m₁ m₂ m₃) ℂ) :
    coverSubst d (A * B) = coverSubst d A * coverSubst d B := by
  simp only [coverSubst, map_mul]

theorem coverSubst_pow (d n : ℕ) (A : MvPolynomial (ZX m₁ m₂ m₃) ℂ) :
    coverSubst d (A ^ n) = coverSubst d A ^ n := by
  simp only [coverSubst, map_pow]

theorem rot_mul' (ζ : ℂ) (A B : MvPolynomial (ZX m₁ m₂ m₃) ℂ) : rot ζ (A * B) = rot ζ A * rot ζ B := by
  simp only [rot, map_mul]

theorem rot_eq_sum (ζ : ℂ) (A : MvPolynomial (ZX m₁ m₂ m₃) ℂ) :
    rot ζ A = ∑ s ∈ A.support, monomial s (ζ ^ s none * (A).coeff s) := by
  conv_lhs => rw [A.as_sum]
  rw [rot, map_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  exact QB.rot_monomial ζ s ((A).coeff s)

theorem coeff_rot (ζ : ℂ) (A : MvPolynomial (ZX m₁ m₂ m₃) ℂ) (s : ZX m₁ m₂ m₃ →₀ ℕ) :
    ((rot ζ A)).coeff s = ζ ^ s none * (A).coeff s := by
  classical
  rw [rot_eq_sum, coeff_sum]
  simp only [coeff_monomial]
  rw [Finset.sum_ite_eq]
  split_ifs with h
  · rfl
  · rw [notMem_support_iff.mp h, mul_zero]

theorem rot_coverSubst {d : ℕ} {ω : ℂ} (hω : ω ^ d = 1) (g : MvPolynomial (ZX m₁ m₂ m₃) ℂ) :
    rot ω (coverSubst d g) = coverSubst d g := by
  ext s
  rw [QE2.coeff_rot]
  rw [coverSubst_eq_sum, coeff_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [coeff_monomial]
  split_ifs with h
  · subst h
    have : expandExp d t none = d * t none := by simp [expandExp]
    rw [this, pow_mul, hω, one_pow, one_mul]
  · rw [mul_zero]

theorem rot_rot_mul (a b : ℂ) (F : MvPolynomial (ZX m₁ m₂ m₃) ℂ) : rot a (rot b F) = rot (a * b) F := by
  ext s
  rw [QE2.coeff_rot, QE2.coeff_rot, QE2.coeff_rot, mul_pow]; ring

theorem zetaD_add (d : ℕ) (hd : 0 < d) (k j : Fin d) : zetaD d k * zetaD d j = zetaD d (k + j) := by
  have hd' : (d : ℂ) ≠ 0 := by exact_mod_cast hd.ne'
  rw [zetaD, zetaD, zetaD, ← Complex.exp_add, Complex.exp_eq_exp_iff_exists_int, Fin.val_add]
  have h1 := Nat.div_add_mod ((k : ℕ) + (j : ℕ)) d
  generalize ((k : ℕ) + (j : ℕ)) / d = q at h1 ⊢
  generalize ((k : ℕ) + (j : ℕ)) % d = r at h1 ⊢
  refine ⟨(q : ℤ), ?_⟩
  have h2 : (((k : ℕ) : ℂ) + ((j : ℕ) : ℂ)) = (d : ℂ) * (q : ℂ) + (r : ℂ) := by exact_mod_cast h1.symm
  push_cast
  field_simp
  linear_combination h2

/-- **descent from `w^d` to `z`** -/
theorem coverSubst_dvd {d : ℕ} (hd : 0 < d) {A B : MvPolynomial (ZX m₁ m₂ m₃) ℂ}
    (h : coverSubst d A ∣ coverSubst d B) : A ∣ B := by
  classical
  by_cases hA : A = 0
  · subst hA
    have h0 : coverSubst d (0 : MvPolynomial (ZX m₁ m₂ m₃) ℂ) = 0 := by simp [coverSubst]
    rw [h0, zero_dvd_iff, ← h0] at h
    rw [coverSubst_injective hd h]
  obtain ⟨C, hC⟩ := h
  have hA' : coverSubst d A ≠ 0 := fun h0 => hA (coverSubst_injective hd (by
    rw [h0]; simp [coverSubst]))
  set ω : ℂ := Complex.exp (2 * Real.pi * Complex.I / d)
  have hprim : IsPrimitiveRoot ω d := Complex.isPrimitiveRoot_exp d hd.ne'
  have hωd : ω ^ d = 1 := hprim.pow_eq_one
  have hrC : rot ω C = C := by
    have h1 := congrArg (rot ω) hC
    rw [rot_coverSubst hωd, rot_mul', rot_coverSubst hωd, hC] at h1
    exact (mul_left_cancel₀ hA' h1).symm
  have hdiv : ∀ s ∈ C.support, d ∣ s none := by
    intro s hs
    have h1 := congrArg (fun p : MvPolynomial (ZX m₁ m₂ m₃) ℂ => p.coeff s) hrC
    rw [QE2.coeff_rot] at h1
    have h2 : ω ^ s none = 1 := by
      have := mem_support_iff.mp hs
      exact mul_right_cancel₀ this (by rw [one_mul]; exact h1)
    exact (hprim.pow_eq_one_iff_dvd _).mp h2
  let contr : (ZX m₁ m₂ m₃ →₀ ℕ) → (ZX m₁ m₂ m₃ →₀ ℕ) := fun s =>
    Finsupp.equivFunOnFinite.symm fun o => Option.elim o (s none / d) fun a => s (some a)
  have hcontr : ∀ s ∈ C.support, expandExp d (contr s) = s := by
    intro s hs
    ext o
    rcases o with _ | a
    · simp [expandExp, contr, Nat.mul_div_cancel' (hdiv s hs)]
    · simp [expandExp, contr]
  let C' : MvPolynomial (ZX m₁ m₂ m₃) ℂ := ∑ s ∈ C.support, monomial (contr s) ((C).coeff s)
  have hC' : coverSubst d C' = C := by
    simp only [C', coverSubst, map_sum]
    conv_rhs => rw [C.as_sum]
    refine Finset.sum_congr rfl fun s hs => ?_
    have := coverSubst_monomial d (contr s) ((C).coeff s)
    rw [one_mul, hcontr s hs] at this
    exact this
  refine ⟨C', coverSubst_injective hd ?_⟩
  rw [coverSubst_mul, hC', hC]

/-- **a phase does not divide `g(w^d, x)`** -/
theorem phase_not_dvd {d : ℕ} (hd : 0 < d) {f F g : MvPolynomial (ZX m₁ m₂ m₃) ℂ} (h7 : CoverRel d f F)
    (hf : Irreducible f) (hz : ¬ X none ∣ f) (hfg : ¬ f ∣ g) (j : Fin d) :
    ¬ rot (zetaD d j) F ∣ coverSubst d g := by
  classical
  intro hdv
  haveI : NeZero d := ⟨hd.ne'⟩
  obtain ⟨c, r₁, r₂, hc, h⟩ := h7
  have hcov : ∀ k : Fin d, (zetaD d k) ^ d = 1 := by
    intro k
    rw [zetaD, ← Complex.exp_nat_mul, show ((d : ℕ) : ℂ) * (2 * Real.pi * Complex.I * ((k : ℕ) : ℂ) / d) =
      ((k : ℕ) : ℂ) * (2 * Real.pi * Complex.I) by field_simp]
    exact Complex.exp_nat_mul_two_pi_mul_I _
  have hk : ∀ k : Fin d, rot (zetaD d k) (rot (zetaD d j) F) ∣ coverSubst d g := by
    intro k
    have : rot (zetaD d k) (rot (zetaD d j) F) ∣ rot (zetaD d k) (coverSubst d g) := by
      obtain ⟨e, he⟩ := hdv
      exact ⟨rot (zetaD d k) e, by rw [he, rot_mul']⟩
    rwa [rot_coverSubst (hcov k)] at this
  have hprod : ∏ k : Fin d, rot (zetaD d k) (rot (zetaD d j) F) ∣ coverSubst d g ^ d := by
    have := Finset.prod_dvd_prod_of_dvd _ _ (fun k (_ : k ∈ Finset.univ) => hk k)
    rwa [Finset.prod_const, Finset.card_univ, Fintype.card_fin] at this
  have hre : ∏ k : Fin d, rot (zetaD d k) (rot (zetaD d j) F) = ∏ k : Fin d, rot (zetaD d k) F := by
    simp only [rot_rot_mul, zetaD_add d hd]
    exact Fintype.prod_equiv (Equiv.addRight j) _ _ (fun k => rfl)
  rw [hre] at hprod
  have hzeta : ∀ k : Fin d, rot (Complex.exp (2 * Real.pi * Complex.I * (k : ℕ) / d)) F = rot (zetaD d k) F :=
    fun k => rfl
  simp only [hzeta] at h
  -- `ψ f ∣ X^{d r₂} ψ(g^d) = ψ(z^{r₂} g^d)`
  have h1 : coverSubst d f ∣ X none ^ r₂ * coverSubst d g ^ d := by
    have h2 : X none ^ r₁ * coverSubst d f ∣ X none ^ r₂ * coverSubst d g ^ d := by
      rw [h]
      obtain ⟨e, he⟩ := hprod
      rw [he]
      have : (C c⁻¹ : MvPolynomial (ZX m₁ m₂ m₃) ℂ) * C c = 1 := by rw [← C_mul, inv_mul_cancel₀ hc, C_1]
      refine ⟨C c⁻¹ * e, ?_⟩
      linear_combination (-(X none ^ r₂ * (∏ k : Fin d, rot (zetaD d k) F) * e)) * this
    exact dvd_trans (dvd_mul_left _ _) h2
  have h3 : coverSubst d f ∣ coverSubst d (X none ^ r₂ * g ^ d) := by
    have hX : coverSubst d (X none ^ r₂ : MvPolynomial (ZX m₁ m₂ m₃) ℂ) = X none ^ (d * r₂) := by
      simp [coverSubst, ← pow_mul]
    rw [coverSubst_mul, hX, coverSubst_pow]
    refine dvd_trans h1 (mul_dvd_mul_right ?_ _)
    exact pow_dvd_pow _ (Nat.le_mul_of_pos_left _ hd)
  have h4 := coverSubst_dvd hd h3
  have hp := hf.prime
  rcases hp.dvd_or_dvd h4 with h5 | h5
  · exact hz (hf.dvd_symm (MvPolynomial.prime_X).irreducible (hp.dvd_of_dvd_pow h5))
  · exact hfg (hp.dvd_of_dvd_pow h5)

end Circle.QE2
