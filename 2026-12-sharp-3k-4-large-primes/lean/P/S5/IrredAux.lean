import P.S5.IrredSubst

/-!
# S5/IrredAux — auxiliary facts for B5.4(a)

Supports and `x`-degrees under `rot`, `substTQ`; polynomials in `z` alone have a linear factor
`z − c`; `F = f(z^Q, x)` has no factor `z − c` when `f` is Laurent-primitive; `z ∣ g` when every
`z`-exponent of `g` is positive.
-/

open MvPolynomial

noncomputable section

namespace Circle.S5

open Circle

variable {m₁ m₂ m₃ : ℕ}

local notation "R" => MvPolynomial (ZX m₁ m₂ m₃) ℂ

theorem support_rot {c : ℂ} (hc : c ≠ 0) (g : R) : (rot c g).support = g.support := by
  ext m
  simp only [mem_support_iff, coeff_rot]
  exact ⟨fun h h' => h (by rw [h', mul_zero]), fun h h' =>
    h ((mul_eq_zero.mp h').resolve_left (pow_ne_zero _ hc))⟩

theorem degreeOf_rot {c : ℂ} (hc : c ≠ 0) (i : ZX m₁ m₂ m₃) (g : R) :
    degreeOf i (rot c g) = degreeOf i g := by
  rw [degreeOf_eq_sup, degreeOf_eq_sup, support_rot hc]

/-- a polynomial in `z` alone that is neither zero nor a unit has a factor `z − c` -/
theorem exists_linear_factor (g : R) (hg : ∀ a, degreeOf (some a) g = 0) (hg0 : g ≠ 0)
    (hgu : ¬ IsUnit g) : ∃ c : ℂ, (X none - C c : R) ∣ g := by
  classical
  let φ : Polynomial ℂ →ₐ[ℂ] R := Polynomial.aeval (X none)
  let p : Polynomial ℂ := ∑ m ∈ g.support, Polynomial.monomial (m none) (g.coeff m)
  have hm : ∀ m ∈ g.support, m = Finsupp.single none (m none) := by
    intro m hm
    ext i
    cases i with
    | none => simp
    | some a =>
      have := monomial_le_degreeOf (some a) hm
      rw [hg a] at this
      simp only [Finsupp.single_apply, reduceCtorEq, if_false]
      omega
  have hgp : φ p = g := by
    simp only [p, map_sum, φ, Polynomial.aeval_monomial, algebraMap_eq]
    conv_rhs => rw [g.as_sum]
    refine Finset.sum_congr rfl (fun m hm' => ?_)
    rw [hm m hm', X_pow_eq_monomial, C_mul_monomial]
    simp
  have hdeg : p.degree ≠ 0 := by
    intro h0
    have hpC := Polynomial.eq_C_of_degree_eq_zero h0
    apply hgu
    rw [← hgp, hpC]
    have hne : p.coeff 0 ≠ 0 := by
      intro h; apply hg0; rw [← hgp, hpC, h]; simp
    simpa [φ] using (isUnit_iff_ne_zero.mpr hne).map (C : ℂ →+* R)
  obtain ⟨c, hc⟩ := IsAlgClosed.exists_root p hdeg
  refine ⟨c, ?_⟩
  rw [← hgp]
  have := map_dvd φ (Polynomial.dvd_iff_isRoot.mpr hc)
  simpa [φ] using this


theorem degreeOf_substTQ_lt {Q : ℕ} (hQ : 0 < Q) (f : R) (a : Idx m₁ m₂ m₃)
    (h : degreeOf (some a) f < Q) : degreeOf (some a) (substTQ Q f) < Q := by
  rw [degreeOf_lt_iff hQ] at h ⊢
  intro m hm
  have hdvd : Q ∣ m none := by
    by_contra hd; exact (mem_support_iff.mp hm) (coeff_substTQ_of_not_dvd Q f m hd)
  set m' := Finsupp.update m none (m none / Q)
  have hst : stretch Q m' = m := by
    refine Finsupp.ext fun i => ?_
    cases i with
    | none => simp [m', stretch, Nat.mul_div_cancel' hdvd]
    | some b => simp [m', stretch, Finsupp.update_apply]
  have hm' : m' ∈ f.support := by
    rw [mem_support_iff, ← coeff_substTQ_stretch hQ f m', hst]; exact mem_support_iff.mp hm
  have := h m' hm'
  rw [← hst, stretch_apply_some]; exact this

/-- `F = f(z^Q, x)` has no factor `z − c` when `f` is Laurent-primitive -/
theorem not_linear_dvd_substTQ (Q : ℕ) (f : R) (hLP : LaurentPrimitive f) (c : ℂ) :
    ¬ (X none - C c : R) ∣ substTQ Q f := by
  intro h
  have h1 := evZ_eq_zero_of_dvd c _ h
  rw [evZ_substTQ] at h1
  have h2 := dvd_of_evZ_eq_zero _ f h1
  by_cases hc : c = 0
  · subst hc
    rcases Nat.eq_zero_or_pos Q with hQ | hQ
    · subst hQ
      apply hLP.2 1 one_ne_zero
      simpa using h2
    · apply hLP.1
      simpa [zero_pow hQ.ne'] using h2
  · exact hLP.2 (c ^ Q) (pow_ne_zero _ hc) h2

/-- `z ∣ g` when every `z`-exponent in `g` is positive -/
theorem X_dvd_of_exponents (g : R) (h : ∀ m ∈ g.support, m none ≠ 0) : (X none : R) ∣ g := by
  rw [g.as_sum]
  exact Finset.dvd_sum fun m hm => X_dvd_monomial.mpr (Or.inr (h m hm))

end Circle.S5
