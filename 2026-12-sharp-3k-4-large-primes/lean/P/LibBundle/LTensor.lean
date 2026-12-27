import P.LibBundle.Tensor

/-!
# LibBundle/LTensor — the library fact `LTensor`, proved

`LTensor` is a copy (same body) of `Circle.S5c.LTensor` (`P/S5/TwoPrime.lean`): prime polynomials in
disjoint variables over `ℂ` generate a prime ideal. Proof: `Φ : ℂ[σ ⊕ τ] → ℂ[σ]/(p) ⊗ ℂ[τ]/(q)` has kernel
`K = (p, q)`: the map `Ψ : ℂ[σ]/(p) ⊗ ℂ[τ]/(q) → ℂ[σ ⊕ τ]/K` is a left inverse of the induced
`Θ : ℂ[σ ⊕ τ]/K → …` (checked on the variables). The target is a domain by `isDomain_tensorProduct`.
-/

open TensorProduct

noncomputable section

namespace LibBundle

/-- copy of `Circle.S5c.LTensor` -/
def LTensor : Prop :=
  ∀ {σ τ : Type} (p : MvPolynomial σ ℂ) (q : MvPolynomial τ ℂ), Prime p → Prime q →
    (Ideal.span ({MvPolynomial.rename Sum.inl p, MvPolynomial.rename Sum.inr q} :
      Set (MvPolynomial (σ ⊕ τ) ℂ))).IsPrime

set_option synthInstance.maxHeartbeats 400000 in
theorem lTensor : LTensor := by
  intro σ τ p q hp hq
  classical
  set K : Ideal (MvPolynomial (σ ⊕ τ) ℂ) :=
    Ideal.span {MvPolynomial.rename Sum.inl p, MvPolynomial.rename Sum.inr q} with hK
  set I : Ideal (MvPolynomial σ ℂ) := Ideal.span {p}
  set J : Ideal (MvPolynomial τ ℂ) := Ideal.span {q}
  have hI : I.IsPrime := (Ideal.span_singleton_prime hp.ne_zero).mpr hp
  have hJ : J.IsPrime := (Ideal.span_singleton_prime hq.ne_zero).mpr hq
  have hdom := isDomain_tensorProduct (MvPolynomial σ ℂ ⧸ I) (MvPolynomial τ ℂ ⧸ J)
  -- `Φ`
  let Φ : MvPolynomial (σ ⊕ τ) ℂ →ₐ[ℂ] (MvPolynomial σ ℂ ⧸ I) ⊗[ℂ] (MvPolynomial τ ℂ ⧸ J) :=
    MvPolynomial.aeval (Sum.elim
      (fun s => Ideal.Quotient.mk I (MvPolynomial.X s) ⊗ₜ[ℂ] (1 : MvPolynomial τ ℂ ⧸ J))
      (fun t => (1 : MvPolynomial σ ℂ ⧸ I) ⊗ₜ[ℂ] Ideal.Quotient.mk J (MvPolynomial.X t)))
  have hΦl : ∀ a : MvPolynomial σ ℂ, Φ (MvPolynomial.rename Sum.inl a) =
      Ideal.Quotient.mk I a ⊗ₜ[ℂ] (1 : MvPolynomial τ ℂ ⧸ J) := by
    intro a
    have : (Φ.comp (MvPolynomial.rename Sum.inl)) =
        (Algebra.TensorProduct.includeLeft).comp (Ideal.Quotient.mkₐ ℂ I) := by
      apply MvPolynomial.algHom_ext; intro s
      simp [Φ]
    exact congrArg (fun F => F a) this
  have hΦr : ∀ b : MvPolynomial τ ℂ, Φ (MvPolynomial.rename Sum.inr b) =
      (1 : MvPolynomial σ ℂ ⧸ I) ⊗ₜ[ℂ] Ideal.Quotient.mk J b := by
    intro b
    have : (Φ.comp (MvPolynomial.rename Sum.inr)) =
        (Algebra.TensorProduct.includeRight).comp (Ideal.Quotient.mkₐ ℂ J) := by
      apply MvPolynomial.algHom_ext; intro t
      simp [Φ]
    exact congrArg (fun F => F b) this
  have hKle : K ≤ RingHom.ker Φ.toRingHom := by
    rw [hK, Ideal.span_le]
    rintro x (rfl | hx)
    · show Φ _ = 0
      rw [hΦl, Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self p), zero_tmul]
    · rw [Set.mem_singleton_iff.mp hx]
      show Φ _ = 0
      rw [hΦr, Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self q), tmul_zero]
  have hKΦ : ∀ a ∈ K, Φ a = 0 := fun a ha => hKle ha
  let Θ := Ideal.Quotient.liftₐ K Φ hKΦ
  -- `Ψ`
  let fA : (MvPolynomial σ ℂ ⧸ I) →ₐ[ℂ] MvPolynomial (σ ⊕ τ) ℂ ⧸ K :=
    Ideal.Quotient.liftₐ I ((Ideal.Quotient.mkₐ ℂ K).comp (MvPolynomial.rename Sum.inl)) (by
      intro a ha
      obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.mp ha
      simp only [AlgHom.comp_apply, map_mul, Ideal.Quotient.mkₐ_eq_mk]
      rw [Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_insert _ _)), mul_zero])
  let fB : (MvPolynomial τ ℂ ⧸ J) →ₐ[ℂ] MvPolynomial (σ ⊕ τ) ℂ ⧸ K :=
    Ideal.Quotient.liftₐ J ((Ideal.Quotient.mkₐ ℂ K).comp (MvPolynomial.rename Sum.inr)) (by
      intro b hb
      obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.mp hb
      simp only [AlgHom.comp_apply, map_mul, Ideal.Quotient.mkₐ_eq_mk]
      rw [Ideal.Quotient.eq_zero_iff_mem.mpr
        (Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _))), mul_zero])
  let Ψ := Algebra.TensorProduct.lift fA fB (fun _ _ => Commute.all _ _)
  have hΨΘ : (Ψ.comp Θ).comp (Ideal.Quotient.mkₐ ℂ K) = Ideal.Quotient.mkₐ ℂ K := by
    apply MvPolynomial.algHom_ext
    rintro (s | t)
    · show Ψ (Θ (Ideal.Quotient.mk K (MvPolynomial.X (Sum.inl s)))) =
        Ideal.Quotient.mk K (MvPolynomial.X (Sum.inl s))
      have h1 : Θ (Ideal.Quotient.mk K (MvPolynomial.X (Sum.inl s))) =
          Φ (MvPolynomial.X (Sum.inl s)) := rfl
      rw [h1]
      simp only [Φ, MvPolynomial.aeval_X, Sum.elim_inl]
      rw [Algebra.TensorProduct.lift_tmul, map_one, mul_one]
      show Ideal.Quotient.mk K (MvPolynomial.rename Sum.inl (MvPolynomial.X s)) = _
      rw [MvPolynomial.rename_X]
    · show Ψ (Θ (Ideal.Quotient.mk K (MvPolynomial.X (Sum.inr t)))) =
        Ideal.Quotient.mk K (MvPolynomial.X (Sum.inr t))
      have h1 : Θ (Ideal.Quotient.mk K (MvPolynomial.X (Sum.inr t))) =
          Φ (MvPolynomial.X (Sum.inr t)) := rfl
      rw [h1]
      simp only [Φ, MvPolynomial.aeval_X, Sum.elim_inr]
      rw [Algebra.TensorProduct.lift_tmul, map_one, one_mul]
      show Ideal.Quotient.mk K (MvPolynomial.rename Sum.inr (MvPolynomial.X t)) = _
      rw [MvPolynomial.rename_X]
  have hker : RingHom.ker Φ.toRingHom = K := by
    ext r
    rw [RingHom.mem_ker]
    constructor
    · intro hr
      have h1 := congrArg (fun F => F r) hΨΘ
      simp only [AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk] at h1
      have h2 : Θ (Ideal.Quotient.mk K r) = Φ r := rfl
      rw [h2] at h1
      rw [show Φ r = Φ.toRingHom r from rfl, hr, map_zero] at h1
      exact Ideal.Quotient.eq_zero_iff_mem.mp h1.symm
    · exact hKΦ r
  rw [← hker]
  haveI := hdom
  exact RingHom.ker_isPrime _

end LibBundle
