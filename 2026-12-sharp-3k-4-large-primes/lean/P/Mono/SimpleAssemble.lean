import P.Mono.SimpleShape
import P.Mono.SwapPoint

/-!
# Mono/SimpleAssemble — `SimplePoint P` from the separability of `R` over `ℂ(ξ)`

`ψ(P) = (T − t₀)^2 R` (Mono/SimpleShape). If `R` is separable over `ℂ(ξ)`, then off the zero set of
`Res(R, R') · lc(R) · R(t₀)` the specialization `P_{ξ₀} = (T − t₀)^2 R_{η}` (`ξ₀ = η ∘ ψ`) has the double
root `t₀`, all other roots simple, the degree of `P`, and `∂P(t₀)/∂ξ_{a, lo a} = t₀^{lo a − L} ∂_a f(t₀^Q, v) ≠ 0`:
the source's simple tangency (w2-a89.tex, "Monodromy").
-/

open Polynomial Finset

noncomputable section

namespace Circle.Mono

open Circle Circle.S5

variable {m₁ m₂ m₃ : ℕ}

/-- a nonzero polynomial over `ℂ` has a non-zero value -/
theorem exists_eval_ne_zero_mv {σ : Type*} (g : MvPolynomial σ ℂ) (hg : g ≠ 0) :
    ∃ x, MvPolynomial.eval x g ≠ 0 := by
  by_contra h
  push_neg at h
  exact hg (MvPolynomial.funext fun x => by rw [h x, map_zero])

/-- separable over the fraction field ⇒ nonzero resultant with the derivative -/
theorem resultant_ne_zero_of_sep {R : (Rξ m₁ m₂ m₃)[X]}
    (hsep : (R.map (algebraMap (Rξ m₁ m₂ m₃) (FractionRing (Rξ m₁ m₂ m₃)))).Separable) :
    resultant R (derivative R) ≠ 0 := by
  set φ := algebraMap (Rξ m₁ m₂ m₃) (FractionRing (Rξ m₁ m₂ m₃))
  have hinj : Function.Injective φ := IsFractionRing.injective _ _
  intro h0
  have h1 := resultant_map_map R (derivative R) R.natDegree (derivative R).natDegree φ
  rw [h0, map_zero, ← derivative_map] at h1
  rw [← natDegree_map_eq_of_injective hinj R,
    ← natDegree_map_eq_of_injective hinj (derivative R), ← derivative_map] at h1
  exact (resultant_eq_zero_iff.mp h1).2 hsep

/-- specialization keeps separability where the resultant and the leading coefficient survive -/
theorem separable_spec {R : (Rξ m₁ m₂ m₃)[X]} (e : Rξ m₁ m₂ m₃ →+* ℂ)
    (hres : e (resultant R (derivative R)) ≠ 0) (hlc : e R.leadingCoeff ≠ 0) : (R.map e).Separable := by
  have hdeg : (R.map e).natDegree = R.natDegree := natDegree_map_of_leadingCoeff_ne_zero e hlc
  have hne : R.map e ≠ 0 := by
    intro h
    apply hlc
    rw [← coeff_natDegree, ← coeff_map, ← hdeg, h, coeff_zero]
  have hd1 : (derivative R).natDegree = (derivative (R.map e)).natDegree := by
    rw [natDegree_derivative, natDegree_derivative, hdeg]
  have hres' : resultant (R.map e) (derivative (R.map e)) = e (resultant R (derivative R)) := by
    have h1 := resultant_map_map R (derivative R) R.natDegree (derivative R).natDegree e
    rw [← derivative_map] at h1
    calc resultant (R.map e) (derivative (R.map e))
        = resultant (R.map e) (derivative (R.map e)) R.natDegree (derivative R).natDegree := by
          rw [hdeg, ← hd1]
      _ = _ := h1
  rw [separable_def]
  by_contra hc
  have : resultant (R.map e) (derivative (R.map e)) = 0 := resultant_eq_zero_iff.mpr ⟨Or.inl hne, hc⟩
  rw [hres'] at this
  exact hres this

namespace SD

variable {D : SD m₁ m₂ m₃} (hD : D.Good)
include hD

/-- `∂/∂ξ_{a, lo a}` of the generic digit family at `t₀` (any window containing `lo a`) -/
theorem pderiv_eval_genX_gen (lo₁ hi₁ : Idx m₁ m₂ m₃ → ℤ) (hm : D.lo D.a ∈ Icc (lo₁ D.a) (hi₁ D.a))
    (b : Idx m₁ m₂ m₃) :
    MvPolynomial.pderiv D.ia ((S5.genX lo₁ hi₁ b).eval D.tc) =
      if b = D.a then D.tc ^ (D.lo D.a).toNat else 0 := by
  rw [S5.genX, eval_finsetSum, map_sum]
  simp only [eval_mul, eval_C, eval_pow, eval_X, Derivation.leibniz, MvPolynomial.pderiv_X,
    smul_eq_mul]
  have hpow : ∀ k : ℕ, MvPolynomial.pderiv D.ia (D.tc ^ k) = 0 := fun k => by
    rw [← map_pow, MvPolynomial.pderiv_C]
  simp only [hpow, mul_zero, zero_add]
  split_ifs with hb
  · subst hb
    rw [Finset.sum_eq_single (D.lo D.a)]
    · simp
    · intro u _ hu
      rw [Pi.single_apply, if_neg]
      · simp
      · intro h; exact hu (Prod.mk.inj h).2
    · intro h; exact absurd hm h
  · refine Finset.sum_eq_zero fun u _ => ?_
    rw [Pi.single_apply, if_neg]
    · simp
    · intro h; exact hb (Prod.mk.inj h).1

/-- the coefficient point `ξ₀ = η ∘ ψ` -/
def xi0 (D : SD m₁ m₂ m₃) (η : Idx m₁ m₂ m₃ × ℤ → ℂ) : Idx m₁ m₂ m₃ × ℤ → ℂ :=
  fun p => MvPolynomial.eval η (D.ψ (MvPolynomial.X p))

omit hD in
theorem eval_xi0 (η : Idx m₁ m₂ m₃ × ℤ → ℂ) (x : Rξ m₁ m₂ m₃) :
    MvPolynomial.eval (xi0 D η) x = MvPolynomial.eval η (D.ψ x) := by
  have h : (MvPolynomial.aeval (xi0 D η) : Rξ m₁ m₂ m₃ →ₐ[ℂ] ℂ) =
      (MvPolynomial.aeval η).comp D.ψ :=
    MvPolynomial.algHom_ext fun p => by simp [xi0]
  have := congrArg (fun F : Rξ m₁ m₂ m₃ →ₐ[ℂ] ℂ => F x) h
  simpa [MvPolynomial.coe_aeval_eq_eval] using this

omit hD in
theorem map_xi0 (η : Idx m₁ m₂ m₃ × ℤ → ℂ) (P : (Rξ m₁ m₂ m₃)[X]) :
    P.map (MvPolynomial.eval (xi0 D η)) =
      (P.map (D.ψ : Rξ m₁ m₂ m₃ →+* Rξ m₁ m₂ m₃)).map (MvPolynomial.eval η) := by
  rw [Polynomial.map_map]
  congr 1
  ext x
  · simp
  · simp [xi0]

/-- `ψ` evaluates the generic substitution at `t₀` to the point -/
theorem eval_xi0_H0 (η : Idx m₁ m₂ m₃ × ℤ → ℂ) (o : ZX m₁ m₂ m₃) :
    MvPolynomial.eval (xi0 D η) ((Option.elim o (X ^ D.Q) (S5.genX D.lo D.hi)).eval D.tc) = D.pt o := by
  rw [eval_xi0]
  have hψ : D.ψ ((Option.elim o (X ^ D.Q) (S5.genX D.lo D.hi)).eval D.tc) =
      ((Option.elim o (X ^ D.Q) (S5.genX D.lo D.hi)).map
        (D.ψ : Rξ m₁ m₂ m₃ →+* Rξ m₁ m₂ m₃)).eval D.tc := by
    show (D.ψ : Rξ m₁ m₂ m₃ →+* Rξ m₁ m₂ m₃) (eval D.tc _) = _
    rw [eval_map, Polynomial.eval, Polynomial.hom_eval₂, RingHom.comp_id]
    congr 1
    exact MvPolynomial.algHom_C D.ψ D.t₀
  rw [hψ]
  have : (Option.elim o (X ^ D.Q) (S5.genX D.lo D.hi)).map (D.ψ : Rξ m₁ m₂ m₃ →+* Rξ m₁ m₂ m₃) =
      D.H o := by
    cases o with
    | none => simp [H]
    | some b => exact map_ψ_genX hD b
  rw [this, eval_H hD, MvPolynomial.eval_C]

omit hD in
theorem eval_aeval_mv' {σ : Type*} (x : Idx m₁ m₂ m₃ × ℤ → ℂ) (h : σ → Rξ m₁ m₂ m₃)
    (g : MvPolynomial σ ℂ) :
    MvPolynomial.eval x (MvPolynomial.aeval h g) = MvPolynomial.eval (fun i => MvPolynomial.eval x (h i)) g := by
  have := congrArg (fun F : MvPolynomial σ ℂ →ₐ[ℂ] ℂ => F g)
    (MvPolynomial.comp_aeval (R := ℂ) h (MvPolynomial.aeval x))
  simpa [MvPolynomial.coe_aeval_eq_eval] using this

variable (hon : OnlyList D.l D.f) (hQ : 0 < D.Q) (hhom : HomogX D.f) (L : ℕ) (P : (Rξ m₁ m₂ m₃)[X])
  (hP : genRoot D.Q D.lo D.hi D.f = X ^ L * P) (hP0 : P.coeff 0 ≠ 0)

include hP in
/-- `∂P(t₀)/∂ξ_{a, lo a} ≠ 0` at `ξ₀` -/
theorem pderiv_P_eval (η : Idx m₁ m₂ m₃ × ℤ → ℂ) :
    MvPolynomial.eval (xi0 D η) (MvPolynomial.pderiv D.ia (P.eval D.tc)) ≠ 0 := by
  have hpd : MvPolynomial.pderiv D.ia ((genRoot D.Q D.lo D.hi D.f).eval D.tc) =
      D.tc ^ L * MvPolynomial.pderiv D.ia (P.eval D.tc) := by
    rw [hP, eval_mul, eval_pow, eval_X, Derivation.leibniz, ← map_pow, MvPolynomial.pderiv_C,
      smul_zero, add_zero, smul_eq_mul]
  have hm : D.lo D.a ∈ Icc (D.lo D.a) (D.hi D.a) := by
    have := hD.hwin D.a hD.hla; rw [mem_Icc]; omega
  have hchain : MvPolynomial.pderiv D.ia ((genRoot D.Q D.lo D.hi D.f).eval D.tc) =
      MvPolynomial.aeval (fun o => (Option.elim o (X ^ D.Q) (S5.genX D.lo D.hi)).eval D.tc)
        (MvPolynomial.pderiv (some D.a) D.f) * D.tc ^ (D.lo D.a).toNat := by
    rw [genRoot, eval_aeval_mv, derivation_aeval, Fintype.sum_option]
    simp only [Option.elim, pderiv_eval_genX_gen hD D.lo D.hi hm]
    have h0 : MvPolynomial.pderiv D.ia ((X ^ D.Q : (Rξ m₁ m₂ m₃)[X]).eval D.tc) = 0 := by
      rw [eval_pow, eval_X, ← map_pow, MvPolynomial.pderiv_C]
    rw [h0, mul_zero, zero_add]
    simp only [mul_ite, mul_zero]
    rw [Finset.sum_ite_eq']
    simp
  have hv := congrArg (MvPolynomial.eval (xi0 D η)) (hpd.symm.trans hchain)
  rw [map_mul, map_mul, eval_aeval_mv'] at hv
  simp only [eval_xi0_H0 hD η] at hv
  intro h0
  rw [h0, mul_zero, eq_comm, mul_eq_zero] at hv
  rcases hv with h1 | h1
  · exact hD.hca h1
  · rw [map_pow, MvPolynomial.eval_C] at h1
    exact pow_ne_zero _ hD.ht h1

include hon hQ hhom hP hP0 in
/-- **the simple tangency** `SimplePoint P` from the separability of `R` over `ℂ(ξ)` -/
theorem simplePoint_of_sep (R : (Rξ m₁ m₂ m₃)[X])
    (hPR : P.map (D.ψ : Rξ m₁ m₂ m₃ →+* Rξ m₁ m₂ m₃) = D.Tt ^ 2 * R) (hRt : R.eval D.tc ≠ 0)
    (hsep : (R.map (algebraMap (Rξ m₁ m₂ m₃) (FractionRing (Rξ m₁ m₂ m₃)))).Separable) :
    SimplePoint P := by
  classical
  obtain ⟨hdegW, hlcW, hlc0⟩ := PW_top hD hon hQ hhom L P hP hP0
  have hTm : (D.Tt ^ 2).Monic := (monic_X_sub_C _).pow 2
  have hRne : R ≠ 0 := by
    intro h; apply hlc0; rw [← hlcW, hPR, h, mul_zero, leadingCoeff_zero]
  have hlcR : (P.map (D.ψ : Rξ m₁ m₂ m₃ →+* Rξ m₁ m₂ m₃)).leadingCoeff = R.leadingCoeff := by
    rw [hPR, leadingCoeff_mul, hTm.leadingCoeff, one_mul]
  have hdegR : P.natDegree = 2 + R.natDegree := by
    rw [← hdegW, hPR, natDegree_mul (pow_ne_zero _ (X_sub_C_ne_zero _)) hRne, D.natDegree_Tt_sq]
  have hres := resultant_ne_zero_of_sep hsep
  have hlcR0 : R.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hRne
  obtain ⟨η, hη⟩ := exists_eval_ne_zero_mv (resultant R (derivative R) * R.leadingCoeff * R.eval D.tc)
    (mul_ne_zero (mul_ne_zero hres hlcR0) hRt)
  simp only [map_mul, ne_eq, mul_eq_zero, not_or] at hη
  obtain ⟨⟨hηres, hηlc⟩, hηt⟩ := hη
  set e : Rξ m₁ m₂ m₃ →+* ℂ := MvPolynomial.eval η
  set Rη := R.map e
  have hsepη : Rη.Separable := separable_spec e hηres hηlc
  have hdegη : Rη.natDegree = R.natDegree := natDegree_map_of_leadingCoeff_ne_zero e hηlc
  have hRη0 : Rη ≠ 0 := fun h => by
    apply hηlc; rw [← coeff_natDegree, ← coeff_map, ← hdegη]; simp [Rη, h]
  have hRηt : Rη.eval D.t₀ ≠ 0 := by
    have : Rη.eval (e D.tc) = e (R.eval D.tc) := by rw [eval_map, eval₂_at_apply]
    rw [show e D.tc = D.t₀ from MvPolynomial.eval_C _] at this
    rw [this]; exact hηt
  have hspec : P.map (MvPolynomial.eval (xi0 D η)) = (X - C D.t₀) ^ 2 * Rη := by
    rw [map_xi0, hPR, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_sub, Polynomial.map_X,
      Polynomial.map_C]
    simp only [MvPolynomial.eval_C]
    rfl
  refine ⟨xi0 D η, D.t₀, D.ia, ?_, ?_, ?_, pderiv_P_eval hD L P hP η, ?_⟩
  · rw [eval_xi0, ← hlcW, hlcR]; exact hηlc
  · rw [hspec]; simp
  · rw [hspec]; simp [derivative_mul, sq]
  · rw [hspec]
    have hne : (X - C D.t₀) ^ 2 * Rη ≠ 0 := mul_ne_zero (pow_ne_zero _ (X_sub_C_ne_zero _)) hRη0
    have hsub : insert D.t₀ Rη.roots.toFinset ⊆ ((X - C D.t₀) ^ 2 * Rη).roots.toFinset := by
      intro x hx
      rw [Multiset.mem_toFinset, mem_roots hne, IsRoot, eval_mul]
      rcases Finset.mem_insert.mp hx with rfl | hx
      · simp
      · rw [Multiset.mem_toFinset, mem_roots hRη0] at hx
        rw [hx, mul_zero]
    have hnot : D.t₀ ∉ Rη.roots.toFinset := by
      rw [Multiset.mem_toFinset, mem_roots hRη0]; exact hRηt
    have hcard := Finset.card_le_card hsub
    rw [Finset.card_insert_of_notMem hnot, Multiset.toFinset_card_of_nodup (nodup_roots hsepη),
      IsAlgClosed.card_roots_eq_natDegree, hdegη] at hcard
    omega

end SD

end Circle.Mono
