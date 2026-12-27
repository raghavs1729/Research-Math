import P.S45.Iso3Stmt

/-!
# S45/Iso3PtDistinct — `Iso3.PtDistinctInput`: the eigenforms stay pairwise distinct at points

* `branchVal_ne_zero`: a polynomial expression `U` in `(z, x)` and the coefficients `λ_s(e_a)` whose value in `K̄`
  is nonzero has nonzero value at every system of values at every point off a hypersurface. (The value `u ∈ K̄` is
  algebraic over `R = ℂ[z, x]`, so `Σ_k c_k u^k = 0` with `c_k ∈ R`, `c_0 ≠ 0`; this relation passes to the values,
  so the value of `U` is nonzero where `c_0 ≠ 0`.)
* `ptDistinct`: for `s ≠ s'`, `EigenData.distinct` gives `h ∈ H` with `λ_s(h) ≠ λ_{s'}(h)`; clearing the
  denominator gives a polynomial kernel field `W`, and `branchVal_ne_zero` applies to
  `U = Σ_i (λ_s(e_i) − λ_{s'}(e_i)) W_i`.
-/

open MvPolynomial

noncomputable section

namespace Circle

namespace S45

namespace Iso3

open S3.G16

variable {m₁ m₂ m₃ : ℕ}

local notation "K" => Kzx m₁ m₂ m₃
local notation "Kb" => Kbar m₁ m₂ m₃
local notation "R" => MvPolynomial (ZX m₁ m₂ m₃) ℂ

/-- a nonzero algebraic element satisfies a polynomial relation with nonzero constant term -/
theorem exists_rel_coeff_zero_ne {A B : Type*} [CommRing A] [CommRing B] [IsDomain B] [Algebra A B] {u : B}
    (hu : u ≠ 0) (halg : IsAlgebraic A u) :
    ∃ f : Polynomial A, f.coeff 0 ≠ 0 ∧ Polynomial.aeval u f = 0 := by
  obtain ⟨f, hf0, hf⟩ := halg
  suffices H : ∀ n : ℕ, ∀ f : Polynomial A, f.natDegree ≤ n → f ≠ 0 → Polynomial.aeval u f = 0 →
      ∃ g : Polynomial A, g.coeff 0 ≠ 0 ∧ Polynomial.aeval u g = 0 from H _ f le_rfl hf0 hf
  intro n
  induction n with
  | zero =>
    intro f hn hf0 hf
    refine ⟨f, fun h0 => hf0 ?_, hf⟩
    rw [Polynomial.eq_C_of_natDegree_le_zero hn, h0, map_zero]
  | succ n ih =>
    intro f hn hf0 hf
    by_cases h0 : f.coeff 0 = 0
    · have e : f = f.divX * Polynomial.X := by
        conv_lhs => rw [← Polynomial.divX_mul_X_add f, h0, map_zero, add_zero]
      have hd0 : f.divX ≠ 0 := fun h => hf0 (by rw [e, h, zero_mul])
      have hd : Polynomial.aeval u f.divX = 0 := by
        rw [e, map_mul, Polynomial.aeval_X] at hf
        exact (mul_eq_zero.1 hf).resolve_right hu
      refine ih f.divX ?_ hd0 hd
      rw [Polynomial.natDegree_divX_eq_natDegree_tsub_one]; omega
    · exact ⟨f, h0, hf⟩

/-- the values of `(z, x)` in `K̄` are the images of the variables -/
theorem aeval_eigVals_rename {T : Trio m₁ m₂ m₃} (ED : EigenData T) (c : R) :
    MvPolynomial.aeval (eigVals ED) (MvPolynomial.rename Sum.inl c) = algebraMap R Kb c := by
  rw [MvPolynomial.aeval_rename]
  induction c using MvPolynomial.induction_on with
  | C x =>
    rw [MvPolynomial.aeval_C, IsScalarTower.algebraMap_apply ℂ R Kb, MvPolynomial.algebraMap_eq]
  | add f g hf hg => rw [map_add, map_add, hf, hg]
  | mul_X f o hf =>
    rw [map_mul, map_mul, hf, MvPolynomial.aeval_X]
    congr 1

/-- **nonzero in `K̄` implies nonzero at the values, off a hypersurface** -/
theorem branchVal_ne_zero {T : Trio m₁ m₂ m₃} (ED : EigenData T)
    (U : MvPolynomial (ZX m₁ m₂ m₃ ⊕ (Fin ED.n × Idx m₁ m₂ m₃)) ℂ)
    (hU : MvPolynomial.aeval (eigVals ED) U ≠ 0) :
    ∃ c : R, c ≠ 0 ∧ ∀ p : ZX m₁ m₂ m₃ → ℂ, MvPolynomial.eval p c ≠ 0 → ∀ Lam, BranchVal ED p Lam →
      MvPolynomial.eval (Sum.elim p (fun sa => Lam sa.1 sa.2)) U ≠ 0 := by
  have h1 : Algebra.IsAlgebraic R K := IsLocalization.isAlgebraic K (nonZeroDivisors R)
  have h2 : Algebra.IsAlgebraic R Kb := Algebra.IsAlgebraic.trans R K Kb
  obtain ⟨f, hf0, hf⟩ := exists_rel_coeff_zero_ne hU (h2.isAlgebraic _)
  refine ⟨f.coeff 0, hf0, fun p hp Lam hLam hzero => hp ?_⟩
  set ren : R →+* MvPolynomial (ZX m₁ m₂ m₃ ⊕ (Fin ED.n × Idx m₁ m₂ m₃)) ℂ :=
    (MvPolynomial.rename Sum.inl : R →ₐ[ℂ] _).toRingHom
  set P := Polynomial.eval₂ ren U f
  have hP : MvPolynomial.aeval (eigVals ED) P = 0 := by
    have e : ((MvPolynomial.aeval (eigVals ED) :
        MvPolynomial (ZX m₁ m₂ m₃ ⊕ (Fin ED.n × Idx m₁ m₂ m₃)) ℂ →ₐ[ℂ] Kb) : _ →+* Kb).comp ren =
        algebraMap R Kb := RingHom.ext fun c => aeval_eigVals_rename ED c
    have := Polynomial.hom_eval₂ f ren ((MvPolynomial.aeval (eigVals ED) :
        MvPolynomial (ZX m₁ m₂ m₃ ⊕ (Fin ED.n × Idx m₁ m₂ m₃)) ℂ →ₐ[ℂ] Kb) : _ →+* Kb) U
    rw [e] at this
    exact this.trans hf
  have hpt := hLam P hP
  have e' : (MvPolynomial.eval (Sum.elim p (fun sa : Fin ED.n × Idx m₁ m₂ m₃ => Lam sa.1 sa.2))).comp ren =
      MvPolynomial.eval p := RingHom.ext fun c => by
    show MvPolynomial.eval _ (MvPolynomial.rename Sum.inl c) = _
    rw [MvPolynomial.eval_rename]; rfl
  have h3 := Polynomial.hom_eval₂ f ren
    (MvPolynomial.eval (Sum.elim p (fun sa : Fin ED.n × Idx m₁ m₂ m₃ => Lam sa.1 sa.2))) U
  rw [e', hzero, Polynomial.eval₂_at_zero] at h3
  rw [← h3]; exact hpt

/-- the expression `Σ_i λ_s(e_i) W_i` of the value of the form `s` on the polynomial field `W` -/
def formPoly {T : Trio m₁ m₂ m₃} (ED : EigenData T) (s : Fin ED.n) (W : Idx m₁ m₂ m₃ → R) :
    MvPolynomial (ZX m₁ m₂ m₃ ⊕ (Fin ED.n × Idx m₁ m₂ m₃)) ℂ :=
  ∑ i, MvPolynomial.X (Sum.inr (s, i)) * MvPolynomial.rename Sum.inl (W i)

theorem aeval_formPoly {T : Trio m₁ m₂ m₃} (ED : EigenData T) (s : Fin ED.n) (W : Idx m₁ m₂ m₃ → R) :
    MvPolynomial.aeval (eigVals ED) (formPoly ED s W) =
      ED.lam s (toBar fun a => algebraMap R K (W a)) := by
  classical
  rw [formPoly, map_sum, LinearMap.pi_apply_eq_sum_univ (ED.lam s)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_mul, aeval_eigVals_rename, MvPolynomial.aeval_X, smul_eq_mul, mul_comm]
  congr 1

theorem eval_formPoly {T : Trio m₁ m₂ m₃} (ED : EigenData T) (s : Fin ED.n) (W : Idx m₁ m₂ m₃ → R)
    (p : ZX m₁ m₂ m₃ → ℂ) (Lam : Fin ED.n → Idx m₁ m₂ m₃ → ℂ) :
    MvPolynomial.eval (Sum.elim p (fun sa => Lam sa.1 sa.2)) (formPoly ED s W) = fieldAt (Lam s) p W := by
  rw [formPoly, map_sum, fieldAt]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_mul, MvPolynomial.eval_X, MvPolynomial.eval_rename]; rfl

/-- clearing the denominator of a vector of `H`: a polynomial kernel field `W = q h`, `q ≠ 0` -/
theorem exists_polyField (T : Trio m₁ m₂ m₃) {h : Idx m₁ m₂ m₃ → K} (hh : h ∈ Hgen T) :
    ∃ (q : R) (W : Idx m₁ m₂ m₃ → R), q ≠ 0 ∧ PolyKernelField T W ∧
      (fun a => algebraMap R K (W a)) = algebraMap R K q • h := by
  obtain ⟨d, hd⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors R) h
  choose W hW using hd
  have e : (fun a => algebraMap R K (W a)) = algebraMap R K d.1 • h := by
    funext a
    rw [hW a, Pi.smul_apply, Algebra.smul_def, smul_eq_mul]
  refine ⟨d.1, W, nonZeroDivisors.ne_zero d.2, ?_, e⟩
  show (fun a => algebraMap R K (W a)) ∈ Hgen T
  rw [e]
  exact (Hgen T).smul_mem _ hh

/-- **`PtDistinct`** -/
theorem ptDistinct {T : Trio m₁ m₂ m₃} (ED : EigenData T) : PtDistinct ED := by
  classical
  have key : ∀ ss : Fin ED.n × Fin ED.n, ∃ (c : R) (W : Idx m₁ m₂ m₃ → R), c ≠ 0 ∧ PolyKernelField T W ∧
      (ss.1 ≠ ss.2 → ∀ p : ZX m₁ m₂ m₃ → ℂ, MvPolynomial.eval p c ≠ 0 → ∀ Lam, BranchVal ED p Lam →
        fieldAt (Lam ss.1) p W ≠ fieldAt (Lam ss.2) p W) := by
    rintro ⟨s, s'⟩
    by_cases hss : s = s'
    · exact ⟨1, 0, one_ne_zero, by
        show (fun a => algebraMap R K ((0 : Idx m₁ m₂ m₃ → R) a)) ∈ Hgen T
        simp only [Pi.zero_apply, map_zero]; exact (Hgen T).zero_mem,
        fun h => absurd hss h⟩
    obtain ⟨h, hh, hne⟩ := ED.distinct s s' hss
    obtain ⟨q, W, hq, hW, hWq⟩ := exists_polyField T hh
    have hq' : algebraMap K Kb (algebraMap R K q) ≠ 0 := by
      rw [map_ne_zero_iff _ (algebraMap K Kb).injective, map_ne_zero_iff _ (IsFractionRing.injective R K)]
      exact hq
    have hbar : toBar (fun a => algebraMap R K (W a)) = algebraMap K Kb (algebraMap R K q) • toBar h := by
      rw [hWq]; funext a
      show algebraMap K Kb (algebraMap R K q * h a) = _
      rw [map_mul]; rfl
    have hU : MvPolynomial.aeval (eigVals ED) (formPoly ED s W - formPoly ED s' W) ≠ 0 := by
      rw [map_sub, aeval_formPoly, aeval_formPoly, hbar, map_smul, map_smul, ← smul_sub, smul_eq_mul]
      exact mul_ne_zero hq' (sub_ne_zero.2 hne)
    obtain ⟨c, hc0, hc⟩ := branchVal_ne_zero ED _ hU
    refine ⟨c, W, hc0, hW, fun _ p hp Lam hLam => ?_⟩
    have := hc p hp Lam hLam
    rw [map_sub, eval_formPoly, eval_formPoly] at this
    exact sub_ne_zero.1 this
  choose c W hc0 hW hne using key
  let e : Fin (Fintype.card (Fin ED.n × Fin ED.n)) ≃ Fin ED.n × Fin ED.n := (Fintype.equivFin _).symm
  refine ⟨∏ ss, c ss, Finset.prod_ne_zero_iff.2 fun ss _ => hc0 ss, _, fun j => W (e j), fun j => hW _,
    fun p hp Lam hLam s s' hss => ⟨e.symm (s, s'), ?_⟩⟩
  rw [map_prod] at hp
  have hp' := Finset.prod_ne_zero_iff.1 hp (s, s') (Finset.mem_univ _)
  show fieldAt (Lam s) p (W (e (e.symm (s, s')))) ≠ fieldAt (Lam s') p (W (e (e.symm (s, s'))))
  rw [Equiv.apply_symm_apply]
  exact hne (s, s') hss p hp' Lam hLam

/-- `Iso3.PtDistinctInput` -/
theorem ptDistinctInput : PtDistinctInput := fun _ ED => ptDistinct ED

end Iso3

end S45

end Circle
