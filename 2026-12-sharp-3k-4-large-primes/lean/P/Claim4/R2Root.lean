import P.Claim4.R2Sim2

/-!
# (R2): the root pencil

* `G1_root_eq`: at a run root `ξ = ζ^s`, `𝖬¹_c(ξ) = (Q/ξ) Δ B(V(s), P(s)) Δ` (from the proof of `rank_G1_root`);
* `G1ev_eq_D`, `Dev_add`, `Dev_smul`: `c ↦ 𝖬¹_c(ξ)` is linear on inputs vanishing at `ξ` (`ξ 𝖬'_c(ξ)` form);
* `dirCoefs_supp`, `dirCoefs_run`, `Vz_dir_onList`, `Pz_dir_onList`: the direction data live on their list;
* `ΓB_eq_smul_Γ`: `ΓB = d³ Γ` for the explicit adapted basis (`adaptedBlock`);
* `Adapted.rank_Γ_cast`: casting an adapted basis along equalities of the pencil keeps `rank Γ`.
-/

open Matrix Polynomial Module Kronecker

set_option linter.unusedSectionVars false

noncomputable section

namespace Circle

variable {m₁ m₂ m₃ : ℕ}

/-! ### the value at a run root -/

theorem G1_root_eq (MM : MatchedMinimum m₁ m₂ m₃) (Q : ℕ) [NeZero Q] (c : Fin 3 → ZMod Q → ℂ) (s : ZMod Q)
    (hc : ∀ l u, u ∉ digits MM Q l → c l u = 0) (hcs : ∀ l, transformOf Q (c l) s = 0) :
    (MM.T.G1 Q (Grid.ell Q s) c).map (eval (Grid.ell Q s)) =
      ((Q : ℂ) / Grid.ell Q s) • (Matrix.diagonal (fun v => Grid.ell Q s ^ Grid.liftStart MM.T Q v) *
        Grid.Btest MM.T (Grid.Vz MM.T Q c (Grid.ell Q s)) (Grid.Pz MM.T Q c (Grid.ell Q s)) *
        Matrix.diagonal (fun v => Grid.ell Q s ^ Grid.liftStart MM.T Q v)) := by
  have hξ : (Grid.ell Q s) ^ Q = 1 := by
    rw [Grid.ell, ← pow_mul, mul_comm, pow_mul, (Grid.zeta_prim Q).pow_eq_one, one_pow]
  have hV : Grid.Vz MM.T Q c (Grid.ell Q s) ∈ (zeroSum : Submodule ℂ (Idx m₁ m₂ m₃ → ℂ)) :=
    Grid.Vz_mem_zeroSum Q MM c hc hcs
  set ξ := Grid.ell Q s
  have hξ0 : ξ ≠ 0 := Grid.ell_ne_zero Q s
  ext v w
  have h0 : eval ξ (Grid.gridMat MM.T Q c v w) = 0 := gridMat_eval_run MM Q c s hc hcs v w
  have hd := Grid.gridMat_deriv_root MM.T Q MM.liftAvoid c hξ0 hξ hV v w
  rw [Matrix.map_apply, Trio.G1, Matrix.map_apply, eval_divX_eq_deriv h0]
  simp only [Matrix.smul_apply, smul_eq_mul, Matrix.diagonal_mul, Matrix.mul_diagonal, Grid.Btest]
  field_simp
  rw [mul_comm, hd]; ring

/-! ### linearity in the inputs -/

theorem gridMat_add (T : Trio m₁ m₂ m₃) (Q : ℕ) [NeZero Q] (c c' : Fin 3 → ZMod Q → ℂ) :
    Grid.gridMat T Q (c + c') = Grid.gridMat T Q c + Grid.gridMat T Q c' := by
  refine Matrix.ext fun v w => ?_
  simp [Grid.gridMat, Finset.sum_add_distrib, add_mul, mul_add]

theorem gridMat_smul (T : Trio m₁ m₂ m₃) (Q : ℕ) [NeZero Q] (a : ℂ) (c : Fin 3 → ZMod Q → ℂ) :
    Grid.gridMat T Q (a • c) = Polynomial.C a • Grid.gridMat T Q c := by
  refine Matrix.ext fun v w => ?_
  simp only [Grid.gridMat, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum, Pi.smul_apply]
  refine Finset.sum_congr rfl (fun u _ => Finset.sum_congr rfl (fun d _ => ?_))
  rw [Polynomial.C_mul, Polynomial.C_mul, Polynomial.C_mul]; ring

/-- `ξ ↦` the derivative of `𝖬_c` evaluated at `ξ` -/
def Dev (T : Trio m₁ m₂ m₃) (Q : ℕ) [NeZero Q] (ξ : ℂ) (c : Fin 3 → ZMod Q → ℂ) :
    Matrix (Idx m₁ m₂ m₃) (Idx m₁ m₂ m₃) ℂ :=
  (Grid.gridMat T Q c).map fun p => (derivative p).eval ξ

theorem Dev_add (T : Trio m₁ m₂ m₃) (Q : ℕ) [NeZero Q] (ξ : ℂ) (c c' : Fin 3 → ZMod Q → ℂ) :
    Dev T Q ξ (c + c') = Dev T Q ξ c + Dev T Q ξ c' := by
  refine Matrix.ext fun v w => ?_; simp [Dev, gridMat_add]

theorem Dev_smul (T : Trio m₁ m₂ m₃) (Q : ℕ) [NeZero Q] (ξ : ℂ) (a : ℂ) (c : Fin 3 → ZMod Q → ℂ) :
    Dev T Q ξ (a • c) = a • Dev T Q ξ c := by
  refine Matrix.ext fun v w => ?_; simp [Dev, gridMat_smul, Polynomial.derivative_mul]

theorem G1ev_eq_D (T : Trio m₁ m₂ m₃) (Q : ℕ) [NeZero Q] {ξ : ℂ} (c : Fin 3 → ZMod Q → ℂ)
    (h : ∀ v w, (Grid.gridMat T Q c v w).eval ξ = 0) : (T.G1 Q ξ c).map (eval ξ) = Dev T Q ξ c := by
  refine Matrix.ext fun v w => ?_
  rw [Matrix.map_apply, Trio.G1, Matrix.map_apply, eval_divX_eq_deriv (h v w)]; rfl

/-! ### the direction data -/

theorem dirCoefs_supp (MM : MatchedMinimum m₁ m₂ m₃) (Q : ℕ) [NeZero Q] (R : ℕ) {n₀ : ℕ} (lj : Fin n₀ → Fin 3)
    (y : Fin n₀ → Fin 2 → ZMod Q → ℂ) (hy : ∀ j k, y j k ∈ Wspace Q (digits MM Q (lj j)) R) (j : Fin n₀)
    (k : Fin 2) : ∀ l u, u ∉ digits MM Q l → dirCoefs Q lj y j k l u = 0 := by
  intro l u hu
  simp only [dirCoefs, coefsOn]
  split_ifs with h
  · subst h; exact (coefs_W MM Q R _ _ (hy j k)).1 u hu
  · rfl

theorem dirCoefs_run (MM : MatchedMinimum m₁ m₂ m₃) (Q : ℕ) [NeZero Q] (R : ℕ) {n₀ : ℕ} (lj : Fin n₀ → Fin 3)
    (y : Fin n₀ → Fin 2 → ZMod Q → ℂ) (hy : ∀ j k, y j k ∈ Wspace Q (digits MM Q (lj j)) R) (j : Fin n₀)
    (k : Fin 2) (s : ZMod Q) (hs : s ∈ Srun Q R) : ∀ l, transformOf Q (dirCoefs Q lj y j k l) s = 0 := by
  intro l
  by_cases h : l = lj j
  · subst h
    have := (coefs_W MM Q R _ _ (hy j k)).2 s hs
    have e : dirCoefs Q lj y j k (lj j) = fun u => Grid.coefL Q u (y j k) := by
      funext u; simp [dirCoefs, coefsOn]
    rw [e]; exact this
  · simp [dirCoefs, coefsOn, h, transformOf]

theorem Vz_dir_onList (T : Trio m₁ m₂ m₃) (Q : ℕ) [NeZero Q] {n₀ : ℕ} (lj : Fin n₀ → Fin 3)
    (y : Fin n₀ → Fin 2 → ZMod Q → ℂ) (j : Fin n₀) (k : Fin 2) (z : ℂ) :
    Grid.Vz T Q (dirCoefs Q lj y j k) z ∈ (onList (lj j) : Submodule ℂ (Idx m₁ m₂ m₃ → ℂ)) := by
  intro u hu
  simp [Grid.Vz, dirCoefs, coefsOn, hu]

theorem Pz_dir_onList (T : Trio m₁ m₂ m₃) (Q : ℕ) [NeZero Q] {n₀ : ℕ} (lj : Fin n₀ → Fin 3)
    (y : Fin n₀ → Fin 2 → ZMod Q → ℂ) (j : Fin n₀) (k : Fin 2) (z : ℂ) :
    Grid.Pz T Q (dirCoefs Q lj y j k) z ∈ (onList (lj j) : Submodule ℂ (Idx m₁ m₂ m₃ → ℂ)) := by
  intro u hu
  simp [Grid.Pz, dirCoefs, coefsOn, hu]

end Circle

namespace Claim4

variable {K : Type*} [Field K] {m s : ℕ}

/-- **`ΓB = d³ Γ`** for the explicit adapted basis -/
theorem ΓB_eq_smul_Γ {N : Matrix (Fin m ⊕ Fin s) (Fin m ⊕ Fin s) K} (M : Matrix (Fin m ⊕ Fin s) (Fin m ⊕ Fin s) K)
    (hN : Nᵀ = -N) (hA : IsUnit N.toBlocks₁₁.det) (hrank : N.rank ≤ m)
    (hfirst : ∀ z z', N *ᵥ z = 0 → N *ᵥ z' = 0 → z ⬝ᵥ (M *ᵥ z') = 0) :
    ΓB N M = dB N ^ 3 • (adaptedBlock M hN hA hrank hfirst).Γ := by
  have hadj : N.toBlocks₁₁.adjugate = dB N • N.toBlocks₁₁⁻¹ := by
    rw [Matrix.inv_def, smul_smul, show dB N * Ring.inverse N.toBlocks₁₁.det = 1 from
      Ring.mul_inverse_cancel _ hA, one_smul]
  show ΓB N M = dB N ^ 3 • gam N.toBlocks₁₁ (M.toBlocks₁₁ * blockZ N + M.toBlocks₁₂)
    ((blockZ N)ᵀ * M.toBlocks₁₁ + M.toBlocks₂₁)
  simp only [ΓB, gam, bB_eq M hA, cB_eq M hA, hadj, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  rw [smul_neg]; congr 2; ring

theorem rank_ΓB_eq {N : Matrix (Fin m ⊕ Fin s) (Fin m ⊕ Fin s) K} (M : Matrix (Fin m ⊕ Fin s) (Fin m ⊕ Fin s) K)
    (hN : Nᵀ = -N) (hA : IsUnit N.toBlocks₁₁.det) (hrank : N.rank ≤ m)
    (hfirst : ∀ z z', N *ᵥ z = 0 → N *ᵥ z' = 0 → z ⬝ᵥ (M *ᵥ z') = 0) :
    (ΓB N M).rank = (adaptedBlock M hN hA hrank hfirst).Γ.rank := by
  rw [ΓB_eq_smul_Γ M hN hA hrank hfirst]
  exact rank_smul_of_isUnit (u := dB N ^ 3) (hA.pow 3) _

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem Adapted.rank_Γ_cast {M₀ M₀' M M' : Matrix ι ι K} (h₀ : M₀ = M₀') (h₁ : M = M') (D : Adapted M₀ M) :
    (h₀ ▸ h₁ ▸ D : Adapted M₀' M').Γ.rank = D.Γ.rank := by
  subst h₀; subst h₁; rfl

/-- first-order vanishing transported along a reindexing -/
theorem first_order_reindex {ι' : Type*} [Fintype ι'] [DecidableEq ι'] (σ : ι' ≃ ι) {N M : Matrix ι ι K}
    (h : ∀ z z', N *ᵥ z = 0 → N *ᵥ z' = 0 → z ⬝ᵥ (M *ᵥ z') = 0) :
    ∀ z z', N.submatrix σ σ *ᵥ z = 0 → N.submatrix σ σ *ᵥ z' = 0 → z ⬝ᵥ (M.submatrix σ σ *ᵥ z') = 0 := by
  intro z z' hz hz'
  have e : ∀ (P : Matrix ι ι K) (w : ι' → K), P.submatrix σ σ *ᵥ w = (P *ᵥ (w ∘ σ.symm)) ∘ σ := by
    intro P w
    rw [show P.submatrix σ σ = Matrix.reindex σ.symm σ.symm P from rfl, Matrix.reindex_apply,
      Matrix.submatrix_mulVec_equiv]
    funext i; simp
  have hz1 : N *ᵥ (z ∘ σ.symm) = 0 := by
    funext i
    have := congrFun (e N z ▸ hz : (N *ᵥ (z ∘ σ.symm)) ∘ σ = 0) (σ.symm i)
    simpa using this
  have hz1' : N *ᵥ (z' ∘ σ.symm) = 0 := by
    funext i
    have := congrFun (e N z' ▸ hz' : (N *ᵥ (z' ∘ σ.symm)) ∘ σ = 0) (σ.symm i)
    simpa using this
  have := h _ _ hz1 hz1'
  rw [e M z']
  rw [show z ⬝ᵥ ((M *ᵥ (z' ∘ σ.symm)) ∘ σ) = (z ∘ σ.symm) ⬝ᵥ (M *ᵥ (z' ∘ σ.symm)) by
    simp only [dotProduct]
    exact (Fintype.sum_equiv σ _ _ fun i => by simp)]
  exact this

end Claim4
