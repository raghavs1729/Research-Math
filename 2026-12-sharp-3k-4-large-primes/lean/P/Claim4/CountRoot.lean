import P.Claim4.CountRoot1
import P.Claim4.KronKer
import P.Claim4.CountSimKer
import P.Claim4.CountL2c
import P.Claim4.SecUpper

/-!
# `count`, step (d): the list sums of the sections vanish at the run roots (`Trio.rv_point`)

At an input where (R1), (U1), (R2), (L2), constant rank and `generic_simker` hold, and `g = b_D`: `γ = β`, so
`kernel_at_root` puts `Y(ζ^s)` in the kernel of `NB`, hence in the radical space of the root pencil
(`radSpace_of_NB`, `radSpace_of_reindex`); slice by slice in the kernels of the sign patterns (`kron_rad_blocks`);
after removing `Q/ξ` and `Δ`, `generic_simker` puts `Δ Y_e(ζ^s)` in `E`, i.e. `y^{(0)}_e(s) = 0`.
-/

open Matrix Polynomial Module Kronecker

set_option linter.unusedSectionVars false

noncomputable section

namespace Circle

variable {m₁ m₂ m₃ : ℕ}

set_option maxHeartbeats 1600000 in
/-- **the vanishing at one run root** -/
theorem Trio.rv_point (MM : MatchedMinimum m₁ m₂ m₃) (Q : ℕ) [NeZero Q] (ok : MM.T.GridOK Q) (R : ℕ)
    (hsc : MM.T.ScalarTest) {n₀ : ℕ} (lj : Fin n₀ → Fin 3) (r₀ c₀ : Fin (MM.T.Mg).rank → Idx m₁ m₂ m₃)
    (c : Trio.SecVar Q R (digits MM Q) n₀ → ℂ)
    (hc : ∀ s ∈ Srun Q R, (contract (MM.T.Sexp (F := KE m₁ m₂ m₃)) genE4 +
      contract Jform (genPt : Idx m₁ m₂ m₃ → KE m₁ m₂ m₃)).rank ≤
        (Grid.Btest MM.T (Grid.Vz MM.T Q (coefs Q (inputsOf Q R (digits MM Q) (c ∘ Sum.inl))) (Grid.ell Q s))
          (Grid.Pz MM.T Q (coefs Q (inputsOf Q R (digits MM Q) (c ∘ Sum.inl))) (Grid.ell Q s))).rank)
    (hsk : ∀ s ∈ Srun Q R,
      ((Grid.Btest MM.T (Trio.rootV MM Q R c s) (Trio.rootP MM Q R c s)).submatrix r₀ c₀).det ≠ 0 ∧
      ∀ ε : Aux n₀, MM.T.gGen ≤ (Claim4.gMat (Grid.Btest MM.T (Trio.rootV MM Q R c s) (Trio.rootP MM Q R c s)) r₀ c₀
        (Claim4.sgnAux ε) (fun j => Grid.Btest MM.T (Trio.rootVd MM Q R lj c s j 0) (Trio.rootPd MM Q R lj c s j 0))
        (fun j => -Grid.Btest MM.T (Trio.rootVd MM Q R lj c s j 1) (Trio.rootPd MM Q R lj c s j 1))).rank ∧
      ∀ u : Idx m₁ m₂ m₃ → ℂ, Claim4.gMat (Grid.Btest MM.T (Trio.rootV MM Q R c s) (Trio.rootP MM Q R c s)) r₀ c₀
        (Claim4.sgnAux ε) (fun j => Grid.Btest MM.T (Trio.rootVd MM Q R lj c s j 0) (Trio.rootPd MM Q R lj c s j 0))
        (fun j => -Grid.Btest MM.T (Trio.rootVd MM Q R lj c s j 1) (Trio.rootPd MM Q R lj c s j 1)) *ᵥ u = 0 →
        Claim4.blkK (Grid.Btest MM.T (Trio.rootV MM Q R c s) (Trio.rootP MM Q R c s)) r₀ c₀ *ᵥ u ∈ zeroSum)
    (D : Claim4.Adapted (MM.T.secBase Q n₀ (Trio.baseIn Q R (digits MM Q) c))
      (MM.T.secDir Q n₀ lj (Trio.dirIn Q R (digits MM Q) lj c)))
    (hβ : D.Γ.rank = MM.T.gGen * 2 ^ n₀)
    (hcr : ∀ s ∈ Srun Q R, (MM.T.secBase Q n₀ (Trio.baseIn Q R (digits MM Q) c)).rank ≤
      ((MM.T.N1 Q (Grid.ell Q s) n₀ (Trio.baseIn Q R (digits MM Q) c)).map (eval (Grid.ell Q s))).rank)
    (hγ : ∀ s ∈ Srun Q R, ∀ (m : ℕ) (b : Fin m → Idx m₁ m₂ m₃ × Aux n₀) (hb : Function.Injective b),
      (((MM.T.N1 Q (Grid.ell Q s) n₀ (Trio.baseIn Q R (digits MM Q) c)).submatrix b b).map
        (eval (Grid.ell Q s))).det ≠ 0 →
      m = ((MM.T.N1 Q (Grid.ell Q s) n₀ (Trio.baseIn Q R (digits MM Q) c)).map (eval (Grid.ell Q s))).rank →
        Trio.gamRoot Q MM.T (Grid.ell Q s) lj (Trio.baseIn Q R (digits MM Q) c) (Trio.dirIn Q R (digits MM Q) lj c)
          b hb = MM.T.gGen * 2 ^ n₀)
    (s : ZMod Q) (hs : s ∈ Srun Q R) (Y : Idx m₁ m₂ m₃ × Aux n₀ → ℂ[X])
    (hY : Y ∈ MM.T.secSpace Q n₀ lj (Trio.baseIn Q R (digits MM Q) c) (Trio.dirIn Q R (digits MM Q) lj c))
    (e : Aux n₀) : MM.T.yl (Q := Q) Y e 0 s = 0 := by
  classical
  set ρg := (contract (MM.T.Sexp (F := KE m₁ m₂ m₃)) genE4 +
    contract Jform (genPt : Idx m₁ m₂ m₃ → KE m₁ m₂ m₃)).rank
  set ρ₀ := (contract (MM.T.tauZ (zGen : K1 m₁ m₂ m₃)) xGen).rank
  have hsc' : ρ₀ ≤ ρg := hsc
  let x := baseIn Q R (digits MM Q) c
  let y := dirIn Q R (digits MM Q) lj c
  have hx := baseIn_mem Q MM R c
  have hy := dirIn_mem Q MM R lj c
  set ξ := Grid.ell Q s
  have hcx : ∀ l u, u ∉ digits MM Q l → coefs Q x l u = 0 := fun l u hu =>
    (coefs_W MM Q R (x l) l (hx l)).1 u hu
  have hcsx : ∀ l, transformOf Q (coefs Q x l) s = 0 := fun l => (coefs_W MM Q R (x l) l (hx l)).2 s hs
  have hcy := dirCoefs_supp MM Q R lj y hy
  have hcsy : ∀ j k, ∀ l, transformOf Q (dirCoefs Q lj y j k l) s = 0 := fun j k =>
    dirCoefs_run MM Q R lj y hy j k s hs
  set G1x := (MM.T.G1 Q ξ (coefs Q x)).map (eval ξ)
  set A : Fin n₀ → Matrix (Idx m₁ m₂ m₃) (Idx m₁ m₂ m₃) ℂ := fun j => (MM.T.G1 Q ξ (dirCoefs Q lj y j 0)).map (eval ξ)
  set B : Fin n₀ → Matrix (Idx m₁ m₂ m₃) (Idx m₁ m₂ m₃) ℂ := fun j => (MM.T.G1 Q ξ (dirCoefs Q lj y j 1)).map (eval ξ)
  -- ranks
  have hrB : G1x.rank = (Grid.Btest MM.T (Grid.Vz MM.T Q (coefs Q x) ξ) (Grid.Pz MM.T Q (coefs Q x) ξ)).rank :=
    rank_G1_root MM Q (coefs Q x) s hcx hcsx
  have hlow : ρg ≤ G1x.rank := by rw [hrB]; exact hc s hs
  have hup : G1x.rank ≤ ρ₀ := rank_G1_le MM Q ok _ s hcx hcsx
  have hρ : G1x.rank = ρg := le_antisymm (hup.trans hsc') hlow
  -- vanishing and alternation
  have hvan : ∀ c' : Fin 3 → ZMod Q → ℂ, (∀ l u, u ∉ digits MM Q l → c' l u = 0) →
      (∀ l, transformOf Q (c' l) s = 0) → ∀ v w, (Grid.gridMat MM.T Q c' v w).eval ξ = 0 :=
    fun c' h1 h2 => gridMat_eval_run MM Q c' s h1 h2
  have halt_of : ∀ c' : Fin 3 → ZMod Q → ℂ, (∀ v w, (Grid.gridMat MM.T Q c' v w).eval ξ = 0) →
      (Grid.gridMat MM.T Q c')ᵀ = -Grid.gridMat MM.T Q c' →
      ((MM.T.G1 Q ξ c').map (eval ξ))ᵀ = -((MM.T.G1 Q ξ c').map (eval ξ)) := by
    intro c' h0 ha
    rw [← Matrix.transpose_map, MM.T.G1_alt Q h0 ha]; ext; simp
  have haltx : G1x.transpose = -G1x := halt_of _ (hvan _ hcx hcsx) (by
    show (Grid.gridMat MM.T Q (fun l u => Grid.coefL Q u (x l)))ᵀ =
      -Grid.gridMat MM.T Q (fun l u => Grid.coefL Q u (x l))
    rw [Trio.gridMat_eq MM.T Q ok]; exact MM.T.gridMat_alt Q x)
  have halty : ∀ j k, ((MM.T.G1 Q ξ (dirCoefs Q lj y j k)).map (eval ξ))ᵀ =
      -((MM.T.G1 Q ξ (dirCoefs Q lj y j k)).map (eval ξ)) := fun j k =>
    halt_of _ (hvan _ (hcy j k) (hcsy j k)) (by
      show (Grid.gridMat MM.T Q (coefsOn Q (fun _ => y j k) (· = lj j)))ᵀ =
        -Grid.gridMat MM.T Q (coefsOn Q (fun _ => y j k) (· = lj j))
      rw [Trio.gridMatOn_eq MM.T Q ok]; exact MM.T.gridMatOn_alt Q _ _)
  -- maximal rank in every pencil
  have hdirOf : ∀ z : Fin n₀ × Fin 2, Claim4.dirOf A B z = (MM.T.G1 Q ξ (dirCoefs Q lj y z.1 z.2)).map (eval ξ) := by
    intro z; obtain ⟨j, t⟩ := z; fin_cases t <;> simp [Claim4.dirOf, A, B]
  have hpair : ∀ (z z' : Fin n₀ × Fin 2) (σ : ℂ),
      (G1x + σ • (Claim4.dirOf A B z + Claim4.dirOf A B z')).rank ≤ G1x.rank := by
    intro z z' σ
    rw [hdirOf, hdirOf]
    set csum := coefs Q x + σ • (dirCoefs Q lj y z.1 z.2 + dirCoefs Q lj y z'.1 z'.2)
    have hsupp : ∀ l u, u ∉ digits MM Q l → csum l u = 0 := fun l u hu => by
      simp [csum, hcx l u hu, hcy z.1 z.2 l u hu, hcy z'.1 z'.2 l u hu]
    have htr : ∀ l, transformOf Q (csum l) s = 0 := fun l => by
      rw [show csum l = coefs Q x l + σ • (dirCoefs Q lj y z.1 z.2 l + dirCoefs Q lj y z'.1 z'.2 l) from rfl,
        transformOf_comb, hcsx, hcsy, hcsy]; ring
    have e : G1x + σ • ((MM.T.G1 Q ξ (dirCoefs Q lj y z.1 z.2)).map (eval ξ) +
        (MM.T.G1 Q ξ (dirCoefs Q lj y z'.1 z'.2)).map (eval ξ)) = (MM.T.G1 Q ξ csum).map (eval ξ) := by
      have hGxD : G1x = Dev MM.T Q ξ (coefs Q x) := G1ev_eq_D _ _ _ (hvan _ hcx hcsx)
      rw [hGxD, G1ev_eq_D _ _ _ (hvan _ (hcy _ _) (hcsy _ _)),
        G1ev_eq_D _ _ _ (hvan _ (hcy _ _) (hcsy _ _)), G1ev_eq_D _ _ _ (hvan _ hsupp htr), Dev_add, Dev_smul,
        Dev_add]
    rw [e, hρ]
    exact (rank_G1_le MM Q ok csum s hsupp htr).trans (hsc'.trans le_rfl)
  -- the block and the Kronecker formula
  obtain ⟨hδs, hskε⟩ := hsk s hs
  set r := r₀
  set cc := c₀
  have hrk : G1x.rank = Fintype.card (Fin (MM.T.Mg).rank) := by rw [hρ, Fintype.card_fin]; rfl
  -- each sign pattern is bounded by `g`
  set u : ℂ := (Q : ℂ) / ξ
  have hu : IsUnit u := isUnit_iff_ne_zero.2 (div_ne_zero (Nat.cast_ne_zero.2 (NeZero.ne Q)) (Grid.ell_ne_zero Q s))
  set Δ : Idx m₁ m₂ m₃ → ℂ := fun v => ξ ^ Grid.liftStart MM.T Q v
  have hΔ : ∀ v, Δ v ≠ 0 := fun v => zpow_ne_zero _ (Grid.ell_ne_zero Q s)
  set V := Grid.Vz MM.T Q (coefs Q x) ξ
  set P := Grid.Pz MM.T Q (coefs Q x) ξ
  set Vd : Fin n₀ → Fin 2 → Idx m₁ m₂ m₃ → ℂ := fun j k => Grid.Vz MM.T Q (dirCoefs Q lj y j k) ξ
  set Pd : Fin n₀ → Fin 2 → Idx m₁ m₂ m₃ → ℂ := fun j k => Grid.Pz MM.T Q (dirCoefs Q lj y j k) ξ
  have hGx : G1x = u • (diagonal Δ * Grid.Btest MM.T V P * diagonal Δ) := G1_root_eq MM Q _ s hcx hcsx
  have hGy : ∀ j k, (MM.T.G1 Q ξ (dirCoefs Q lj y j k)).map (eval ξ) =
      u • (diagonal Δ * Grid.Btest MM.T (Vd j k) (Pd j k) * diagonal Δ) := fun j k =>
    G1_root_eq MM Q _ s (hcy j k) (hcsy j k)
  have hrc : (G1x.submatrix r cc).det ≠ 0 := by
    rw [hGx, show (u • (diagonal Δ * Grid.Btest MM.T V P * diagonal Δ)).submatrix r cc =
      u • (diagonal Δ * Grid.Btest MM.T V P * diagonal Δ).submatrix r cc from rfl, det_smul,
      Claim4.det_diag_conj Δ hΔ]
    refine mul_ne_zero (pow_ne_zero _ hu.ne_zero) (mul_ne_zero (mul_ne_zero ?_ ?_) hδs) <;>
      exact Finset.prod_ne_zero_iff.2 fun i _ => hΔ _
  obtain ⟨Dk⟩ := Claim4.kron_exists_adapted G1x A B haltx (fun j => halty j 0) (fun j => halty j 1) r cc hrc hrk
    hpair
  -- `γ` is `rank Γ` of the Kronecker pencil
  set Nξ := (MM.T.N1 Q ξ n₀ x).map (eval ξ)
  set Mξ := (MM.T.M1 Q ξ n₀ lj y).map (eval ξ)
  have hNξ : Nξ = G1x ⊗ₖ (1 : Matrix (Aux n₀) (Aux n₀) ℂ) := by
    ext a b'; simp only [Nξ, Trio.N1, Matrix.map_apply, kroneckerMap_apply, Matrix.one_apply]; split_ifs <;> simp [G1x]
  have hMξ : Mξ = ∑ j, (A j ⊗ₖ (secP j : Matrix (Aux n₀) (Aux n₀) ℂ) + B j ⊗ₖ (secQ j : Matrix (Aux n₀) (Aux n₀) ℂ)) := by
    have := Claim4.kronDirSum_map (Polynomial.evalRingHom ξ) (fun j => MM.T.G1 Q ξ (dirCoefs Q lj y j 0))
      (fun j => MM.T.G1 Q ξ (dirCoefs Q lj y j 1))
    exact this
  set Dc : Claim4.Adapted Nξ Mξ := hNξ.symm ▸ hMξ.symm ▸ Dk
  have hDc : Dc.Γ.rank = Dk.Γ.rank := Claim4.Adapted.rank_Γ_cast hNξ.symm hMξ.symm Dk
  have hBalt : Nξᵀ = -Nξ := by
    rw [hNξ, ← kroneckerMap_transpose, haltx, Matrix.transpose_one]; ext; simp [kroneckerMap_apply]
  obtain ⟨b, hdet⟩ := Claim4.exists_principal_block Nξ hBalt
  have hb := Claim4.injective_of_det_ne_zero Nξ b b hdet
  set σ := Claim4.blockEquiv b hb
  have hNalt : (Nξ.submatrix σ σ)ᵀ = -(Nξ.submatrix σ σ) := by
    have hN : Nξᵀ = -Nξ := by
      rw [hNξ, ← kroneckerMap_transpose, haltx, Matrix.transpose_one]; ext; simp [kroneckerMap_apply]
    rw [Matrix.transpose_submatrix, hN]; rfl
  have hA : IsUnit (Nξ.submatrix σ σ).toBlocks₁₁.det := by
    rw [Claim4.toBlocks₁₁_blockEquiv]; exact isUnit_iff_ne_zero.2 hdet
  have hrank : (Nξ.submatrix σ σ).rank ≤ Nξ.rank := by
    rw [show Nξ.submatrix σ σ = Matrix.reindex σ.symm σ.symm Nξ from rfl, Matrix.rank_reindex]
  have hfirst := Claim4.first_order_reindex σ (fun z z' hz hz' => Dc.first_order z z' hz hz')
  -- the section at the root (`kernel_at_root`, with `γ = β`)
  have hYrad : D.lstar *ᵥ (fun i => algebraMap ℂ[X] RatT (Y i)) = 0 := (D.mulVec_lstar_eq_zero_iff _).2 hY.2
  obtain ⟨h0, h1⟩ := run_hyps Q MM R lj x hx y hy s hs
  have hγβ : (Claim4.ΓB (((MM.T.N1 Q ξ n₀ x).submatrix σ σ).map (eval ξ))
      (((MM.T.M1 Q ξ n₀ lj y).submatrix σ σ).map (eval ξ))).rank = D.Γ.rank := by
    have := hγ s hs _ b hb hdet rfl
    rw [hβ]; exact this
  have hk := Claim4.kernel_at_root (MM.T.N1 Q ξ n₀ x) (MM.T.M1 Q ξ n₀ lj y) ξ (MM.T.N1_alt Q n₀ x ok h0) D
    (MM.T.secBase_eq_N1 Q ok n₀ x h0) (MM.T.secDir_eq_M1 Q ok n₀ lj y h1) b hb hdet (hcr s hs) hγβ
    (fun I J => MM.T.minorP Q lj x y D.Γ.rank I J) (fun I J => MM.T.minorP_map Q ok lj x y D I J) Y hYrad
  set v : Idx m₁ m₂ m₃ × Aux n₀ → ℂ := fun i => (Y i).eval ξ
  have hv' : v ∘ σ ∈ Circle.radSpace (Nξ.submatrix σ σ) (Mξ.submatrix σ σ) :=
    Claim4.radSpace_of_NB (Mξ.submatrix σ σ) hNalt hA hrank hfirst _ hk
  have hv := Claim4.radSpace_of_reindex σ v hv'
  rw [hNξ, hMξ] at hv
  have hblk := Claim4.kron_rad_blocks G1x A B haltx (fun j => halty j 0) (fun j => halty j 1) r cc hrc hrk hpair
    Dk v hv e
  -- remove `u` and `Δ`
  have hA' : A = fun j => u • (diagonal Δ * Grid.Btest MM.T (Vd j 0) (Pd j 0) * diagonal Δ) := by
    funext j; exact hGy j 0
  have hB' : (fun j => -B j) = fun j => u • (diagonal Δ * (-Grid.Btest MM.T (Vd j 1) (Pd j 1)) * diagonal Δ) := by
    funext j; simp only [B]; rw [hGy j 1]; simp
  rw [hA', hB', hGx] at hblk
  obtain ⟨u', hu', he⟩ := Claim4.gMat_smul u hu (diagonal Δ * Grid.Btest MM.T V P * diagonal Δ) r cc
    (Claim4.sgnAux e) (fun j => diagonal Δ * Grid.Btest MM.T (Vd j 0) (Pd j 0) * diagonal Δ)
    (fun j => diagonal Δ * (-Grid.Btest MM.T (Vd j 1) (Pd j 1)) * diagonal Δ)
  rw [he, Matrix.smul_mulVec] at hblk
  have hblk2 := (smul_eq_zero.1 hblk).resolve_left hu'.ne_zero
  have hker := Claim4.gMat_diag_conj_ker Δ hΔ (Grid.Btest MM.T V P) r cc (Claim4.sgnAux e) _ _ _ hblk2
  have hE := (hskε e).2 _ hker
  -- `Δ v_e` is in the kernel of `B(V, P)`
  have hkerv : G1x *ᵥ (fun a => v (a, e)) = 0 := Claim4.kron_slice_ker G1x v hv.1 e
  have hBv : Grid.Btest MM.T V P *ᵥ (diagonal Δ *ᵥ fun a => v (a, e)) = 0 := by
    rw [hGx, Matrix.smul_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec] at hkerv
    have h3 := (smul_eq_zero.1 hkerv).resolve_left hu.ne_zero
    have h2 : diagonal (fun v => (Δ v)⁻¹) *ᵥ (diagonal Δ *ᵥ (Grid.Btest MM.T V P *ᵥ
        (diagonal Δ *ᵥ fun a => v (a, e)))) = 0 := by rw [h3, Matrix.mulVec_zero]
    rwa [Matrix.mulVec_mulVec, Claim4.diag_inv_mul Δ hΔ, Matrix.one_mulVec] at h2
  have hE' : Claim4.blkK (Grid.Btest MM.T V P) r cc *ᵥ (diagonal Δ *ᵥ fun a => v (a, e)) ∈ zeroSum := hE
  rw [Claim4.blkK_mulVec_of_ker hBv] at hE'
  have hΔv : diagonal Δ *ᵥ (fun a => v (a, e)) ∈ zeroSum := by
    have := Submodule.smul_mem _ ((Grid.Btest MM.T V P).submatrix r cc).det⁻¹ hE'
    have hδs' : ((Grid.Btest MM.T V P).submatrix r cc).det ≠ 0 := hδs
    rwa [smul_smul, inv_mul_cancel₀ hδs', one_smul] at this
  -- `y^{(0)}_e(s)` is the list-`0` sum of `Δ v_e`
  have hyHat : MM.T.yHat Y e s = diagonal Δ *ᵥ (fun a => v (a, e)) := by
    funext b'
    rw [Matrix.mulVec_diagonal]
    simp only [yHat, v, Δ]
    rw [show omg Q s = Grid.ell Q s from rfl, show Grid.liftStart MM.T Q b' = MM.T.shiftOf Q b' from
      MM.T.shift_eq Q ok b']
    ring
  show listSum 0 (MM.T.yHat Y e s) = 0
  rw [hyHat]
  exact (Grid.mem_zeroSum_iff _).1 hΔv 0

end Circle
