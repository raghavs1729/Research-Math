import P.Claim4.CountL2b

/-!
# `count`, (L2), part 3: `gamRoot ≥ g ν` at the run roots, generically (`Trio.l2_full`)

As `Trio.r2_full` (R2Main.lean) with the inequality reversed: at a run root, `gamRoot = rank Γ` of the Kronecker
pencil `= Σ_ε rank gMat(…)` (`kron_rank_Γ`, here with the block `r₀ × c₀` of the `g`-attaining data, nonsingular at
generic inputs), and every sign pattern has rank `≥ g` at generic inputs (`generic_simdata`).
-/

open Matrix Polynomial Module Kronecker

set_option linter.unusedSectionVars false

noncomputable section

namespace Circle

variable {m₁ m₂ m₃ : ℕ}

namespace Trio

variable (Q : ℕ) [NeZero Q]

/-- **(L2)**: at the run roots, `gamRoot ≥ g ν` for the blocks of size `rank N₁(ζ^s)` -/
def L2Full (MM : MatchedMinimum m₁ m₂ m₃) (L : ℕ) {n₀ : ℕ} (lj : Fin n₀ → Fin 3) : Prop :=
  Generically fun c : SecVar Q (⌊MM.T.A.mass * Q⌋₊ - L) (digits MM Q) n₀ → ℂ =>
    ∀ s ∈ Srun Q (⌊MM.T.A.mass * Q⌋₊ - L), ∀ (m : ℕ) (b : Fin m → Idx m₁ m₂ m₃ × Aux n₀)
      (hb : Function.Injective b),
      (((MM.T.N1 Q (Grid.ell Q s) n₀ (baseIn Q _ (digits MM Q) c)).submatrix b b).map (eval (Grid.ell Q s))).det ≠ 0 →
      m = ((MM.T.N1 Q (Grid.ell Q s) n₀ (baseIn Q _ (digits MM Q) c)).map (eval (Grid.ell Q s))).rank →
        MM.T.gGen * 2 ^ n₀ ≤
          gamRoot Q MM.T (Grid.ell Q s) lj (baseIn Q _ (digits MM Q) c) (dirIn Q _ (digits MM Q) lj c) b hb

end Trio

theorem Trio.l2_full (MM : MatchedMinimum m₁ m₂ m₃) (hsc : MM.T.ScalarTest) {n₀ : ℕ} {lj : Fin n₀ → Fin 3}
    (hGD : MM.T.GData lj) :
    ∃ L₁ q₁ : ℕ, 0 < q₁ ∧ ∀ L ≥ L₁, ∀ Q, ∀ [NeZero Q], q₁ ∣ Q → MM.T.GridOK Q →
      Trio.L2Full Q MM L lj := by
  classical
  obtain ⟨LS, qS, hqS, hS⟩ := hsurj_of_sim MM
  refine ⟨LS, qS, hqS, fun L hL Q _ hqQ ok => ?_⟩
  set R := ⌊MM.T.A.mass * Q⌋₊ - L
  have hsurj := hS L hL Q hqQ
  set ρg := (contract (MM.T.Sexp (F := KE m₁ m₂ m₃)) genE4 +
    contract Jform (genPt : Idx m₁ m₂ m₃ → KE m₁ m₂ m₃)).rank
  set ρ₀ := (contract (MM.T.tauZ (zGen : K1 m₁ m₂ m₃)) xGen).rank
  have hsc' : ρ₀ ≤ ρg := hsc
  obtain ⟨r₀, c₀, coef, vG, wG, hδG, hvE, hvL, hwL, hGG⟩ := hGD
  have hGU : ∀ ε : Aux n₀, MM.T.gGen ≤ ((MM.T.GU lj (Claim4.sgnAux ε) r₀ c₀).map
      (algebraMap (Trio.RS m₁ m₂ m₃ n₀) (FractionRing (Trio.RS m₁ m₂ m₃ n₀)))).rank := fun ε =>
    MM.T.le_rank_GU lj r₀ c₀ coef vG wG hvE hvL hwL hGG _ (fun j => by
      simp only [Claim4.sgnAux]; split_ifs <;> norm_num)
  refine (((generic_btest MM Q R hsurj).comp' Sum.inl Sum.inl_injective).and
    (Trio.generic_simdata MM Q R lj hsurj r₀ c₀ hδG hGU)).mono
    fun c ⟨hc, hsim⟩ s hs m b hb hdet hm => ?_
  set x := baseIn Q R (digits MM Q) c
  set y := dirIn Q R (digits MM Q) lj c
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
  obtain ⟨hδs, hsimε⟩ := hsim s hs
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
  have hkr := Claim4.kron_rank_Γ G1x A B haltx (fun j => halty j 0) (fun j => halty j 1) r cc hrc hrk hpair Dk
  have hεge : ∀ ε : Aux n₀, MM.T.gGen ≤ (Claim4.gMat G1x r cc (Claim4.sgnAux ε) A (fun j => -B j)).rank := by
    intro ε
    have hA' : A = fun j => u • (diagonal Δ * Grid.Btest MM.T (Vd j 0) (Pd j 0) * diagonal Δ) := by
      funext j; exact hGy j 0
    have hB' : (fun j => -B j) = fun j => u • (diagonal Δ * (-Grid.Btest MM.T (Vd j 1) (Pd j 1)) * diagonal Δ) := by
      funext j; simp only [B]; rw [hGy j 1]; simp
    rw [hA', hB', hGx]
    obtain ⟨u', hu', he⟩ := Claim4.gMat_smul u hu (diagonal Δ * Grid.Btest MM.T V P * diagonal Δ) r cc
      (Claim4.sgnAux ε) (fun j => diagonal Δ * Grid.Btest MM.T (Vd j 0) (Pd j 0) * diagonal Δ)
      (fun j => diagonal Δ * (-Grid.Btest MM.T (Vd j 1) (Pd j 1)) * diagonal Δ)
    rw [he, Claim4.rank_smul_of_isUnit hu', Claim4.rank_gMat_diag_conj Δ hΔ]
    exact hsimε ε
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
  set σ := Claim4.blockEquiv b hb
  have hNalt : (Nξ.submatrix σ σ)ᵀ = -(Nξ.submatrix σ σ) := by
    have hN : Nξᵀ = -Nξ := by
      rw [hNξ, ← kroneckerMap_transpose, haltx, Matrix.transpose_one]; ext; simp [kroneckerMap_apply]
    rw [Matrix.transpose_submatrix, hN]; rfl
  have hA : IsUnit (Nξ.submatrix σ σ).toBlocks₁₁.det := by
    rw [Claim4.toBlocks₁₁_blockEquiv]; exact isUnit_iff_ne_zero.2 hdet
  have hrank : (Nξ.submatrix σ σ).rank ≤ m := by
    rw [show Nξ.submatrix σ σ = Matrix.reindex σ.symm σ.symm Nξ from rfl, Matrix.rank_reindex, hm]
  have hfirst := Claim4.first_order_reindex σ (fun z z' hz hz' => Dc.first_order z z' hz hz')
  have hγ : gamRoot Q MM.T ξ lj x y b hb = Dk.Γ.rank := by
    show (Claim4.ΓB (Nξ.submatrix σ σ) (Mξ.submatrix σ σ)).rank = _
    rw [Claim4.rank_ΓB_eq (Mξ.submatrix σ σ) hNalt hA hrank hfirst, ← hDc]
    exact Claim4.Adapted.rank_Γ_eq (Claim4.Adapted.reindex σ (Claim4.adaptedBlock (Mξ.submatrix σ σ) hNalt hA
      hrank hfirst)) Dc
  rw [hγ, hkr]
  calc MM.T.gGen * 2 ^ n₀ = ∑ _ε : Aux n₀, MM.T.gGen := by
        rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin,
          mul_comm]
    _ ≤ ∑ ε : Aux n₀, (Claim4.gMat G1x r cc (Claim4.sgnAux ε) A (fun j => -B j)).rank :=
        Finset.sum_le_sum fun ε _ => hεge ε

end Circle
