import P.Claim4.R1Grid

/-!
# (R1) proved: `b_D ν ≤ rank Γ` over `ℂ(T)`, generically (paper Lemma gridgeneric, lower bound)

`Trio.r1_of_data`: given the `b_D`-attaining data at the generic point `(z, x)` of `ι_x τ_z` (a block `r₀, c₀` of
size `ρ = rank ι_x τ_z`, direction pairs `p_j, q_j` on lists `lj j`, coefficients, `rank gMat = b_D`), for every large
band and every large order with `GridOK`, generically in the input coefficients, every adapted basis `D` of the grid
pencil `secBase + δ secDir` has `b_D 2^N ≤ rank D.Γ`.

Proof: `rank D.Γ = rank gMat(secBase, R', C', 1, secDir, secDirᵀ)` (`rank_Γ_eq_gMat`, block `R' = r₀ × Aux`); this
`gMat` is the specialization of the universal `univU`; `generic_of_spec` with `ψ = psiF`, where
`rank univU(ψ) = rank Γ_ψ = Σ_ε rank(…) ≥ 2^N b_D` (`kron_exists_adapted`, `kron_rank_Γ`, `eps_bound`, `hpair_F`).
-/

open Matrix Polynomial Module Kronecker

set_option linter.unusedSectionVars false

noncomputable section

namespace Circle

variable {m₁ m₂ m₃ : ℕ}

local notation "φ" => algebraMap ℂ[X] Trio.RatT

namespace Trio

variable (T : Trio m₁ m₂ m₃) (Q : ℕ) [NeZero Q] (R : ℕ) (X0 : Fin 3 → Finset (ZMod Q)) (N : ℕ)
  (lj : Fin N → Fin 3)

/-- the universal direction matrix of the pencil -/
def univDir : Matrix (Idx m₁ m₂ m₃ × Aux N) (Idx m₁ m₂ m₃ × Aux N) (UA Q R X0 N) :=
  ∑ j, (T.univD Q R X0 N lj j 0 ⊗ₖ (secP j : Matrix (Aux N) (Aux N) (UA Q R X0 N)) +
    T.univD Q R X0 N lj j 1 ⊗ₖ (secQ j : Matrix (Aux N) (Aux N) (UA Q R X0 N)))

/-- the block `r × Aux` -/
def kblock {ρ : ℕ} (r : Fin ρ → Idx m₁ m₂ m₃) : Fin ρ × Aux N → Idx m₁ m₂ m₃ × Aux N := fun p => (r p.1, p.2)

/-- **the universal `gMat`** -/
def univU {ρ : ℕ} (r c : Fin ρ → Idx m₁ m₂ m₃) : Matrix (Idx m₁ m₂ m₃ × Aux N) (Idx m₁ m₂ m₃ × Aux N) (UA Q R X0 N) :=
  Claim4.gMat (T.univB Q R X0 N ⊗ₖ (1 : Matrix (Aux N) (Aux N) (UA Q R X0 N))) (kblock N r) (kblock N c)
    (fun _ : Unit => 1) (fun _ => T.univDir Q R X0 N lj) (fun _ => (T.univDir Q R X0 N lj)ᵀ)

omit [NeZero Q] in
theorem kron_one_submatrix {S : Type*} [CommRing S] {ρ : ℕ} (A : Matrix (Idx m₁ m₂ m₃) (Idx m₁ m₂ m₃) S)
    (r c : Fin ρ → Idx m₁ m₂ m₃) :
    (A ⊗ₖ (1 : Matrix (Aux N) (Aux N) S)).submatrix (kblock N r) (kblock N c) =
      A.submatrix r c ⊗ₖ (1 : Matrix (Aux N) (Aux N) S) := by
  ext ⟨i, e⟩ ⟨i', e'⟩; simp [kblock, kroneckerMap_apply]

omit [NeZero Q] in
theorem det_kron_one_submatrix {S : Type*} [CommRing S] {ρ : ℕ} (A : Matrix (Idx m₁ m₂ m₃) (Idx m₁ m₂ m₃) S)
    (r c : Fin ρ → Idx m₁ m₂ m₃) :
    ((A ⊗ₖ (1 : Matrix (Aux N) (Aux N) S)).submatrix (kblock N r) (kblock N c)).det =
      (A.submatrix r c).det ^ Fintype.card (Aux N) := by
  rw [kron_one_submatrix, det_kronecker, det_one, one_pow, mul_one]

end Trio

/-- **(R1)** from the `b_D`-attaining data -/
theorem Trio.r1_of_data (MM : MatchedMinimum m₁ m₂ m₃) {N : ℕ} (lj : Fin N → Fin 3) {ρ : ℕ}
    (r₀ c₀ : Fin ρ → Idx m₁ m₂ m₃)
    (hδ : ((contract (MM.T.tauZ (zGen : K1 m₁ m₂ m₃)) xGen).submatrix r₀ c₀).det ≠ 0)
    (hρ : (contract (MM.T.tauZ (zGen : K1 m₁ m₂ m₃)) xGen).rank = ρ)
    (coef : Fin N → K1 m₁ m₂ m₃) (p q : Fin N → Idx m₁ m₂ m₃ → K1 m₁ m₂ m₃)
    (hp : ∀ j, p j ∈ onList (lj j)) (hq : ∀ j, q j ∈ onList (lj j))
    (hG : (Claim4.gMat (contract (MM.T.tauZ (zGen : K1 m₁ m₂ m₃)) xGen) r₀ c₀ coef
      (fun a => contract (MM.T.tauZ (zGen : K1 m₁ m₂ m₃)) (p a))
      (fun a => contract (MM.T.tauZ (zGen : K1 m₁ m₂ m₃)) (q a))).rank = MM.T.bGen) :
    ∃ L₁ q₁ : ℕ, 0 < q₁ ∧ ∀ L ≥ L₁, ∀ Q, ∀ [NeZero Q], q₁ ∣ Q → MM.T.GridOK Q →
      Generically fun c : Trio.SecVar Q (⌊MM.T.A.mass * Q⌋₊ - L) (digits MM Q) N → ℂ =>
        ∀ D : Claim4.Adapted (MM.T.secBase Q N (Trio.baseIn Q _ (digits MM Q) c))
            (MM.T.secDir Q N lj (Trio.dirIn Q _ (digits MM Q) lj c)),
          MM.T.bGen * 2 ^ N ≤ D.Γ.rank := by
  classical
  obtain ⟨L₁, q₁, hq₁, hone⟩ := hone_of_grid MM
  refine ⟨L₁, q₁, hq₁, fun L hL Q _ hqQ ok => ?_⟩
  set T := MM.T
  set R := ⌊MM.T.A.mass * Q⌋₊ - L
  set X0 := digits MM Q
  have hQ : 0 < Q := Nat.pos_of_ne_zero (NeZero.ne Q)
  have hon := hone L hL Q hqQ
  set ψ := T.psiF Q R X0 N hQ hon
  set D0 := diagonal (T.DeltaF Q N)
  set M₀ψ := D0 * T.M0F Q N hQ * D0
  set Aψ : Fin N → Matrix (Idx m₁ m₂ m₃) (Idx m₁ m₂ m₃) (FF m₁ m₂ m₃ N) := fun j => D0 * T.DirF Q N lj j 0 * D0
  set Bψ : Fin N → Matrix (Idx m₁ m₂ m₃) (Idx m₁ m₂ m₃) (FF m₁ m₂ m₃ N) := fun j => D0 * T.DirF Q N lj j 1 * D0
  have hD0t : D0ᵀ = D0 := diagonal_transpose _
  have hconj_alt : ∀ M : Matrix (Idx m₁ m₂ m₃) (Idx m₁ m₂ m₃) (FF m₁ m₂ m₃ N), Mᵀ = -M →
      (D0 * M * D0)ᵀ = -(D0 * M * D0) := fun M hM => by
    rw [Matrix.transpose_mul, Matrix.transpose_mul, hD0t, hM]; simp [Matrix.mul_assoc]
  have hMalt : M₀ψᵀ = -M₀ψ := hconj_alt _ (by
    rw [M0F, Trio.tauZ, ← altE_eq, ← contr_eq, contr_altE_transpose])
  have hDalt : ∀ j k, (D0 * T.DirF Q N lj j k * D0)ᵀ = -(D0 * T.DirF Q N lj j k * D0) := fun j k =>
    hconj_alt _ (by rw [DirF, Trio.tauZ, ← altE_eq, ← contr_eq, contr_altE_transpose])
  have hf := (embed m₁ m₂ m₃ N).comp (powHom (m₁ := m₁) (m₂ := m₂) (m₃ := m₃) Q hQ)
  have hdetM0 : ((T.M0F Q N hQ).submatrix r₀ c₀).det ≠ 0 := by
    rw [M0F_eq, show ((contract (T.tauZ (zGen : K1 m₁ m₂ m₃)) xGen).map
        ((embed m₁ m₂ m₃ N).comp (powHom Q hQ))).submatrix r₀ c₀ =
      ((contract (T.tauZ (zGen : K1 m₁ m₂ m₃)) xGen).submatrix r₀ c₀).map
        ((embed m₁ m₂ m₃ N).comp (powHom Q hQ)) from rfl,
      show (((contract (T.tauZ (zGen : K1 m₁ m₂ m₃)) xGen).submatrix r₀ c₀).map
        ((embed m₁ m₂ m₃ N).comp (powHom Q hQ))).det = ((embed m₁ m₂ m₃ N).comp (powHom Q hQ))
          ((contract (T.tauZ (zGen : K1 m₁ m₂ m₃)) xGen).submatrix r₀ c₀).det from (RingHom.map_det _ _).symm]
    exact (_root_.map_ne_zero _).2 hδ
  have hδψ : (M₀ψ.submatrix r₀ c₀).det ≠ 0 := by
    rw [Claim4.det_diag_conj _ (T.DeltaF_ne_zero Q N)]
    refine mul_ne_zero (mul_ne_zero ?_ ?_) hdetM0 <;>
      exact Finset.prod_ne_zero_iff.2 fun i _ => T.DeltaF_ne_zero Q N _
  have hDunit : IsUnit D0.det := by
    rw [det_diagonal]; exact isUnit_iff_ne_zero.2 (Finset.prod_ne_zero_iff.2 fun v _ => T.DeltaF_ne_zero Q N v)
  have hrkψ : M₀ψ.rank = Fintype.card (Fin ρ) := by
    rw [Matrix.rank_mul_eq_left_of_isUnit_det _ _ hDunit, Matrix.rank_mul_eq_right_of_isUnit_det _ _ hDunit,
      M0F_eq, Claim4.rank_map_field, hρ, Fintype.card_fin]
  have hpairψ := T.hpair_F Q N lj hQ hρ
  obtain ⟨Dψ⟩ := Claim4.kron_exists_adapted M₀ψ Aψ Bψ hMalt (fun j => hDalt j 0) (fun j => hDalt j 1) r₀ c₀
    hδψ hrkψ hpairψ
  have hkr := Claim4.kron_rank_Γ M₀ψ Aψ Bψ hMalt (fun j => hDalt j 0) (fun j => hDalt j 1) r₀ c₀ hδψ hrkψ
    hpairψ Dψ
  have hlow : T.bGen * 2 ^ N ≤ Dψ.Γ.rank := by
    rw [hkr]
    have := Finset.sum_le_sum fun ε (_ : ε ∈ (Finset.univ : Finset (Aux N))) =>
      T.eps_bound Q N lj hQ r₀ c₀ coef p q hp hq hG ε
    rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, Fintype.card_fun, Fintype.card_fin,
      Fintype.card_fin, mul_comm] at this
    exact this
  -- the universal matrix at `ψ`
  have hBψ : (T.univB Q R X0 N).map ψ = M₀ψ := T.psiF_univB Q R X0 N hQ hon ok
  have hDψ : ∀ j k, (T.univD Q R X0 N lj j k).map ψ = D0 * T.DirF Q N lj j k * D0 :=
    T.psiF_univD Q R X0 N lj hQ hon ok
  have hdirψ : (T.univDir Q R X0 N lj).map ψ =
      ∑ j, (Aψ j ⊗ₖ (secP j : Matrix (Aux N) (Aux N) (FF m₁ m₂ m₃ N)) +
        Bψ j ⊗ₖ (secQ j : Matrix (Aux N) (Aux N) (FF m₁ m₂ m₃ N))) := by
    rw [univDir, Claim4.kronDirSum_map]; simp only [hDψ]; rfl
  have hUψ : (T.univU Q R X0 N lj r₀ c₀).map ψ = Claim4.gMat (M₀ψ ⊗ₖ (1 : Matrix (Aux N) (Aux N) (FF m₁ m₂ m₃ N)))
      (Trio.kblock N r₀) (Trio.kblock N c₀) (fun _ : Unit => 1)
      (fun _ => ∑ j, (Aψ j ⊗ₖ (secP j : Matrix (Aux N) (Aux N) (FF m₁ m₂ m₃ N)) +
        Bψ j ⊗ₖ (secQ j : Matrix (Aux N) (Aux N) (FF m₁ m₂ m₃ N))))
      (fun _ => (∑ j, (Aψ j ⊗ₖ (secP j : Matrix (Aux N) (Aux N) (FF m₁ m₂ m₃ N)) +
        Bψ j ⊗ₖ (secQ j : Matrix (Aux N) (Aux N) (FF m₁ m₂ m₃ N))))ᵀ) := by
    rw [univU, Claim4.gMat_map, Claim4.kron_map, Claim4.one_map', hBψ]
    congr 1
    · funext _; simp
    · funext _; exact hdirψ
    · funext _; rw [Matrix.transpose_map, hdirψ]
  have hdetK : ((M₀ψ ⊗ₖ (1 : Matrix (Aux N) (Aux N) (FF m₁ m₂ m₃ N))).submatrix (Trio.kblock N r₀)
      (Trio.kblock N c₀)).det ≠ 0 := by
    rw [Trio.det_kron_one_submatrix]; exact pow_ne_zero _ hδψ
  have hrkK : (M₀ψ ⊗ₖ (1 : Matrix (Aux N) (Aux N) (FF m₁ m₂ m₃ N))).rank = Fintype.card (Fin ρ × Aux N) := by
    rw [rank_kron_one, hrkψ, Fintype.card_prod, mul_comm]
  have hrankψ : T.bGen * 2 ^ N ≤ ((T.univU Q R X0 N lj r₀ c₀).map ψ).rank := by
    rw [hUψ, ← Claim4.Adapted.rank_Γ_eq_gMat Dψ _ _ hdetK hrkK]; exact hlow
  set d := ((T.univB Q R X0 N ⊗ₖ (1 : Matrix (Aux N) (Aux N) (UA Q R X0 N))).submatrix (Trio.kblock N r₀)
    (Trio.kblock N c₀)).det
  have hψd : ψ d ≠ 0 := by
    rw [RingHom.map_det]
    rw [show ψ.mapMatrix ((T.univB Q R X0 N ⊗ₖ (1 : Matrix (Aux N) (Aux N) (UA Q R X0 N))).submatrix
      (Trio.kblock N r₀) (Trio.kblock N c₀)) = (M₀ψ ⊗ₖ (1 : Matrix (Aux N) (Aux N) (FF m₁ m₂ m₃ N))).submatrix
        (Trio.kblock N r₀) (Trio.kblock N c₀) by
      rw [RingHom.mapMatrix_apply, show ((T.univB Q R X0 N ⊗ₖ (1 : Matrix (Aux N) (Aux N) (UA Q R X0 N))).submatrix
        (Trio.kblock N r₀) (Trio.kblock N c₀)).map ψ = ((T.univB Q R X0 N ⊗ₖ
          (1 : Matrix (Aux N) (Aux N) (UA Q R X0 N))).map ψ).submatrix (Trio.kblock N r₀) (Trio.kblock N c₀)
        from rfl, Claim4.kron_map, Claim4.one_map', hBψ]]
    exact hdetK
  have hgen := Claim4.generic_of_spec (T.univU Q R X0 N lj r₀ c₀) d ψ (T.bGen * 2 ^ N) hψd hrankψ
  refine hgen.mono fun c ⟨hdc, hrc⟩ D => ?_
  -- at the point `c`
  have hbase : ((T.univB Q R X0 N ⊗ₖ (1 : Matrix (Aux N) (Aux N) (UA Q R X0 N))).map (specC c)).map φ =
      T.secBase Q N (baseIn Q R X0 c) := by
    rw [Claim4.kron_map, Claim4.one_map', univB_spec, Claim4.kron_map, Claim4.one_map']; rfl
  have hdir : ((T.univDir Q R X0 N lj).map (specC c)).map φ = T.secDir Q N lj (dirIn Q R X0 lj c) := by
    rw [univDir, Claim4.kronDirSum_map, Claim4.kronDirSum_map]
    simp only [univD_spec]
    rfl
  have hUc : ((T.univU Q R X0 N lj r₀ c₀).map (specC c)).map φ = Claim4.gMat (T.secBase Q N (baseIn Q R X0 c))
      (Trio.kblock N r₀) (Trio.kblock N c₀) (fun _ : Unit => 1) (fun _ => T.secDir Q N lj (dirIn Q R X0 lj c))
      (fun _ => (T.secDir Q N lj (dirIn Q R X0 lj c))ᵀ) := by
    rw [univU, Claim4.gMat_map, Claim4.gMat_map, hbase]
    congr 1
    · funext _; simp
    · funext _; exact hdir
    · funext _; rw [Matrix.transpose_map, Matrix.transpose_map, hdir]
  have hdetc : ((T.secBase Q N (baseIn Q R X0 c)).submatrix (Trio.kblock N r₀) (Trio.kblock N c₀)).det ≠ 0 := by
    rw [← hbase]
    rw [show ((((T.univB Q R X0 N ⊗ₖ (1 : Matrix (Aux N) (Aux N) (UA Q R X0 N))).map (specC c)).map φ).submatrix
      (Trio.kblock N r₀) (Trio.kblock N c₀)) = (((T.univB Q R X0 N ⊗ₖ (1 : Matrix (Aux N) (Aux N) (UA Q R X0 N))).submatrix
      (Trio.kblock N r₀) (Trio.kblock N c₀)).map (specC c)).map φ from rfl,
      show ((((T.univB Q R X0 N ⊗ₖ (1 : Matrix (Aux N) (Aux N) (UA Q R X0 N))).submatrix
      (Trio.kblock N r₀) (Trio.kblock N c₀)).map (specC c)).map φ).det =
        φ (((T.univB Q R X0 N ⊗ₖ (1 : Matrix (Aux N) (Aux N) (UA Q R X0 N))).submatrix
      (Trio.kblock N r₀) (Trio.kblock N c₀)).map (specC c)).det from (RingHom.map_det _ _).symm,
      show (((T.univB Q R X0 N ⊗ₖ (1 : Matrix (Aux N) (Aux N) (UA Q R X0 N))).submatrix
      (Trio.kblock N r₀) (Trio.kblock N c₀)).map (specC c)).det = specC c d from (RingHom.map_det _ _).symm]
    exact hdc
  have hrkc : (T.secBase Q N (baseIn Q R X0 c)).rank = Fintype.card (Fin ρ × Aux N) := by
    apply le_antisymm
    · have hsb : T.secBase Q N (baseIn Q R X0 c) =
          ((T.gridMat Q (baseIn Q R X0 c)).map φ) ⊗ₖ (1 : Matrix (Aux N) (Aux N) Trio.RatT) := rfl
      rw [hsb, rank_kron_one, Fintype.card_prod, Fintype.card_fin, mul_comm]
      exact Nat.mul_le_mul_right _ ((T.rank_gridMat_le_gen Q ok _).trans hρ.le)
    · set e := Fintype.equivFin (Fin ρ × Aux N)
      refine Circle.GenRank.le_rank_of_det_submatrix_ne_zero _ (Trio.kblock N r₀ ∘ e.symm)
        (Trio.kblock N c₀ ∘ e.symm) ?_
      rw [← Matrix.submatrix_submatrix, Matrix.det_submatrix_equiv_self]
      exact hdetc
  rw [Claim4.Adapted.rank_Γ_eq_gMat D _ _ hdetc hrkc, ← hUc]
  exact hrc

end Circle
