import P.Claim4.KronRank
import P.Claim4.O2Extra

/-!
# The radical of the Kronecker pencil, slice by slice (for `count`)

`kron_form_blocks`: the block-diagonal form of `𝓚ᵀ (𝓜 𝓖 𝓜) 𝓚` (the identity inside `kron_rank_Γ`, here as a
statement); **`kron_rad_blocks`**: every vector of the radical space of `M₀ ⊗ I + δ Σ_j (A_j ⊗ P_j + B_j ⊗ Q_j)` has,
for each sign pattern `ε`, its slice `v(·, ε)` in the kernel of `gMat(M₀, σ_ε, A, −B)`.
-/

open Matrix Module Kronecker

set_option linter.unusedSectionVars false

noncomputable section

namespace Claim4

open Circle

variable {K : Type*} [Field K] [CharZero K]

section kron

variable {n k : Type*} [Fintype n] [DecidableEq n] [Fintype k] [DecidableEq k] {N : ℕ}

theorem kron_form_blocks (M₀ : Matrix n n K) (A B : Fin N → Matrix n n K) (hM₀ : M₀ᵀ = -M₀)
    (hA : ∀ j, (A j)ᵀ = -A j) (hB : ∀ j, (B j)ᵀ = -B j) (r c : k → n) (hδ : (M₀.submatrix r c).det ≠ 0)
    (hrk : M₀.rank = Fintype.card k)
    (hpair : ∀ (x y : Fin N × Fin 2) (s : K), (M₀ + s • (dirOf A B x + dirOf A B y)).rank ≤ M₀.rank) :
    (blkK M₀ r c ⊗ₖ (1 : Matrix (Aux N) (Aux N) K))ᵀ *
      ((∑ j, (A j ⊗ₖ (secP j : Matrix (Aux N) (Aux N) K) + B j ⊗ₖ (secQ j : Matrix (Aux N) (Aux N) K))) *
        (((M₀.submatrix r c).det)⁻¹ • blkA M₀ r c) ⊗ₖ (1 : Matrix (Aux N) (Aux N) K) *
        (∑ j, (A j ⊗ₖ (secP j : Matrix (Aux N) (Aux N) K) + B j ⊗ₖ (secQ j : Matrix (Aux N) (Aux N) K)))) *
      (blkK M₀ r c ⊗ₖ (1 : Matrix (Aux N) (Aux N) K)) =
    Matrix.blockDiagonal fun ε => (-(M₀.submatrix r c).det)⁻¹ • gMat M₀ r c (sgnAux ε) A (fun j => -B j) := by
  classical
  set δ := (M₀.submatrix r c).det
  set X := dirOf A B
  set Gi : Matrix n n K := δ⁻¹ • blkA M₀ r c
  set K₀ := blkK M₀ r c
  have hGi : M₀ * Gi * M₀ = M₀ := by
    rw [Matrix.mul_smul, Matrix.smul_mul, mul_blkA_mul hδ hrk, smul_smul, inv_mul_cancel₀ hδ, one_smul]
  have hK : M₀ * K₀ = 0 := mul_blkK hδ hrk
  have hXalt : ∀ x, (X x)ᵀ = -X x := fun x => by
    simp only [X, dirOf]; split_ifs; exacts [hA _, hB _]
  have hrange : ∀ φ : n → K, (∀ v, M₀ *ᵥ v = 0 → φ ⬝ᵥ v = 0) → ∃ w, M₀ *ᵥ w = φ := fun φ hφ => by
    refine ⟨-(δ⁻¹ • ((blkA M₀ r c)ᵀ *ᵥ φ)), ?_⟩
    have := blk_response hδ hrk φ hφ
    rw [hM₀, Matrix.neg_mulVec] at this
    rw [Matrix.mulVec_neg, Matrix.mulVec_smul, ← smul_neg, this, smul_smul, inv_mul_cancel₀ hδ, one_smul]
  have hone : ∀ x (s : K), (M₀ + s • X x).rank ≤ M₀.rank := fun x s => by
    have := hpair x x (s / 2)
    rwa [show (s / 2) • (X x + X x) = s • X x by rw [← two_smul K (X x), smul_smul]; congr 1; field_simp]
      at this
  -- the kernel vectors
  have hKker : ∀ u, M₀ *ᵥ (K₀ *ᵥ u) = 0 := fun u => by rw [Matrix.mulVec_mulVec, hK, Matrix.zero_mulVec]
  -- the two-direction form
  set s : Fin N × Fin 2 → Fin N × Fin 2 → Matrix n n K := fun x y => K₀ᵀ * (X x * Gi * X y) * K₀
  have hanti : ∀ x y, s x y = -s y x := fun x y => by
    refine Matrix.ext fun a b => ?_
    simp only [s, Matrix.neg_apply, conj_entry']
    exact sec_antisymm M₀ (X x) (X y) Gi hM₀ (hXalt x) (hXalt y) hGi hrange (hone x) (hone y) (hpair x y)
      (hKker _) (hKker _)
  -- the big matrices
  set 𝓜 := ∑ x : Fin N × Fin 2, X x ⊗ₖ (auxOp x : Matrix (Aux N) (Aux N) K)
  have hM : (∑ j, (A j ⊗ₖ (secP j : Matrix (Aux N) (Aux N) K) + B j ⊗ₖ (secQ j : Matrix (Aux N) (Aux N) K))) =
      𝓜 := kronDir_eq A B
  set 𝓖 := Gi ⊗ₖ (1 : Matrix (Aux N) (Aux N) K)
  set 𝓚 := K₀ ⊗ₖ (1 : Matrix (Aux N) (Aux N) K)
  have h𝓖 : (M₀ ⊗ₖ (1 : Matrix (Aux N) (Aux N) K)) * 𝓖 * (M₀ ⊗ₖ (1 : Matrix (Aux N) (Aux N) K)) =
      M₀ ⊗ₖ (1 : Matrix (Aux N) (Aux N) K) := by
    simp only [𝓖, ← mul_kronecker_mul, hGi, Matrix.one_mul]
  have h𝓚 : (M₀ ⊗ₖ (1 : Matrix (Aux N) (Aux N) K)) * 𝓚 = 0 := by
    simp only [𝓚, ← mul_kronecker_mul, hK, Matrix.one_mul, zero_kronecker]
  have hspan : ∀ h, (M₀ ⊗ₖ (1 : Matrix (Aux N) (Aux N) K)) *ᵥ h = 0 → ∃ u, 𝓚 *ᵥ u = h := fun h hh => by
    refine ⟨δ⁻¹ • h, ?_⟩
    funext ⟨i, e⟩
    rw [Matrix.mulVec_smul, Pi.smul_apply, kron_one_mulVec,
      blkK_mulVec_of_ker (kron_slice_ker M₀ h hh e), Pi.smul_apply, smul_smul, inv_mul_cancel₀ hδ, one_smul]
  -- expansion
  have hexp : 𝓚ᵀ * (𝓜 * 𝓖 * 𝓜) * 𝓚 =
      ∑ x : Fin N × Fin 2, ∑ y : Fin N × Fin 2, s x y ⊗ₖ (auxOp x * auxOp y : Matrix (Aux N) (Aux N) K) := by
    simp only [𝓚, 𝓜, 𝓖, s, ← kroneckerMap_transpose, Matrix.transpose_one, Matrix.sum_mul, Matrix.mul_sum,
      ← mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one]
    exact Finset.sum_comm
  -- the block diagonal form
  set blk : Aux N → Matrix n n K := fun ε => ∑ j, (sgnAux ε j : K) • s (j, 0) (j, 1)
  have hblk : 𝓚ᵀ * (𝓜 * 𝓖 * 𝓜) * 𝓚 = Matrix.blockDiagonal blk := by
    rw [hexp]
    refine Matrix.ext fun ⟨a, ε⟩ ⟨b, ε'⟩ => ?_
    have h2 : ∀ (x y : Fin N × Fin 2),
        (s x y ⊗ₖ (auxOp x * auxOp y : Matrix (Aux N) (Aux N) K)) (a, ε) (b, ε') +
          (s y x ⊗ₖ (auxOp y * auxOp x : Matrix (Aux N) (Aux N) K)) (a, ε) (b, ε') =
        s x y a b * (auxOp x * auxOp y - auxOp y * auxOp x : Matrix (Aux N) (Aux N) K) ε ε' := by
      intro x y
      rw [kroneckerMap_apply, kroneckerMap_apply, hanti y x, Matrix.neg_apply, Matrix.sub_apply]
      ring
    have h3 : (2 : K) * (∑ x : Fin N × Fin 2, ∑ y : Fin N × Fin 2,
        s x y ⊗ₖ (auxOp x * auxOp y : Matrix (Aux N) (Aux N) K)) (a, ε) (b, ε') =
        ∑ x : Fin N × Fin 2, ∑ y : Fin N × Fin 2,
          s x y a b * (auxOp x * auxOp y - auxOp y * auxOp x : Matrix (Aux N) (Aux N) K) ε ε' := by
      rw [two_mul]
      conv_lhs => arg 2; rw [Matrix.sum_apply]; arg 2; ext x; rw [Matrix.sum_apply]
      conv_lhs => arg 1; rw [Matrix.sum_apply]; arg 2; ext x; rw [Matrix.sum_apply]
      conv_lhs => arg 2; rw [Finset.sum_comm]
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun y _ => h2 x y
    have h4 : ∑ x : Fin N × Fin 2, ∑ y : Fin N × Fin 2,
        s x y a b * (auxOp x * auxOp y - auxOp y * auxOp x : Matrix (Aux N) (Aux N) K) ε ε' =
        (2 : K) * Matrix.blockDiagonal blk (a, ε) (b, ε') := by
      simp only [auxOp_comm]
      have h5 : ∀ (x : Fin N × Fin 2), ∑ y : Fin N × Fin 2, s x y a b *
          (if x.1 = y.1 ∧ x.2 ≠ y.2 then Matrix.diagonal (fun ε : Aux N =>
            (if ε x.1 = x.2 then (1 : K) else 0) - (if ε x.1 = y.2 then 1 else 0)) else 0) ε ε' =
          s x (x.1, 1 - x.2) a b * Matrix.diagonal (fun ε : Aux N =>
            (if ε x.1 = x.2 then (1 : K) else 0) - (if ε x.1 = 1 - x.2 then 1 else 0)) ε ε' := by
        intro x
        rw [Finset.sum_eq_single (x.1, 1 - x.2)]
        · have h0 : ∀ t : Fin 2, t ≠ 1 - t := by decide
          simp [h0 x.2]
        · intro y _ hy
          have : ¬ (x.1 = y.1 ∧ x.2 ≠ y.2) := by
            rintro ⟨h1, h2⟩
            apply hy
            obtain ⟨j, t⟩ := x; obtain ⟨j', t'⟩ := y
            simp only at h1 h2; subst h1
            rcases fin2_cases t' t with h | h
            · exact absurd h.symm h2
            · rw [h]
          simp [this]
        · simp
      rw [Finset.sum_congr rfl fun x _ => h5 x, Fintype.sum_prod_type, Matrix.blockDiagonal_apply]
      simp only [Fin.sum_univ_two, blk, Matrix.diagonal_apply]
      by_cases hε : ε = ε'
      · subst hε
        simp only [if_true, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        have e1 : (1 : Fin 2) - 0 = 1 := rfl
        have e2 : (1 : Fin 2) - 1 = 0 := rfl
        rw [e1, e2, hanti (j, 1) (j, 0), Matrix.neg_apply]
        simp only [sgnAux]
        by_cases hj : ε j = 0
        · simp [hj]; ring
        · have : ε j = 1 := by simpa using (fin2_cases (ε j) 0).resolve_left hj
          simp [hj, this]; ring
      · simp [hε]
    have h6 := h3.trans h4
    exact mul_left_cancel₀ two_ne_zero h6
  rw [hM, hblk]
  congr 1
  funext ε
  have hg : gMat M₀ r c (sgnAux ε) A (fun j => -B j) = (-δ) • blk ε := by
    simp only [gMat, blk, s, X, dirOf, Gi, K₀]
    simp only [Fin.isValue, if_true, one_ne_zero, if_false, Matrix.transpose_neg, hB, neg_neg,
      Matrix.smul_mul, Matrix.mul_smul, Finset.smul_sum, Matrix.mul_sum, Matrix.sum_mul, smul_smul, neg_smul]
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [show -δ * (sgnAux ε j * δ⁻¹) = -sgnAux ε j by field_simp, neg_smul]
  rw [hg, smul_smul, inv_mul_cancel₀ (neg_ne_zero.2 hδ), one_smul]

/-- **the radical of the Kronecker pencil, slice by slice**: a vector of the radical space has every slice in the
kernel of the `gMat` of its sign pattern -/
theorem kron_rad_blocks (M₀ : Matrix n n K) (A B : Fin N → Matrix n n K) (hM₀ : M₀ᵀ = -M₀)
    (hA : ∀ j, (A j)ᵀ = -A j) (hB : ∀ j, (B j)ᵀ = -B j) (r c : k → n) (hδ : (M₀.submatrix r c).det ≠ 0)
    (hrk : M₀.rank = Fintype.card k)
    (hpair : ∀ (x y : Fin N × Fin 2) (s : K), (M₀ + s • (dirOf A B x + dirOf A B y)).rank ≤ M₀.rank)
    (D : Adapted (M₀ ⊗ₖ (1 : Matrix (Aux N) (Aux N) K))
      (∑ j, (A j ⊗ₖ (secP j : Matrix (Aux N) (Aux N) K) + B j ⊗ₖ (secQ j : Matrix (Aux N) (Aux N) K))))
    (v : n × Aux N → K) (hv : v ∈ Circle.radSpace (M₀ ⊗ₖ (1 : Matrix (Aux N) (Aux N) K))
      (∑ j, (A j ⊗ₖ (secP j : Matrix (Aux N) (Aux N) K) + B j ⊗ₖ (secQ j : Matrix (Aux N) (Aux N) K))))
    (ε : Aux N) : gMat M₀ r c (sgnAux ε) A (fun j => -B j) *ᵥ (fun a => v (a, ε)) = 0 := by
  classical
  obtain ⟨h0, W, hW, hZ⟩ := hv
  set δ := (M₀.submatrix r c).det
  set 𝓜 := ∑ j, (A j ⊗ₖ (secP j : Matrix (Aux N) (Aux N) K) + B j ⊗ₖ (secQ j : Matrix (Aux N) (Aux N) K))
  set 𝓝 := M₀ ⊗ₖ (1 : Matrix (Aux N) (Aux N) K)
  set 𝓖 := (δ⁻¹ • blkA M₀ r c) ⊗ₖ (1 : Matrix (Aux N) (Aux N) K)
  set 𝓚 := blkK M₀ r c ⊗ₖ (1 : Matrix (Aux N) (Aux N) K)
  have hGi : M₀ * (δ⁻¹ • blkA M₀ r c) * M₀ = M₀ := by
    rw [Matrix.mul_smul, Matrix.smul_mul, mul_blkA_mul hδ hrk, smul_smul, inv_mul_cancel₀ hδ, one_smul]
  have h𝓖 : 𝓝 * 𝓖 * 𝓝 = 𝓝 := by simp only [𝓝, 𝓖, ← mul_kronecker_mul, hGi, Matrix.one_mul]
  have h𝓚 : 𝓝 * 𝓚 = 0 := by
    simp only [𝓝, 𝓚, ← mul_kronecker_mul, mul_blkK hδ hrk, Matrix.one_mul, zero_kronecker]
  -- `Zᵀ 𝓜 𝓖 𝓜 v = 0` on the kernel
  have hW' : 𝓝 *ᵥ (W - 𝓖 *ᵥ (𝓜 *ᵥ v)) = 0 := by
    rw [Matrix.mulVec_sub, ← hW, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, h𝓖, sub_self]
  have hZ' : ∀ Z, 𝓝 *ᵥ Z = 0 → Z ⬝ᵥ ((𝓜 * 𝓖 * 𝓜) *ᵥ v) = 0 := by
    intro Z hz
    have h1 := hZ Z hz
    have h2 := D.first_order Z _ hz hW'
    rw [Matrix.mulVec_sub, dotProduct_sub, h1, zero_sub, neg_eq_zero] at h2
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]; exact h2
  -- `v = 𝓚 (δ⁻¹ v)`
  have hv𝓚 : 𝓚 *ᵥ (δ⁻¹ • v) = v := by
    funext ⟨i, e⟩
    rw [Matrix.mulVec_smul, Pi.smul_apply, kron_one_mulVec,
      blkK_mulVec_of_ker (kron_slice_ker M₀ v h0 e), Pi.smul_apply, smul_smul, inv_mul_cancel₀ hδ, one_smul]
  have hker : (𝓚ᵀ * (𝓜 * 𝓖 * 𝓜) * 𝓚) *ᵥ (δ⁻¹ • v) = 0 := by
    funext p
    have hz := hZ' (𝓚 *ᵥ Pi.single p 1) (by rw [Matrix.mulVec_mulVec, h𝓚, Matrix.zero_mulVec])
    calc ((𝓚ᵀ * (𝓜 * 𝓖 * 𝓜) * 𝓚) *ᵥ (δ⁻¹ • v)) p
        = Pi.single p 1 ⬝ᵥ ((𝓚ᵀ * (𝓜 * 𝓖 * 𝓜) * 𝓚) *ᵥ (δ⁻¹ • v)) := by
          rw [single_dotProduct, one_mul]
      _ = (𝓚 *ᵥ Pi.single p 1) ⬝ᵥ ((𝓜 * 𝓖 * 𝓜) *ᵥ (𝓚 *ᵥ (δ⁻¹ • v))) := by
          rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
      _ = 0 := by rw [hv𝓚]; exact hz
  rw [kron_form_blocks M₀ A B hM₀ hA hB r c hδ hrk hpair] at hker
  have := congrFun hker
  funext a
  have h1 := this (a, ε)
  rw [blockDiagonal_mulVec_apply, Pi.zero_apply] at h1
  simp only [Matrix.smul_mulVec, Pi.smul_apply, smul_eq_mul] at h1
  have h2 : (gMat M₀ r c (sgnAux ε) A (fun j => -B j) *ᵥ fun i => (δ⁻¹ • v) (i, ε)) a = 0 := by
    rcases mul_eq_zero.1 h1 with h | h
    · exact absurd h (inv_ne_zero (neg_ne_zero.2 hδ))
    · exact h
  rw [show (fun i => (δ⁻¹ • v) (i, ε)) = δ⁻¹ • fun i => v (i, ε) from rfl, Matrix.mulVec_smul, Pi.smul_apply,
    smul_eq_mul] at h2
  rw [Pi.zero_apply]
  exact (mul_eq_zero.1 h2).resolve_left (inv_ne_zero hδ)

end kron

end Claim4
