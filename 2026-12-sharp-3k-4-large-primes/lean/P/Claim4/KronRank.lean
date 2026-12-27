import P.Claim4.KronGamma
import P.Claim4.KronFirst

/-!
# `Γ` of the Kronecker pencil, the main formula (`kron_rank_Γ`)

See KronGamma.lean for the statement and the plan of the proof.
-/

open Matrix Module Kronecker

set_option linter.unusedSectionVars false

noncomputable section

namespace Claim4

open Circle

variable {K : Type*} [Field K] [CharZero K]

section kron

variable {n k : Type*} [Fintype n] [DecidableEq n] [Fintype k] [DecidableEq k] {N : ℕ}

theorem sum_kron {o p q : Type*} {ι' : Type*} (s : Finset ι') (f : ι' → Matrix n o K) (B : Matrix p q K) :
    (∑ i ∈ s, f i) ⊗ₖ B = ∑ i ∈ s, f i ⊗ₖ B := by
  ext a b; simp [kroneckerMap_apply, Matrix.sum_apply, Finset.sum_mul]

theorem kron_sum {o p q : Type*} {ι' : Type*} (s : Finset ι') (A : Matrix n o K) (f : ι' → Matrix p q K) :
    A ⊗ₖ (∑ i ∈ s, f i) = ∑ i ∈ s, A ⊗ₖ f i := by
  ext a b; simp [kroneckerMap_apply, Matrix.sum_apply, Finset.mul_sum]

/-- the directions indexed by `(pair, side)` -/
def dirOf (A B : Fin N → Matrix n n K) (x : Fin N × Fin 2) : Matrix n n K :=
  if x.2 = 0 then A x.1 else B x.1

theorem kronDir_eq (A B : Fin N → Matrix n n K) :
    (∑ j, (A j ⊗ₖ (secP j : Matrix (Aux N) (Aux N) K) + B j ⊗ₖ (secQ j : Matrix (Aux N) (Aux N) K))) =
      ∑ x : Fin N × Fin 2, dirOf A B x ⊗ₖ (auxOp x : Matrix (Aux N) (Aux N) K) := by
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Fin.sum_univ_two]
  simp [dirOf, auxOp]

/-- the sign `σ_ε j` of `[P_j, Q_j]` on `e_ε` -/
def sgnAux (ε : Aux N) (j : Fin N) : K := if ε j = 0 then 1 else -1

/-- **`rank Γ` of the Kronecker pencil is the sum over the sign patterns** -/
theorem kron_rank_Γ (M₀ : Matrix n n K) (A B : Fin N → Matrix n n K) (hM₀ : M₀ᵀ = -M₀)
    (hA : ∀ j, (A j)ᵀ = -A j) (hB : ∀ j, (B j)ᵀ = -B j) (r c : k → n) (hδ : (M₀.submatrix r c).det ≠ 0)
    (hrk : M₀.rank = Fintype.card k)
    (hpair : ∀ (x y : Fin N × Fin 2) (s : K), (M₀ + s • (dirOf A B x + dirOf A B y)).rank ≤ M₀.rank)
    (D : Adapted (M₀ ⊗ₖ (1 : Matrix (Aux N) (Aux N) K))
      (∑ j, (A j ⊗ₖ (secP j : Matrix (Aux N) (Aux N) K) + B j ⊗ₖ (secQ j : Matrix (Aux N) (Aux N) K)))) :
    D.Γ.rank = ∑ ε : Aux N, (gMat M₀ r c (sgnAux ε) A (fun j => -B j)).rank := by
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
  have h1 : D.Γ.rank = (𝓚ᵀ * (𝓜 * 𝓖 * 𝓜) * 𝓚).rank := by
    rw [← D.rank_Γ_eq_form 𝓖 h𝓖 𝓚 h𝓚 hspan, hM]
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
  -- ranks
  rw [h1, hblk, rank_blockDiagonal]
  refine Finset.sum_congr rfl fun ε _ => ?_
  have hg : gMat M₀ r c (sgnAux ε) A (fun j => -B j) = (-δ) • blk ε := by
    simp only [gMat, blk, s, X, dirOf, Gi, K₀]
    simp only [Fin.isValue, if_true, one_ne_zero, if_false, Matrix.transpose_neg, hB, neg_neg,
      Matrix.smul_mul, Matrix.mul_smul, Finset.smul_sum, Matrix.mul_sum, Matrix.sum_mul, smul_smul, neg_smul]
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [show -δ * (sgnAux ε j * δ⁻¹) = -sgnAux ε j by field_simp, neg_smul]
  rw [hg, rank_smul_of_isUnit (isUnit_iff_ne_zero.2 (neg_ne_zero.2 hδ))]

end kron

end Claim4
