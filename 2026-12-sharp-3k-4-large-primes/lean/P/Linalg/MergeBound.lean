import P.Linalg.TensorFacts
import P.Linalg.Minors
import Mathlib.Data.Matrix.Block

/-!
# Linalg/MergeBound — the merge inequality of the matroid component lemma (B2.13)

gradientoverlap.md l.300–312: "If `j` components join, the new square is the sum of a nonzero matrix
in each of the `j` old square spans. … On the external sum the block diagonal matrix of the `j`
contributions has rank at least `j`, whereas the matrix after projecting both factors has rank one.
Projection on each factor costs at most `b` in rank, so `2b ≥ j − 1`."

Formal version (`merge_bound`): `q_k ∈ span {x ⊗ x : x ∈ A_k}` nonzero (`k ∈ κ`), `Σ q_k = a ⊗ a`.
Then `|κ| + 2 dim (Σ_k span A_k) ≤ 2 Σ_k dim span A_k + 1`, and `a ∈ Σ_k span A_k` (`merge_mem`).
Tensors are functions on `Fin n × Fin n`, as in `TensorSquareRankStmt`.
-/

open Matrix Module

noncomputable section

namespace Circle

namespace Merge

variable {F : Type*} [Field F] {n : ℕ}

/-- the tensor square `x ⊗ x` -/
def sqv (x : Fin n → F) : Fin n × Fin n → F := fun ij => x ij.1 * x ij.2

/-- matrix view of a tensor -/
def toMat (q : Fin n × Fin n → F) : Matrix (Fin n) (Fin n) F := Matrix.of fun i j => q (i, j)

/-- contraction of a tensor with a vector, as a linear map in the tensor -/
def contrL (x : Fin n → F) : (Fin n × Fin n → F) →ₗ[F] (Fin n → F) where
  toFun q := toMat q *ᵥ x
  map_add' q q' := by ext i; simp [toMat, mulVec, dotProduct, add_mul, Finset.sum_add_distrib]
  map_smul' c q := by ext i; simp [toMat, mulVec, dotProduct, Finset.mul_sum, mul_assoc]

theorem contr_mem (A : Set (Fin n → F)) {q : Fin n × Fin n → F} (hq : q ∈ Submodule.span F (sqv '' A))
    (x : Fin n → F) : toMat q *ᵥ x ∈ Submodule.span F A := by
  have : Submodule.span F (sqv '' A) ≤ (Submodule.span F A).comap (contrL x) := by
    rw [Submodule.span_le]
    rintro _ ⟨a, ha, rfl⟩
    have h : contrL x (sqv a) = (∑ j, a j * x j) • a := by
      ext i; simp [contrL, toMat, sqv, mulVec, dotProduct, Finset.mul_sum, mul_comm,
        mul_left_comm]
    show contrL x (sqv a) ∈ Submodule.span F A
    rw [h]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ha)
  exact this hq

/-- the antisymmetric part of a tensor, as a linear map -/
def asymL : (Fin n × Fin n → F) →ₗ[F] (Fin n × Fin n → F) where
  toFun q := fun ij => q (ij.2, ij.1) - q ij
  map_add' q q' := by ext ij; simp; ring
  map_smul' c q := by ext ij; simp; ring

theorem symm_of_mem (A : Set (Fin n → F)) {q : Fin n × Fin n → F}
    (hq : q ∈ Submodule.span F (sqv '' A)) : (toMat q)ᵀ = toMat q := by
  have : Submodule.span F (sqv '' A) ≤ LinearMap.ker asymL := by
    rw [Submodule.span_le]
    rintro _ ⟨a, ha, rfl⟩
    show asymL (sqv a) = 0
    ext ij; simp [asymL, sqv, mul_comm]
  have h0 : asymL q = 0 := this hq
  ext i j
  have := congrFun h0 (j, i)
  simp only [asymL, LinearMap.coe_mk, AddHom.coe_mk, Pi.zero_apply, sub_eq_zero] at this
  simp [toMat, this]

theorem finrank_iSup_le_sum {V : Type*} [AddCommGroup V] [Module F V] [FiniteDimensional F V]
    {κ : Type*} [Fintype κ] (p : κ → Submodule F V) :
    finrank F (⨆ k, p k : Submodule F V) ≤ ∑ k, finrank F (p k) := by
  classical
  rw [← Finset.sup_univ_eq_iSup]
  induction (Finset.univ : Finset κ) using Finset.induction_on with
  | empty => simp
  | insert k s hk ih =>
    rw [Finset.sup_insert, Finset.sum_insert hk]
    exact (Submodule.finrank_add_le_finrank_add_finrank _ _).trans (Nat.add_le_add_left ih _)

/-- rank loss under a left factor, controlled by the kernel on a subspace containing the range -/
theorem rank_mul_ge {p m k : Type*} [Fintype p] [Fintype m] [Fintype k] [DecidableEq p]
    (σ : Matrix m p F) (Y : Matrix p k F) (W : Submodule F (p → F))
    (hY : LinearMap.range Y.mulVecLin ≤ W) :
    Y.rank ≤ (σ * Y).rank + finrank F (W ⊓ LinearMap.ker σ.mulVecLin : Submodule F (p → F)) := by
  have h := finrank_map_add_inf_ker σ.mulVecLin (LinearMap.range Y.mulVecLin)
  rw [← LinearMap.range_comp, ← mulVecLin_mul, finrank_range_mulVecLin,
    finrank_range_mulVecLin] at h
  have := Submodule.finrank_mono (inf_le_inf_right (LinearMap.ker σ.mulVecLin) hY)
  omega

variable {κ : Type*} [Fintype κ] [DecidableEq κ]

/-- the embedding of block `k` -/
def blockEmb (k : κ) : (Fin n → F) →ₗ[F] (Fin n × κ → F) where
  toFun v := fun p => if p.2 = k then v p.1 else 0
  map_add' v w := by ext p; by_cases h : p.2 = k <;> simp [h]
  map_smul' c v := by ext p; by_cases h : p.2 = k <;> simp [h]

/-- the sum map `⊕_k Fⁿ → Fⁿ` -/
def sumMat : Matrix (Fin n) (Fin n × κ) F := Matrix.of fun i p => if p.1 = i then 1 else 0

theorem sumMat_blockEmb (k : κ) (v : Fin n → F) : (sumMat : Matrix (Fin n) (Fin n × κ) F) *ᵥ
    blockEmb k v = v := by
  ext i
  simp only [sumMat, blockEmb, mulVec, dotProduct, of_apply, LinearMap.coe_mk, AddHom.coe_mk,
    Fintype.sum_prod_type, ite_mul, one_mul, zero_mul]
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hj; simp [hj]
  · simp

theorem merge_bound (A : κ → Set (Fin n → F)) (q : κ → Fin n × Fin n → F)
    (hq : ∀ k, q k ∈ Submodule.span F (sqv '' A k)) (hq0 : ∀ k, q k ≠ 0)
    (a : Fin n → F) (ha : ∑ k, q k = sqv a) :
    Fintype.card κ + 2 * finrank F (⨆ k, Submodule.span F (A k) : Submodule F (Fin n → F)) ≤
      2 * ∑ k, finrank F (Submodule.span F (A k)) + 1 := by
  set V : κ → Submodule F (Fin n → F) := fun k => Submodule.span F (A k)
  set M : Matrix (Fin n × κ) (Fin n × κ) F := blockDiagonal fun k => toMat (q k)
  set σ : Matrix (Fin n) (Fin n × κ) F := sumMat
  have hMM : σ * M * σᵀ = vecMulVec a a := by
    ext i j
    have := congrFun ha (i, j)
    simp only [Finset.sum_apply, sqv] at this
    rw [vecMulVec_apply, ← this]
    simp only [σ, M, sumMat, Matrix.mul_apply, of_apply, transpose_apply, blockDiagonal_apply,
      toMat, Fintype.sum_prod_type, ite_mul, one_mul, zero_mul, mul_ite, mul_one, mul_zero]
    simp [Finset.sum_ite_eq']
  have hrankM : Fintype.card κ ≤ M.rank := by
    have hex : ∀ k, ∃ ij : Fin n × Fin n, q k ij ≠ 0 := fun k => by
      by_contra h; push Not at h; exact hq0 k (funext h)
    choose ij hij using hex
    have hsub : M.submatrix (fun k => ((ij k).1, k)) (fun k => ((ij k).2, k)) =
        diagonal fun k => q k (ij k) := by
      ext k k'
      by_cases h : k = k'
      · subst h; simp [M, blockDiagonal_apply_eq, toMat]
      · simp [M, blockDiagonal_apply_ne _ _ _ h, h]
    have hdet : (M.submatrix (fun k => ((ij k).1, k)) (fun k => ((ij k).2, k))).det ≠ 0 := by
      rw [hsub, det_diagonal]
      exact Finset.prod_ne_zero_iff.2 fun k _ => hij k
    have := rank_submatrix_le M (fun k => ((ij k).1, k)) (fun k => ((ij k).2, k))
    rw [rank_of_det_ne_zero hdet] at this
    exact this
  set W : Submodule F (Fin n × κ → F) := ⨆ k, (V k).map (blockEmb k)
  have hMW : LinearMap.range M.mulVecLin ≤ W := by
    rintro _ ⟨w, rfl⟩
    have : M *ᵥ w = ∑ k, blockEmb k (toMat (q k) *ᵥ fun i => w (i, k)) := by
      ext ⟨i, k⟩
      simp only [M, mulVec, dotProduct, blockDiagonal_apply, Fintype.sum_prod_type, Finset.sum_apply,
        blockEmb, LinearMap.coe_mk, AddHom.coe_mk, toMat, of_apply, ite_mul, zero_mul]
      simp [Finset.sum_ite_eq]
    rw [mulVecLin_apply, this]
    exact Submodule.sum_mem _ fun k _ => (le_iSup (fun k => (V k).map (blockEmb k)) k)
      (Submodule.mem_map_of_mem (contr_mem _ (hq k) _))
  have hMt : Mᵀ = M := by
    rw [blockDiagonal_transpose]
    congr 1
    funext k
    exact symm_of_mem _ (hq k)
  have h1 := rank_mul_ge σ M W hMW
  have hY : LinearMap.range (M * σᵀ).mulVecLin ≤ W := by
    rw [mulVecLin_mul]
    exact (LinearMap.range_comp_le_range _ _).trans hMW
  have h2 := rank_mul_ge σ (M * σᵀ) W hY
  rw [← Matrix.mul_assoc, hMM] at h2
  have h3 : (M * σᵀ).rank = (σ * M).rank := by
    rw [← rank_transpose, transpose_mul, transpose_transpose, hMt]
  have h4 : (vecMulVec a a).rank ≤ 1 := rank_vecMulVec_le a a
  have hb : finrank F (W ⊓ LinearMap.ker σ.mulVecLin : Submodule F _) +
      finrank F (⨆ k, V k : Submodule F (Fin n → F)) ≤ ∑ k, finrank F (V k) := by
    have h5 := finrank_map_add_inf_ker σ.mulVecLin W
    have hmap : W.map σ.mulVecLin = ⨆ k, V k := by
      rw [Submodule.map_iSup]
      congr 1
      funext k
      rw [← Submodule.map_comp]
      have : σ.mulVecLin.comp (blockEmb k) = LinearMap.id := by
        exact LinearMap.ext fun v => sumMat_blockEmb k v
      rw [this, Submodule.map_id]
    have hW : finrank F W ≤ ∑ k, finrank F (V k) :=
      (finrank_iSup_le_sum _).trans (Finset.sum_le_sum fun k _ => Submodule.finrank_map_le _ _)
    rw [hmap] at h5
    omega
  show Fintype.card κ + 2 * finrank F (⨆ k, V k : Submodule F (Fin n → F)) ≤
    2 * ∑ k, finrank F (V k) + 1
  omega

omit [DecidableEq κ] in
theorem merge_mem (A : κ → Set (Fin n → F)) (q : κ → Fin n × Fin n → F)
    (hq : ∀ k, q k ∈ Submodule.span F (sqv '' A k)) (a : Fin n → F) (ha0 : a ≠ 0)
    (ha : ∑ k, q k = sqv a) :
    a ∈ (⨆ k, Submodule.span F (A k) : Submodule F (Fin n → F)) := by
  obtain ⟨j, hj⟩ : ∃ j, a j ≠ 0 := by
    by_contra h; push Not at h; exact ha0 (funext h)
  have h1 : contrL (Pi.single j 1) (sqv a) = a j • a := by
    ext i; simp [contrL, toMat, sqv, mulVec_single, Function.swap, mul_comm]
  have h2 : contrL (Pi.single j 1) (sqv a) ∈
      (⨆ k, Submodule.span F (A k) : Submodule F (Fin n → F)) := by
    rw [← ha, map_sum]
    exact Submodule.sum_mem _ fun k _ =>
      (le_iSup (fun k => Submodule.span F (A k)) k) (contr_mem _ (hq k) _)
  rw [h1] at h2
  have := Submodule.smul_mem _ (a j)⁻¹ h2
  rwa [smul_smul, inv_mul_cancel₀ hj, one_smul] at this

end Merge

end Circle
