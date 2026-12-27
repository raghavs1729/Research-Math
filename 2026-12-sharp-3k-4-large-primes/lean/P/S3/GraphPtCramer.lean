import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.ToLin

/-!
# S3/GraphPtCramer — Cramer kernel vectors of a matrix with a nonsingular block of full rank size

For `M : Matrix ι ι F`, rows `e : κ → ι`, columns `f : κ → ι`, `A = M.submatrix e f`:
`kap M e f c = det A • c − ext_f (adj A · (M c)∘e)`. The rows `e` of `M` kill `kap M e f c` identically; if
`rank M = |κ|` and `det A ≠ 0` then `M (kap M e f c) = 0`; on the kernel `kap M e f w = det A • w`.
-/

open Matrix

noncomputable section

namespace S3.GPt

variable {ι κ F : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] [Field F]

/-- extension of a vector indexed by `κ` along `f : κ → ι` -/
def extV (f : κ → ι) (u : κ → F) : ι → F := fun a => ∑ k, if f k = a then u k else 0

/-- the Cramer kernel vector -/
def kap (M : Matrix ι ι F) (e f : κ → ι) (c : ι → F) : ι → F :=
  (M.submatrix e f).det • c - extV f ((M.submatrix e f).adjugate *ᵥ fun k => (M *ᵥ c) (e k))

omit [Fintype ι] [DecidableEq κ] in
theorem extV_zero (f : κ → ι) : extV f (0 : κ → F) = 0 := by
  funext a; simp [extV]

omit [DecidableEq κ] in
theorem mulVec_extV {μ : Type*} (N : Matrix μ ι F) (f : κ → ι) (u : κ → F) :
    N *ᵥ extV f u = (N.submatrix id f) *ᵥ u := by
  funext k
  simp only [mulVec, dotProduct, extV, Finset.mul_sum, submatrix_apply, id]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp

theorem kap_of_ker (M : Matrix ι ι F) (e f : κ → ι) {w : ι → F} (hw : M *ᵥ w = 0) :
    kap M e f w = (M.submatrix e f).det • w := by
  have h0 : (fun k => (M *ᵥ w) (e k)) = (0 : κ → F) := by
    funext k; simp [hw]
  unfold kap
  rw [h0, mulVec_zero, extV_zero, sub_zero]

theorem submatrix_mulVec_kap (M : Matrix ι ι F) (e f : κ → ι) (c : ι → F) :
    (M.submatrix e id) *ᵥ kap M e f c = 0 := by
  have hc : (fun k => (M *ᵥ c) (e k)) = (M.submatrix e id) *ᵥ c := by
    funext k; simp [mulVec, dotProduct]
  unfold kap
  rw [mulVec_sub, mulVec_smul, mulVec_extV, hc]
  have hs : (M.submatrix e id).submatrix id f = M.submatrix e f := by
    ext i j; simp
  rw [hs, mulVec_mulVec, mul_adjugate, smul_mulVec, one_mulVec, sub_self]

theorem mulVec_kap (M : Matrix ι ι F) (e f : κ → ι) (hr : M.rank = Fintype.card κ)
    (hd : (M.submatrix e f).det ≠ 0) (c : ι → F) : M *ᵥ kap M e f c = 0 := by
  set N : Matrix κ ι F := M.submatrix e id with hN
  have hNr : N.rank = M.rank := by
    apply le_antisymm
    · rw [hr]; exact rank_le_card_height N
    · have h1 : (N.submatrix id f).rank ≤ N.rank := rank_submatrix_le N id f
      have hs : N.submatrix id f = M.submatrix e f := by
        ext i j; simp [hN]
      rw [hs, rank_of_isUnit _ (by simpa [isUnit_iff_isUnit_det] using hd)] at h1
      rw [hr]; exact h1
  have hle : LinearMap.ker M.mulVecLin ≤ LinearMap.ker N.mulVecLin := by
    intro x hx
    rw [LinearMap.mem_ker, mulVecLin_apply] at hx ⊢
    funext k
    have := congrFun hx (e k)
    simpa [hN, mulVec, dotProduct] using this
  have h1 := LinearMap.finrank_range_add_finrank_ker M.mulVecLin
  have h2 := LinearMap.finrank_range_add_finrank_ker N.mulVecLin
  rw [finrank_range_mulVecLin] at h1 h2
  have heq : LinearMap.ker M.mulVecLin = LinearMap.ker N.mulVecLin :=
    Submodule.eq_of_le_of_finrank_eq hle (by omega)
  have hk : kap M e f c ∈ LinearMap.ker N.mulVecLin := by
    rw [LinearMap.mem_ker, mulVecLin_apply]
    exact submatrix_mulVec_kap M e f c
  rw [← heq, LinearMap.mem_ker, mulVecLin_apply] at hk
  exact hk

theorem exists_rows_linearIndependent {μ ν : Type*} [Fintype μ] [Fintype ν]
    (N : Matrix μ ν F) (r : ℕ) (hr : N.rank = r) :
    ∃ e : Fin r → μ, LinearIndependent F (fun i => N (e i)) := by
  subst hr
  rw [← finrank_span_range_row]
  obtain ⟨g, hg, -, hli⟩ := Submodule.exists_fun_fin_finrank_span_eq F (Set.range N.row)
  choose e he using hg
  refine ⟨e, ?_⟩
  have : (fun i => N (e i)) = g := by
    funext i; exact he i
  rw [this]; exact hli

theorem exists_block_det_ne_zero (M : Matrix ι ι F) :
    ∃ e f : Fin M.rank → ι, (M.submatrix e f).det ≠ 0 := by
  obtain ⟨e, he⟩ := exists_rows_linearIndependent M M.rank rfl
  have h1 : (M.submatrix e id).rank = M.rank := by
    have := LinearIndependent.rank_matrix (M := M.submatrix e id) he
    simpa using this
  obtain ⟨f, hf⟩ := exists_rows_linearIndependent (M.submatrix e id)ᵀ M.rank
    (by rw [rank_transpose, h1])
  refine ⟨e, f, ?_⟩
  have hu : IsUnit (M.submatrix e f)ᵀ := by
    rw [← linearIndependent_row_iff_isUnit]
    exact hf
  have := (isUnit_iff_isUnit_det _).1 hu
  rw [det_transpose] at this
  exact this.ne_zero

end S3.GPt
