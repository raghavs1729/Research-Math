import P.S3.Schur
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Analysis.Complex.Basic

/-!
# Schur residual along a principal block (B3.1, focallocus.md l.33–37)

For a square matrix `N` on a finite type `κ` and a set `J` of indices, `schurRes J N` is the Schur
complement `D − C A⁻¹ B` of the principal block `A = N[J,J]`, indexed by the complement of `J`.

* `rank_eq_card_add_rank_schurRes`: `rank N = |J| + rank (schurRes J N)` when `A` is invertible;
* `schurRes_skew`, `schurRes_add_out`: skewness is inherited; a perturbation supported off `J` passes
  through unchanged;
* `schurRes_eq_zero_of_rank`: if a principal submatrix containing `J` has rank `≤ |J|`, the residual
  vanishes on the corresponding pairs (bordered determinants);
* `schurRes_mulVec_eq_zero_iff`: the kernel of the residual is the projection of the kernel of `N`;
* `contDiffAt_det'`, `contDiffAt_schurRes`: entries depend smoothly on the entries of `N`.
-/

open Matrix

noncomputable section

namespace S3

section Alg

variable {K : Type*} [Field K] {κ : Type*} [Fintype κ] [DecidableEq κ] (J : Finset κ)

set_option linter.unusedSectionVars false

/-- the principal block on `J` -/
def blkA (N : Matrix κ κ K) : Matrix J J K := N.submatrix Subtype.val Subtype.val

/-- the Schur residual on the complement of `J` -/
def schurRes (N : Matrix κ κ K) : Matrix {a // a ∉ J} {a // a ∉ J} K :=
  N.submatrix Subtype.val Subtype.val -
    (N.submatrix Subtype.val Subtype.val : Matrix {a // a ∉ J} J K) * (blkA J N)⁻¹ *
      (N.submatrix Subtype.val Subtype.val : Matrix J {a // a ∉ J} K)

theorem submatrix_sumCompl (N : Matrix κ κ K) :
    N.submatrix (Equiv.sumCompl (· ∈ J)) (Equiv.sumCompl (· ∈ J)) =
      fromBlocks (blkA J N) (N.submatrix Subtype.val Subtype.val : Matrix J {a // a ∉ J} K)
        (N.submatrix Subtype.val Subtype.val : Matrix {a // a ∉ J} J K)
        (N.submatrix Subtype.val Subtype.val) := by
  ext (a | a) (b | b) <;> rfl

theorem rank_eq_card_add_rank_schurRes (N : Matrix κ κ K) (hA : IsUnit (blkA J N).det) :
    N.rank = J.card + (schurRes J N).rank := by
  have h := rank_fromBlocks_schur (blkA J N)
    (N.submatrix Subtype.val Subtype.val : Matrix J {a // a ∉ J} K)
    (N.submatrix Subtype.val Subtype.val : Matrix {a // a ∉ J} J K)
    (N.submatrix Subtype.val Subtype.val) hA
  rw [← submatrix_sumCompl, rank_submatrix, Fintype.card_coe] at h
  exact h

theorem schurRes_apply (N : Matrix κ κ K) (a b : {a // a ∉ J}) :
    schurRes J N a b = N a b - ∑ i : J, ∑ j : J, N a i * (blkA J N)⁻¹ i j * N j b := by
  rw [schurRes, Matrix.sub_apply]
  simp only [Matrix.mul_apply, submatrix_apply, Finset.sum_mul]
  rw [Finset.sum_comm]

theorem inv_neg' {ι : Type*} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι K) : (-A)⁻¹ = -A⁻¹ := by
  by_cases h : IsUnit A.det
  · refine inv_eq_left_inv ?_
    rw [neg_mul_neg, nonsing_inv_mul _ h]
  · have h' : ¬ IsUnit (-A).det := by
      rw [det_neg]
      intro hu
      exact h ((IsUnit.mul_iff.mp hu).2)
    rw [nonsing_inv_apply_not_isUnit _ h, nonsing_inv_apply_not_isUnit _ h', neg_zero]

theorem schurRes_skew (N : Matrix κ κ K) (hN : ∀ a b, N b a = -N a b) (a b : {a // a ∉ J}) :
    schurRes J N b a = -schurRes J N a b := by
  have hAt : (blkA J N)ᵀ = -blkA J N := by ext i j; exact hN i.1 j.1
  have hinv : ∀ i j : J, (blkA J N)⁻¹ j i = -(blkA J N)⁻¹ i j := by
    intro i j
    have : ((blkA J N)⁻¹)ᵀ = -(blkA J N)⁻¹ := by
      rw [transpose_nonsing_inv, hAt, inv_neg']
    exact congrFun (congrFun this i) j
  rw [schurRes_apply, schurRes_apply, hN b.1 a.1, Finset.sum_comm]
  simp only [sub_eq_add_neg, neg_add_rev, neg_neg]
  rw [add_comm]
  congr 1
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [hN j.1 b.1, hN a.1 i.1, hinv]
  ring

theorem blkA_add_out (N Δ : Matrix κ κ K) (hΔ : ∀ a b, a ∈ J ∨ b ∈ J → Δ a b = 0) :
    blkA J (N + Δ) = blkA J N := by
  ext i j; simp [blkA, hΔ i.1 j.1 (Or.inl i.2)]

theorem schurRes_add_out (N Δ : Matrix κ κ K) (hΔ : ∀ a b, a ∈ J ∨ b ∈ J → Δ a b = 0) :
    schurRes J (N + Δ) = schurRes J N + Δ.submatrix Subtype.val Subtype.val := by
  ext a b
  rw [Matrix.add_apply, schurRes_apply, schurRes_apply, blkA_add_out J N Δ hΔ]
  simp only [Matrix.add_apply, submatrix_apply]
  have e : ∀ i j : J, (N a i + Δ a i) * (blkA J N)⁻¹ i j * (N j b + Δ j b) =
      N a i * (blkA J N)⁻¹ i j * N j b := by
    intro i j
    rw [hΔ a.1 i.1 (Or.inr i.2), hΔ j.1 b.1 (Or.inl j.2), add_zero, add_zero]
  simp only [e]
  ring

/-- bordered determinants: a principal block of rank `≤ |J|` containing `J` kills the residual -/
theorem schurRes_eq_zero_of_rank (N : Matrix κ κ K) (hA : IsUnit (blkA J N).det) (P : κ → Prop)
    [DecidablePred P] (hJ : ∀ a ∈ J, P a)
    (hrank : (N.submatrix (Subtype.val : {a // P a} → κ) (Subtype.val : {a // P a} → κ)).rank ≤ J.card)
    (a b : {a // a ∉ J}) (ha : P a.1) (hb : P b.1) : schurRes J N a b = 0 := by
  let _ := invertibleOfIsUnitDet _ hA
  set Mb : Matrix (J ⊕ Unit) (J ⊕ Unit) K :=
    N.submatrix (Sum.elim Subtype.val fun _ => a.1) (Sum.elim Subtype.val fun _ => b.1)
  have hMb : Mb = fromBlocks (blkA J N) (Matrix.of fun i (_ : Unit) => N i b)
      (Matrix.of fun (_ : Unit) j => N a j) (Matrix.of fun (_ : Unit) (_ : Unit) => N a b) := by
    ext (i | i) (j | j) <;> rfl
  have hdet : Mb.det = (blkA J N).det * schurRes J N a b := by
    rw [hMb, det_fromBlocks₁₁, invOf_eq_nonsing_inv, Matrix.det_unique (n := Unit)]
    congr 1
  -- `Mb` is a submatrix of the `P`-block
  have hsub : Mb = (N.submatrix (Subtype.val : {a // P a} → κ) (Subtype.val : {a // P a} → κ)).submatrix
      (Sum.elim (fun i => ⟨i.1, hJ i.1 i.2⟩) fun _ => ⟨a.1, ha⟩)
      (Sum.elim (fun i => ⟨i.1, hJ i.1 i.2⟩) fun _ => ⟨b.1, hb⟩) := by
    ext (i | i) (j | j) <;> rfl
  have hle : Mb.rank ≤ J.card := by
    rw [hsub]; exact (rank_submatrix_le _ _ _).trans hrank
  have h0 : Mb.det = 0 := by
    by_contra h
    have := rank_of_det_ne_zero h
    rw [Fintype.card_sum, Fintype.card_coe, Fintype.card_unit] at this
    omega
  rw [h0] at hdet
  exact (mul_eq_zero.mp hdet.symm).resolve_left hA.ne_zero

/-- the kernel of the residual is the projection of the kernel of `N` -/
theorem schurRes_mulVec_eq_zero_iff (N : Matrix κ κ K) (hA : IsUnit (blkA J N).det)
    (z : {a // a ∉ J} → K) :
    schurRes J N *ᵥ z = 0 ↔ ∃ x : κ → K, N *ᵥ x = 0 ∧ ∀ a : {a // a ∉ J}, x a = z a := by
  rw [schurRes, mem_ker_schur_iff _ _ _ _ hA, ← submatrix_sumCompl]
  set e := Equiv.sumCompl (fun a : κ => a ∈ J)
  constructor
  · rintro ⟨y, hy⟩
    refine ⟨Sum.elim y z ∘ e.symm, ?_, fun a => ?_⟩
    · have : N.submatrix e e *ᵥ Sum.elim y z = (N *ᵥ (Sum.elim y z ∘ e.symm)) ∘ e := by
        rw [submatrix_mulVec_equiv]
      rw [this] at hy
      funext c
      have := congrFun hy (e.symm c)
      simpa using this
    · simp [e, Equiv.sumCompl_symm_apply_of_neg a.2]
  · rintro ⟨x, hx, hxz⟩
    refine ⟨fun i => x i, ?_⟩
    have hxe : Sum.elim (fun i : J => x i) z = x ∘ e := by
      funext c; rcases c with c | c
      · rfl
      · simp [e, hxz]
    rw [hxe, submatrix_mulVec_equiv]
    funext c; simp [Function.comp_def, hx]

end Alg

section Smooth

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] {n : WithTop ℕ∞}
  {κ ι : Type*} [Fintype κ] [DecidableEq κ] [Fintype ι] [DecidableEq ι]

theorem contDiffAt_det' {f : X → Matrix ι ι ℂ} {x : X}
    (hf : ∀ i j, ContDiffAt ℂ n (fun y => f y i j) x) : ContDiffAt ℂ n (fun y => (f y).det) x := by
  simp only [det_apply]
  refine ContDiffAt.sum fun σ _ => ?_
  have : ContDiffAt ℂ n (fun y => ∏ i, f y (σ i) i) x := contDiffAt_prod fun i _ => hf _ _
  simpa [Units.smul_def] using this.const_smul ((σ.sign : ℤ) : ℂ)

theorem contDiffAt_inv_apply {f : X → Matrix ι ι ℂ} {x : X}
    (hf : ∀ i j, ContDiffAt ℂ n (fun y => f y i j) x) (hx : (f x).det ≠ 0) (i j : ι) :
    ContDiffAt ℂ n (fun y => (f y)⁻¹ i j) x := by
  have e : (fun y => (f y)⁻¹ i j) = fun y => ((f y).det)⁻¹ * ((f y).updateRow j (Pi.single i 1)).det := by
    funext y
    rw [inv_def, Matrix.smul_apply, adjugate_apply, Ring.inverse_eq_inv', smul_eq_mul]
  rw [e]
  refine ((contDiffAt_det' hf).inv hx).mul (contDiffAt_det' fun k l => ?_)
  simp only [updateRow_apply]
  split_ifs
  · exact contDiffAt_const
  · exact hf k l

theorem contDiffAt_schurRes (J : Finset κ) {f : X → Matrix κ κ ℂ} {x : X}
    (hf : ∀ i j, ContDiffAt ℂ n (fun y => f y i j) x) (hx : (blkA J (f x)).det ≠ 0)
    (a b : {a // a ∉ J}) : ContDiffAt ℂ n (fun y => schurRes J (f y) a b) x := by
  simp only [schurRes_apply]
  refine (hf _ _).sub (ContDiffAt.sum fun i _ => ContDiffAt.sum fun j _ => ?_)
  exact ((hf _ _).mul (contDiffAt_inv_apply (f := fun y => blkA J (f y))
    (fun k l => hf k.1 l.1) hx i j)).mul (hf _ _)

end Smooth

end S3
