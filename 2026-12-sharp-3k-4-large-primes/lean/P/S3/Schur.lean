import P.BlockRank
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.Tactic.LinearCombination

/-!
# Rank through a nonsingular block (B3.1, focallocus.md l.31–37)

`rank (fromBlocks A B C D) = |m| + rank (D − C A⁻¹ B)` when `A` is invertible: the elimination of a
nonsingular principal block used for the residual form of B3.1. In particular the rank is `|m|`
exactly when the Schur complement vanishes.
-/

open Matrix

namespace S3

variable {K : Type*} [Field K] {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m]
  [DecidableEq n]

theorem rank_fromBlocks_schur (A : Matrix m m K) (B : Matrix m n K) (C : Matrix n m K)
    (D : Matrix n n K) (hA : IsUnit A.det) :
    (fromBlocks A B C D).rank = Fintype.card m + (D - C * A⁻¹ * B).rank := by
  letI := invertibleOfIsUnitDet A hA
  have hinv : ⅟A = A⁻¹ := (invOf_eq_nonsing_inv A)
  rw [fromBlocks_eq_of_invertible₁₁ A B C D, hinv]
  have hL : IsUnit (fromBlocks (1 : Matrix m m K) 0 (C * A⁻¹) (1 : Matrix n n K)).det := by
    rw [det_fromBlocks_zero₁₂, det_one, det_one, one_mul]; exact isUnit_one
  have hU : IsUnit (fromBlocks (1 : Matrix m m K) (A⁻¹ * B) 0 (1 : Matrix n n K)).det := by
    rw [det_fromBlocks_zero₂₁, det_one, det_one, one_mul]; exact isUnit_one
  rw [rank_mul_eq_left_of_isUnit_det _ _ hU, rank_mul_eq_right_of_isUnit_det _ _ hL,
    rank_fromBlocks_zero_zero, rank_of_isUnit A ((isUnit_iff_isUnit_det A).mpr hA)]

theorem rank_eq_zero_iff' {p q : Type*} [Fintype q] [DecidableEq q] (M : Matrix p q K) : M.rank = 0 ↔ M = 0 := by
  constructor
  · intro h
    rw [← finrank_range_mulVecLin, Submodule.finrank_eq_zero, LinearMap.range_eq_bot] at h
    ext i j
    have := congrFun (congrArg (fun f => f (Pi.single j 1)) h) i
    simpa [mulVecLin_apply, mulVec_single] using this
  · rintro rfl; exact rank_zero

theorem rank_fromBlocks_eq_card_iff (A : Matrix m m K) (B : Matrix m n K) (C : Matrix n m K)
    (D : Matrix n n K) (hA : IsUnit A.det) :
    (fromBlocks A B C D).rank = Fintype.card m ↔ D - C * A⁻¹ * B = 0 := by
  rw [rank_fromBlocks_schur A B C D hA, add_eq_left, rank_eq_zero_iff']

/-- the kernel of a block matrix with invertible corner, projected to the second block, is the
kernel of the Schur complement -/
theorem mem_ker_schur_iff (A : Matrix m m K) (B : Matrix m n K) (C : Matrix n m K)
    (D : Matrix n n K) (hA : IsUnit A.det) (z : n → K) :
    (D - C * A⁻¹ * B) *ᵥ z = 0 ↔ ∃ y : m → K, fromBlocks A B C D *ᵥ Sum.elim y z = 0 := by
  have key : ∀ y : m → K, fromBlocks A B C D *ᵥ Sum.elim y z = 0 ↔
      A *ᵥ y + B *ᵥ z = 0 ∧ C *ᵥ y + D *ᵥ z = 0 := by
    intro y
    rw [fromBlocks_mulVec, Sum.elim_comp_inl, Sum.elim_comp_inr]
    constructor
    · intro h
      exact ⟨funext fun i => by simpa using congrFun h (Sum.inl i),
        funext fun i => by simpa using congrFun h (Sum.inr i)⟩
    · rintro ⟨h1, h2⟩
      ext i; rcases i with i | i
      · simpa using congrFun h1 i
      · simpa using congrFun h2 i
  have hS : (D - C * A⁻¹ * B) *ᵥ z = D *ᵥ z - C *ᵥ (A⁻¹ *ᵥ (B *ᵥ z)) := by
    rw [sub_mulVec, mulVec_mulVec, mulVec_mulVec]
  have hAA : ∀ w : m → K, A *ᵥ (A⁻¹ *ᵥ w) = w := fun w => by
    rw [mulVec_mulVec, mul_nonsing_inv _ hA, one_mulVec]
  have hAA' : ∀ w : m → K, A⁻¹ *ᵥ (A *ᵥ w) = w := fun w => by
    rw [mulVec_mulVec, nonsing_inv_mul _ hA, one_mulVec]
  constructor
  · intro hz
    refine ⟨-(A⁻¹ *ᵥ (B *ᵥ z)), (key _).mpr ⟨?_, ?_⟩⟩
    · rw [mulVec_neg, hAA, neg_add_cancel]
    · rw [mulVec_neg, ← hz, hS]; abel
  · rintro ⟨y, hy⟩
    obtain ⟨h1, h2⟩ := (key y).mp hy
    have hy' : y = -(A⁻¹ *ᵥ (B *ᵥ z)) := by
      rw [← hAA' y, eq_neg_iff_add_eq_zero, ← mulVec_add, h1, mulVec_zero]
    rw [hS, ← h2, hy', mulVec_neg]; abel

/-- if the block plus some further coordinates `e` carry rank exactly `|m|`, the Schur complement
vanishes on those coordinates -/
theorem schur_submatrix_eq_zero (A : Matrix m m K) (B : Matrix m n K) (C : Matrix n m K)
    (D : Matrix n n K) (hA : IsUnit A.det) {ν : Type*} [Fintype ν] [DecidableEq ν] (e : ν → n)
    (h : (fromBlocks A (B.submatrix id e) (C.submatrix e id) (D.submatrix e e)).rank =
      Fintype.card m) :
    (D - C * A⁻¹ * B).submatrix e e = 0 := by
  have := (rank_fromBlocks_eq_card_iff A _ _ _ hA).mp h
  rw [← this]
  ext i j
  simp [Matrix.mul_apply]

end S3
