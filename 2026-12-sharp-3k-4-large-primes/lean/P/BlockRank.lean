import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Data.Matrix.Block

/-!
# Leaf (c): a rank statement of the local test (geometry/kernelvariation.md l.43–53)

In the proof of formula (2) of the local test, the residual skew matrix has a zero block
on `H_x`, a cross block `C` of rank `r`, and "pairing `r` independent directions on each
side" contributes `2r` to the rank. The exact linear-algebra content of that pairing is:

* `rank (fromBlocks A 0 0 D) = rank A + rank D` (absent from mathlib at this commit), and
* `rank !![0, C; -Cᵀ, 0] = 2 * rank C` over a field.
-/

open Matrix Module

variable {K : Type*} [Field K]
variable {m n p q : Type*} [Fintype n] [Fintype q]

/-- Rank of a block-diagonal matrix. -/
theorem Matrix.rank_fromBlocks_zero_zero (A : Matrix m n K) (D : Matrix p q K) :
    (fromBlocks A 0 0 D).rank = A.rank + D.rank := by
  rw [← finrank_range_mulVecLin, ← finrank_range_mulVecLin A, ← finrank_range_mulVecLin D]
  let e := LinearEquiv.sumArrowLequivProdArrow m p K K
  let e' := LinearEquiv.sumArrowLequivProdArrow n q K K
  have hcomp : (fromBlocks A 0 0 D).mulVecLin =
      e.symm.toLinearMap ∘ₗ (A.mulVecLin.prodMap D.mulVecLin) ∘ₗ e'.toLinearMap := by
    apply LinearMap.ext; intro x
    simp only [LinearMap.coe_comp, Function.comp_apply, mulVecLin_apply, fromBlocks_mulVec,
      zero_mulVec, add_zero, zero_add, LinearEquiv.coe_toLinearMap, LinearMap.prodMap_apply]
    ext i; cases i <;> rfl
  rw [hcomp, LinearMap.range_comp, LinearMap.range_comp, LinearMap.range_eq_top.2 e'.surjective,
    Submodule.map_top, LinearMap.range_prodMap]
  rw [LinearEquiv.finrank_map_eq, LinearEquiv.finrank_eq (Submodule.prodEquiv _ _),
    Module.finrank_prod]

/-- **Leaf (c).** The pairing step of the local test. -/
theorem Matrix.rank_skew_offDiag [Fintype m] (C : Matrix m n K) :
    (fromBlocks (0 : Matrix m m K) C (-Cᵀ) (0 : Matrix n n K)).rank = 2 * C.rank := by
  have h : fromBlocks (0 : Matrix m m K) C (-Cᵀ) (0 : Matrix n n K) =
      (fromBlocks C 0 0 (-Cᵀ)).submatrix (Equiv.refl _) (Equiv.sumComm m n) := by
    ext i j <;> cases i <;> cases j <;> rfl
  rw [h, rank_submatrix _ (Equiv.refl _) (Equiv.sumComm m n), rank_fromBlocks_zero_zero]
  · have : (-Cᵀ).rank = C.rank := by
      rw [← rank_transpose C]
      have := rank_smul_of_mem_nonZeroDivisors (Cᵀ) (c := (-1 : K))
        (mem_nonZeroDivisors_of_ne_zero (by norm_num))
      simpa using this
    rw [this]; ring
