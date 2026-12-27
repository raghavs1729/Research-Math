import Mathlib.LinearAlgebra.Matrix.Polynomial
import Mathlib.LinearAlgebra.Matrix.SchurComplement

/-!
# QA/DegLem — the degree of `det (A + c · P Q)` in `c` is at most the inner size

Used for the pole order of the covariant: a perturbation of rank `r` (written as a product through an `r`-dimensional
space) contributes at most `r` powers of the parameter. Proof: `det (A + c P Q) = det [[1, Q], [-c P, A]]`, and only
the first `r` columns of the block matrix contain `c`.
-/

open Matrix Polynomial

namespace QA

variable {α : Type*} [CommRing α]

/-- column-wise degree bound for a determinant -/
theorem natDegree_det_le_col {n : Type*} [Fintype n] [DecidableEq n] (M : Matrix n n α[X]) (d : n → ℕ)
    (h : ∀ i j, natDegree (M i j) ≤ d j) : natDegree (det M) ≤ ∑ j, d j := by
  rw [det_apply]
  refine (natDegree_sum_le _ _).trans ?_
  refine Multiset.max_le_of_forall_le _ _ ?_
  simp only [forall_apply_eq_imp_iff, true_and, Function.comp_apply,
    Multiset.mem_map, exists_imp, Finset.mem_univ_val]
  intro g
  calc
    natDegree (Equiv.Perm.sign g • ∏ i : n, M (g i) i) ≤ natDegree (∏ i : n, M (g i) i) := by
      rcases Int.units_eq_one_or (Equiv.Perm.sign g) with sg | sg
      · rw [sg, one_smul]
      · rw [sg, Units.neg_smul, one_smul, natDegree_neg]
    _ ≤ ∑ i : n, natDegree (M (g i) i) := natDegree_prod_le _ _
    _ ≤ ∑ i : n, d i := Finset.sum_le_sum fun i _ => h _ _

/-- **`det (A + c P Q)` has degree at most `card r` in `c`** -/
theorem natDegree_det_add_mul_le {n r : Type*} [Fintype n] [DecidableEq n] [Fintype r] [DecidableEq r]
    (A : Matrix n n α) (P : Matrix n r α) (Q : Matrix r n α) :
    natDegree (det (A.map C + (X : α[X]) • (P * Q).map C)) ≤ Fintype.card r := by
  have e : A.map C + (X : α[X]) • (P * Q).map C = A.map C - (-((X : α[X]) • P.map C)) * Q.map C := by
    rw [Matrix.map_mul, Matrix.neg_mul, sub_neg_eq_add, Matrix.smul_mul]
  rw [e, ← det_fromBlocks_one₁₁]
  refine (natDegree_det_le_col _ (Sum.elim (fun _ => 1) fun _ => 0) fun i j => ?_).trans ?_
  · rcases i with i | i <;> rcases j with j | j
    · simp only [fromBlocks_apply₁₁, Sum.elim_inl, Matrix.one_apply]
      split_ifs <;> simp
    · simp
    · simp only [fromBlocks_apply₂₁, Sum.elim_inl, Matrix.neg_apply, Matrix.smul_apply, Matrix.map_apply,
        smul_eq_mul, natDegree_neg]
      exact (natDegree_mul_le.trans (add_le_add natDegree_X_le (natDegree_C _).le)).trans (by simp)
    · simp
  · simp [Fintype.sum_sum_type]

end QA
