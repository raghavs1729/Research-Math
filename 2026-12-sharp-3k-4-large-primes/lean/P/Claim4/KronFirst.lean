import P.Claim4.AdaptedExists
import Mathlib.LinearAlgebra.Matrix.Kronecker

/-!
# The hypotheses of `exists_adapted` for Kronecker pencils `M₀ ⊗ I + δ ∑ M_α ⊗ X_α`

* `kron_ker_iff`: if `M₀ᵀ = −M₀`, the left and right kernels of `M₀ ⊗ I` agree;
* `kron_first`: first-order vanishing of `∑ M_α ⊗ X_α` on `ker (M₀ ⊗ I)` follows from that of each `M_α` on `ker M₀`
  (`zᵀ M_α z' = 0`; supplied by `Commuting.core` from rank maximality of `M₀` in the family `M₀ + s M_α`, or by the
  commuting lemma);
* `exists_adapted_kron`: hence the grid pencil has an adapted basis (Adapted.lean), so Lemma leadminor applies.
-/

open Matrix Kronecker

noncomputable section

namespace Claim4

variable {K : Type*} [Field K] {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

theorem kron_one_mulVec (M₀ : Matrix ι ι K) (Z : ι × κ → K) (i : ι) (e : κ) :
    ((M₀ ⊗ₖ (1 : Matrix κ κ K)) *ᵥ Z) (i, e) = (M₀ *ᵥ fun j => Z (j, e)) i := by
  simp only [Matrix.mulVec, dotProduct, kroneckerMap_apply, Fintype.sum_prod_type, Matrix.one_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp [ite_mul, mul_ite, Finset.sum_ite_eq]

theorem kron_slice_ker (M₀ : Matrix ι ι K) (Z : ι × κ → K) (h : (M₀ ⊗ₖ (1 : Matrix κ κ K)) *ᵥ Z = 0)
    (e : κ) : M₀ *ᵥ (fun j => Z (j, e)) = 0 := by
  funext i; rw [← kron_one_mulVec]; exact congrFun h (i, e)

theorem kron_ker_iff (M₀ : Matrix ι ι K) (hM₀ : M₀ᵀ = -M₀) (Y : ι × κ → K) :
    (M₀ ⊗ₖ (1 : Matrix κ κ K)) *ᵥ Y = 0 ↔ (M₀ ⊗ₖ (1 : Matrix κ κ K))ᵀ *ᵥ Y = 0 := by
  rw [← kroneckerMap_transpose, transpose_one, hM₀]
  have : (-M₀) ⊗ₖ (1 : Matrix κ κ K) = -(M₀ ⊗ₖ (1 : Matrix κ κ K)) := by
    ext a b; simp [kroneckerMap_apply]
  rw [this, Matrix.neg_mulVec, neg_eq_zero]

theorem dot_kron_mulVec (M : Matrix ι ι K) (Xm : Matrix κ κ K) (Z Z' : ι × κ → K) :
    Z ⬝ᵥ ((M ⊗ₖ Xm) *ᵥ Z') = ∑ e, ∑ e', Xm e e' * ((fun j => Z (j, e)) ⬝ᵥ (M *ᵥ fun j => Z' (j, e'))) := by
  simp only [dotProduct, Matrix.mulVec, kroneckerMap_apply, Fintype.sum_prod_type, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun e _ => ?_
  conv_lhs => arg 2; ext i; rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun e' _ => Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

/-- **first-order vanishing for a Kronecker pencil** -/
theorem kron_first {m : ℕ} (M₀ : Matrix ι ι K) (Ms : Fin m → Matrix ι ι K) (Xs : Fin m → Matrix κ κ K)
    (h : ∀ α (z z' : ι → K), M₀ *ᵥ z = 0 → M₀ *ᵥ z' = 0 → z ⬝ᵥ (Ms α *ᵥ z') = 0)
    (Z Z' : ι × κ → K) (hZ : (M₀ ⊗ₖ (1 : Matrix κ κ K)) *ᵥ Z = 0)
    (hZ' : (M₀ ⊗ₖ (1 : Matrix κ κ K)) *ᵥ Z' = 0) :
    Z ⬝ᵥ ((∑ α, Ms α ⊗ₖ Xs α) *ᵥ Z') = 0 := by
  rw [Matrix.sum_mulVec, dotProduct_sum]
  refine Finset.sum_eq_zero fun α _ => ?_
  rw [dot_kron_mulVec]
  refine Finset.sum_eq_zero fun e _ => Finset.sum_eq_zero fun e' _ => ?_
  rw [h α _ _ (kron_slice_ker M₀ Z hZ e) (kron_slice_ker M₀ Z' hZ' e'), mul_zero]

/-- **an adapted basis for a Kronecker pencil** -/
theorem exists_adapted_kron {m : ℕ} (M₀ : Matrix ι ι K) (hM₀ : M₀ᵀ = -M₀) (Ms : Fin m → Matrix ι ι K)
    (Xs : Fin m → Matrix κ κ K)
    (h : ∀ α (z z' : ι → K), M₀ *ᵥ z = 0 → M₀ *ᵥ z' = 0 → z ⬝ᵥ (Ms α *ᵥ z') = 0) :
    Nonempty (Adapted (M₀ ⊗ₖ (1 : Matrix κ κ K)) (∑ α, Ms α ⊗ₖ Xs α)) :=
  exists_adapted _ _ (kron_ker_iff M₀ hM₀) (kron_first M₀ Ms Xs h)

end Claim4
