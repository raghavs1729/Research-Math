import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.Algebra.Polynomial.Roots

/-!
# M4 piece 3, part 1: a diagonal matrix times a rank-one perturbation of the identity

Source: geometry/unitarytest.md l.94–110 ("the ratio of the two characteristic polynomials …
follows by the rank-one determinant formula. Taking residues …"; "the `λ_i` sum to one").

For `V = diag(α) · (1 + p qᵀ)`:

* `charpoly_diagonal_mul_one_add_vecMulVec`:
  `charpoly V = ∏ⱼ (X − αⱼ) − ∑ᵢ αᵢ pᵢ qᵢ ∏_{j ≠ i} (X − αⱼ)`
  (the displayed identity of l.97–98, multiplied by `∏ (z − αⱼ)`);
* `residue_of_charpoly`: if moreover `charpoly V = ∏ (X − βⱼ)`, then for every `i`
  `αᵢ pᵢ qᵢ ∏_{j ≠ i} (αᵢ − αⱼ) = −∏ⱼ (αᵢ − βⱼ)` (the residue at `αᵢ`);
* `charpoly_of_residue`: conversely, for distinct `αᵢ`, these residue identities give
  `charpoly V = ∏ (X − βⱼ)`;
* `prod_eq_of_charpoly`: `∏ βⱼ = (∏ αⱼ) (1 + ∑ pᵢ qᵢ)` (determinants).
-/

open Polynomial Matrix Finset

namespace Fuchs

variable {K : Type*} [Field K] {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- `t − diag(α)(1 + p qᵀ)` factors through `diag(t − α)` away from the `αⱼ`. -/
theorem scalar_sub_diagonal_mul_one_add_vecMulVec (α p q : ι → K) {t : K}
    (ht : ∀ j, t ≠ α j) :
    scalar ι t - diagonal α * (1 + vecMulVec p q) =
      diagonal (fun j => t - α j) *
        (1 + vecMulVec (fun j => -(α j * p j) / (t - α j)) q) := by
  ext i j
  have hi : t - α i ≠ 0 := sub_ne_zero.mpr (ht i)
  by_cases h : i = j
  · subst h; simp [scalar_apply, vecMulVec_apply]; field_simp; ring
  · simp [scalar_apply, vecMulVec_apply, h]; field_simp

theorem eval_charpoly_diagonal_mul_one_add_vecMulVec (α p q : ι → K) {t : K}
    (ht : ∀ j, t ≠ α j) :
    (diagonal α * (1 + vecMulVec p q)).charpoly.eval t =
      ∏ j, (t - α j) - ∑ i, α i * p i * q i * ∏ j ∈ univ.erase i, (t - α j) := by
  rw [eval_charpoly, scalar_sub_diagonal_mul_one_add_vecMulVec α p q ht, det_mul, det_diagonal,
    vecMulVec_eq (ι := Unit), det_one_add_replicateCol_mul_replicateRow, mul_add, mul_one,
    dotProduct, Finset.mul_sum, sub_eq_add_neg, ← Finset.sum_neg_distrib]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  have hi : t - α i ≠ 0 := sub_ne_zero.mpr (ht i)
  rw [← Finset.mul_prod_erase univ (fun j => t - α j) (mem_univ i)]
  field_simp

/-- Characteristic polynomial of `diag(α) · (1 + p qᵀ)`. -/
theorem charpoly_diagonal_mul_one_add_vecMulVec [Infinite K] (α p q : ι → K) :
    (diagonal α * (1 + vecMulVec p q)).charpoly =
      ∏ j, (X - C (α j)) - ∑ i, C (α i * p i * q i) * ∏ j ∈ univ.erase i, (X - C (α j)) := by
  apply eq_of_infinite_eval_eq
  refine Set.Infinite.mono (s := (Set.range α)ᶜ) ?_ (Set.finite_range α).infinite_compl
  intro t ht
  have ht' : ∀ j, t ≠ α j := fun j h => ht ⟨j, h.symm⟩
  simp only [Set.mem_ofPred_eq, eval_charpoly_diagonal_mul_one_add_vecMulVec α p q ht', eval_sub,
    eval_prod, eval_finsetSum, eval_mul, eval_C, eval_X]

/-- Evaluation of the right-hand side at `αᵢ`. -/
theorem eval_rhs_at (α p q : ι → K) (i : ι) :
    (∏ j, (X - C (α j)) - ∑ k, C (α k * p k * q k) * ∏ j ∈ univ.erase k, (X - C (α j))).eval
      (α i) = -(α i * p i * q i * ∏ j ∈ univ.erase i, (α i - α j)) := by
  simp only [eval_sub, eval_prod, eval_finsetSum, eval_mul, eval_C, eval_X]
  rw [Finset.prod_eq_zero (mem_univ i) (sub_self _), zero_sub,
    Finset.sum_eq_single i (fun k _ hk => ?_) (fun h => absurd (mem_univ i) h)]
  rw [Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨Ne.symm hk, mem_univ i⟩) (sub_self _), mul_zero]

/-- The residue at `αᵢ`. -/
theorem residue_of_charpoly [Infinite K] {α β p q : ι → K}
    (hV : (diagonal α * (1 + vecMulVec p q)).charpoly = ∏ j, (X - C (β j))) (i : ι) :
    α i * p i * q i * ∏ j ∈ univ.erase i, (α i - α j) = -∏ j, (α i - β j) := by
  have h := congrArg (eval (α i)) hV
  rw [charpoly_diagonal_mul_one_add_vecMulVec, eval_rhs_at] at h
  simp only [eval_prod, eval_sub, eval_X, eval_C] at h
  rw [← h, neg_neg]

/-- Conversely, the residues determine the characteristic polynomial when the `αᵢ` are
distinct. -/
theorem charpoly_of_residue [Infinite K] {α β p q : ι → K} (hα : Function.Injective α)
    (h : ∀ i, α i * p i * q i * ∏ j ∈ univ.erase i, (α i - α j) = -∏ j, (α i - β j)) :
    (diagonal α * (1 + vecMulVec p q)).charpoly = ∏ j, (X - C (β j)) := by
  classical
  set V := diagonal α * (1 + vecMulVec p q)
  have hmon : (∏ j, (X - C (β j))).Monic := monic_prod_of_monic _ _ fun j _ => monic_X_sub_C _
  have hdeg : (∏ j, (X - C (β j))).degree = ((Fintype.card ι : ℕ) : WithBot ℕ) := by
    rw [degree_prod]; simp
  refine eq_of_degree_sub_lt_of_eval_finset_eq (univ.image α) ?_ ?_
  · rw [card_image_of_injective _ hα, card_univ]
    by_cases h0 : V.charpoly - ∏ j, (X - C (β j)) = 0
    · rw [h0, degree_zero]; exact WithBot.bot_lt_coe _
    calc (V.charpoly - ∏ j, (X - C (β j))).degree < V.charpoly.degree :=
          degree_sub_lt_left (by rw [Matrix.charpoly_degree_eq_dim, hdeg]) (Matrix.charpoly_monic V).ne_zero
            (by rw [(Matrix.charpoly_monic V).leadingCoeff, hmon.leadingCoeff])
      _ = Fintype.card ι := Matrix.charpoly_degree_eq_dim V
  · intro t ht
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp ht
    rw [charpoly_diagonal_mul_one_add_vecMulVec, eval_rhs_at, h i, neg_neg]
    simp only [eval_prod, eval_sub, eval_X, eval_C]

/-- Comparison of determinants. -/
theorem prod_eq_of_charpoly {α β p q : ι → K}
    (hV : (diagonal α * (1 + vecMulVec p q)).charpoly = ∏ j, (X - C (β j))) :
    ∏ j, β j = (∏ j, α j) * (1 + ∑ i, p i * q i) := by
  have h := congrArg (eval 0) hV
  rw [eval_charpoly] at h
  simp only [eval_prod, eval_sub, eval_X, eval_C, zero_sub] at h
  have h2 : scalar ι (0 : K) - diagonal α * (1 + vecMulVec p q) =
      (-1 : K) • (diagonal α * (1 + vecMulVec p q)) := by
    simp [scalar_apply]
  rw [h2, det_smul, det_mul, det_diagonal, vecMulVec_eq (ι := Unit),
    det_one_add_replicateCol_mul_replicateRow, Finset.prod_neg, Fintype.card] at h
  rw [dotProduct] at h
  have hu : ((-1 : K) ^ (univ : Finset ι).card) ≠ 0 := pow_ne_zero _ (by norm_num)
  simp_rw [mul_comm (q _) (p _)] at h
  exact (mul_left_cancel₀ hu h).symm

end Fuchs
