import P.Pfaffian.Orders

/-!
# Weighted determinant bound (secondsections.md l.104–106, matrixweights.md (1))

For a filtration `F` (`Matrix.WeightFilt`: degree at most, or order at least), row weights `r` and column weights
`c` with `M i j` of weight `r i + c j`: `det M` has weight `∑ r + ∑ c`. With weight `0` on the rows and columns of
the nonsingular block and `1` on the others, an `(a+b)`-minor of `[[A, δB], [δC, δ²D]]` that misses `t` rows
and `t` columns of the block has order at least `2b + 2t` in `δ` ("one must use the entire block at order zero").
-/

open Matrix

namespace Claim4

variable {R : Type*} [CommRing R]

theorem _root_.Matrix.WeightFilt.prod_mem (F : WeightFilt R) {ι : Type*} [DecidableEq ι] (s : Finset ι) (f : ι → R)
    (a : ι → ℝ) (h : ∀ i ∈ s, F.mem (a i) (f i)) : F.mem (∑ i ∈ s, a i) (∏ i ∈ s, f i) := by
  induction s using Finset.induction_on with
  | empty => simpa using F.one_mem
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi]
    exact F.mul_mem (h i (Finset.mem_insert_self _ _)) (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

theorem det_weight (F : WeightFilt R) {n : Type*} [Fintype n] [DecidableEq n] (M : Matrix n n R)
    (r c : n → ℝ) (hM : ∀ i j, F.mem (r i + c j) (M i j)) : F.mem (∑ i, r i + ∑ j, c j) M.det := by
  rw [det_apply]
  refine F.sum_mem _ _ fun σ _ => ?_
  have hp : F.mem (∑ i, r i + ∑ j, c j) (∏ i, M (σ i) i) := by
    have := F.prod_mem Finset.univ (fun i => M (σ i) i) (fun i => r (σ i) + c i)
      (fun i _ => hM (σ i) i)
    rwa [Finset.sum_add_distrib, Equiv.sum_comp σ r] at this
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h1 | h1
  · rw [h1, one_smul]; exact hp
  · rw [h1, Units.neg_smul, one_smul]; exact F.neg_mem hp

end Claim4
