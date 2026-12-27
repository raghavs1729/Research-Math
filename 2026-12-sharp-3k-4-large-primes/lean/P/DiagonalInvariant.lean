import Mathlib.LinearAlgebra.Lagrange

/-!
# Leaf (f): subspaces invariant under a diagonal map with distinct entries

geometry/gradientoverlap.md l.318–321 (used for (8), blueprint item B2.14): "Otherwise it is invariant
under a diagonal matrix with distinct diagonal entries and contains a coordinate unit vector."
Exact statement: if `W ⊆ K^s` is invariant under `w ↦ d·w` with `d` injective, then for every `w ∈ W`
and every index `i`, the vector `w i • eᵢ` lies in `W`. In particular a nonzero invariant `W`
contains a coordinate unit vector.
-/

open Polynomial

variable {K s : Type*} [Field K] [Fintype s] [DecidableEq s]

/-- invariance under the diagonal map gives invariance under every polynomial in it -/
lemma mem_of_poly_diag (d : s → K) (W : Submodule K (s → K))
    (hW : ∀ w ∈ W, (fun i => d i * w i) ∈ W) (p : K[X]) {w : s → K} (hw : w ∈ W) :
    (fun i => p.eval (d i) * w i) ∈ W := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    have := W.add_mem hp hq
    convert this using 1; ext i; simp [add_mul]
  | monomial n c =>
    have hpow : ∀ n : ℕ, (fun i => d i ^ n * w i) ∈ W := by
      intro n
      induction n with
      | zero => simpa using hw
      | succ n ih =>
        have := hW _ ih
        convert this using 1; ext i; simp [pow_succ]; ring
    have := W.smul_mem c (hpow n)
    convert this using 1; ext i; simp [mul_assoc]

/-- **Leaf (f).** -/
theorem single_mem_of_diag_invariant (d : s → K) (hd : Function.Injective d)
    (W : Submodule K (s → K)) (hW : ∀ w ∈ W, (fun i => d i * w i) ∈ W)
    {w : s → K} (hw : w ∈ W) (i : s) : Pi.single i (w i) ∈ W := by
  have h := mem_of_poly_diag d W hW (Lagrange.basis Finset.univ d i) hw
  convert h using 1
  ext j
  by_cases hij : j = i
  · subst hij
    simp [Lagrange.eval_basis_self (hd.injOn) (Finset.mem_univ j)]
  · simp [hij, Lagrange.eval_basis_of_ne (Ne.symm hij) (Finset.mem_univ j)]

/-- A nonzero invariant subspace contains a coordinate unit vector. -/
theorem exists_single_mem (d : s → K) (hd : Function.Injective d)
    (W : Submodule K (s → K)) (hW : ∀ w ∈ W, (fun i => d i * w i) ∈ W) (hne : W ≠ ⊥) :
    ∃ i, Pi.single i (1 : K) ∈ W := by
  obtain ⟨w, hw, hw0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  obtain ⟨i, hi⟩ : ∃ i, w i ≠ 0 := by
    by_contra h; exact hw0 (funext fun j => not_not.1 fun hj => h ⟨j, hj⟩)
  refine ⟨i, ?_⟩
  have := W.smul_mem (w i)⁻¹ (single_mem_of_diag_invariant d hd W hW hw i)
  convert this using 1
  rw [← Pi.single_smul, smul_eq_mul, inv_mul_cancel₀ hi]
