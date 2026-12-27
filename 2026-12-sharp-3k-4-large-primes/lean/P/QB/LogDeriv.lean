import Mathlib.RingTheory.Derivation.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.LinearCombination

/-!
# QB/LogDeriv — logarithmic derivative of a finite product of powers (Q39, reduced.md l.43)

For a derivation `δ` of a commutative algebra:
`(∏_{i∈s} g_i) · δ(∏_{i∈s} g_i^{k_i}) = (∏_{i∈s} g_i^{k_i}) · Σ_{j∈s} k_j (∏_{i∈s∖j} g_i) δ g_j`.
-/

noncomputable section

namespace Circle.QB

variable {R A ι : Type*} [CommRing R] [CommRing A] [Algebra R A] [DecidableEq ι]

lemma mul_pow_pred_eq (g : A) (k : ℕ) : (k : A) * (g * g ^ (k - 1)) = k * g ^ k := by
  cases k with
  | zero => simp
  | succ m => simp [pow_succ, mul_comm]

/-- **logarithmic derivative of a product of powers** -/
theorem logDeriv_prod (δ : Derivation R A A) (s : Finset ι) (g : ι → A) (k : ι → ℕ) :
    (∏ i ∈ s, g i) * δ (∏ i ∈ s, g i ^ k i) =
      (∏ i ∈ s, g i ^ k i) * ∑ j ∈ s, (k j : A) * (∏ i ∈ s.erase j, g i) * δ (g j) := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha, Finset.sum_insert ha, Derivation.leibniz,
      Derivation.leibniz_pow, Finset.erase_insert ha]
    have herase : ∀ j ∈ s, (∏ i ∈ (insert a s).erase j, g i) = g a * ∏ i ∈ s.erase j, g i := by
      intro j hj
      have hja : j ≠ a := fun h => ha (h ▸ hj)
      rw [Finset.erase_insert_of_ne hja.symm, Finset.prod_insert (fun h => ha (Finset.mem_of_mem_erase h))]
    rw [Finset.sum_congr rfl fun j hj => by rw [herase j hj]]
    simp only [smul_eq_mul, nsmul_eq_mul]
    have h2 : ∑ j ∈ s, (k j : A) * (g a * ∏ i ∈ s.erase j, g i) * δ (g j) =
        g a * ∑ j ∈ s, (k j : A) * (∏ i ∈ s.erase j, g i) * δ (g j) := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring
    rw [h2]
    have h3 := mul_pow_pred_eq (g a) (k a)
    linear_combination (g a ^ k a * g a) * ih +
      ((∏ i ∈ s, g i) * (∏ i ∈ s, g i ^ k i) * δ (g a)) * h3

end Circle.QB
