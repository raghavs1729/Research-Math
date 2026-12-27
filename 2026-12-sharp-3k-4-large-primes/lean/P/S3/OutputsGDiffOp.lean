import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Polynomial.BigOperators

/-!
# Circle.OGrid — Grid/DiffOp — difference operators on sequences `ℤ → K` (gradientoverlap.md l.82–95)

`op p g U = Σ_j p_j g(U + j)` is `p(E)` applied to `g`, with `E` the forward shift. On exponential
sequences `λ^U` and `U λ^U` it acts by `p(λ)` and by `U p(λ) + λ p'(λ)`; a double root of `p` at `λ`
kills both. `op_eq_zero` : `op p g U` only sees `g(U), …, g(U + deg p)`.
-/

open Polynomial Finset

noncomputable section

namespace Circle.OGrid

variable {K : Type*} [Field K]

/-- `p(E) g` at `U` -/
def op (p : K[X]) (g : ℤ → K) (U : ℤ) : K :=
  ∑ j ∈ range (p.natDegree + 1), p.coeff j * g (U + j)

theorem op_eq_zero (p : K[X]) (g : ℤ → K) (U : ℤ) (h : ∀ j ≤ p.natDegree, g (U + j) = 0) :
    op p g U = 0 :=
  Finset.sum_eq_zero fun j hj => by rw [h j (by have := mem_range.1 hj; omega), mul_zero]

theorem op_sum {ι : Type*} (T : Finset ι) (p : K[X]) (g : ι → ℤ → K) (U : ℤ) :
    op p (fun V => ∑ s ∈ T, g s V) U = ∑ s ∈ T, op p (g s) U := by
  unfold op
  simp_rw [Finset.mul_sum]
  exact Finset.sum_comm

theorem op_exp (p : K[X]) {l : K} (hl : l ≠ 0) (U : ℤ) :
    op p (fun V => l ^ V) U = p.eval l * l ^ U := by
  unfold op
  rw [eval_eq_sum_range, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  beta_reduce
  rw [zpow_add₀ hl, zpow_natCast]; ring

theorem op_linexp (p : K[X]) {l : K} (hl : l ≠ 0) (A B : K) (U : ℤ) :
    op p (fun V => (A + B * V) * l ^ V) U =
      ((A + B * U) * p.eval l + B * l * p.derivative.eval l) * l ^ U := by
  unfold op
  rw [eval_eq_sum_range, derivative_eval,
    sum_over_range (f := fun n a => a * (n : K) * l ^ (n - 1)) _
      (fun n => show (0 : K) * n * l ^ (n - 1) = 0 by ring)]
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  beta_reduce
  rw [zpow_add₀ hl, zpow_natCast]
  push_cast
  rcases j with _ | k
  · simp; ring
  · simp only [Nat.add_sub_cancel, pow_succ]
    push_cast
    ring

/-- a double root kills value and derivative -/
theorem eval_derivative_eq_zero_of_sq_dvd {p : K[X]} {a : K} (h : (X - C a) ^ 2 ∣ p) :
    p.eval a = 0 ∧ p.derivative.eval a = 0 := by
  obtain ⟨r, rfl⟩ := h
  constructor
  · simp
  · simp [derivative_mul, derivative_pow]

/-- the action on `Σ_s (A_s + B_s U) λ_s^U` -/
theorem op_combo {ι : Type*} (T : Finset ι) (p : K[X]) (l : ι → K) (hl : ∀ s ∈ T, l s ≠ 0)
    (A B : ι → K) (U : ℤ) :
    op p (fun V => ∑ s ∈ T, (A s + B s * V) * l s ^ V) U =
      ∑ s ∈ T, ((A s + B s * U) * p.eval (l s) + B s * l s * p.derivative.eval (l s)) *
        l s ^ U := by
  rw [op_sum]
  exact Finset.sum_congr rfl fun s hs => op_linexp p (hl s hs) (A s) (B s) U

end Circle.OGrid
