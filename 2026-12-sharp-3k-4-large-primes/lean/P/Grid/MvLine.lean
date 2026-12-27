import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.MvPolynomial.Polynomial
import Mathlib.Data.Complex.Basic

/-!
# Grid/MvLine — a multivariate polynomial along a line `V + tW`

`lineAeval V W p : ℂ[X]` is `t ↦ p(V + tW)`; its value at `t` is `p(V + tW)` and its derivative at
`0` is the directional derivative `Σ_a ∂_a p(V) W_a` (chain rule, by induction on `p`).
-/

open Polynomial

noncomputable section

namespace Circle.Grid

variable {σ : Type*} [Fintype σ] [DecidableEq σ]

/-- `t ↦ p(V + tW)` -/
def lineAeval (V W : σ → ℂ) (p : MvPolynomial σ ℂ) : ℂ[X] :=
  MvPolynomial.aeval (fun a => C (V a) + X * C (W a)) p

omit [Fintype σ] [DecidableEq σ] in
theorem lineAeval_eval (V W : σ → ℂ) (p : MvPolynomial σ ℂ) (t : ℂ) :
    (lineAeval V W p).eval t = MvPolynomial.eval (V + t • W) p := by
  induction p using MvPolynomial.induction_on with
  | C a => simp [lineAeval]
  | add p q hp hq => simp only [lineAeval, map_add, eval_add] at hp hq ⊢; rw [hp, hq]
  | mul_X p a hp =>
    simp only [lineAeval, map_mul, MvPolynomial.aeval_X, eval_mul, eval_add, eval_C, eval_X,
      MvPolynomial.eval_X, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hp ⊢
    rw [hp]
    try ring

theorem lineAeval_deriv (V W : σ → ℂ) (p : MvPolynomial σ ℂ) :
    (lineAeval V W p).derivative.eval 0 =
      ∑ a, MvPolynomial.eval V (MvPolynomial.pderiv a p) * W a := by
  induction p using MvPolynomial.induction_on with
  | C a => simp [lineAeval]
  | add p q hp hq =>
    simp only [lineAeval, map_add, derivative_add, eval_add] at hp hq ⊢
    rw [hp, hq, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun b _ => by ring
  | mul_X p a hp =>
    have hv := lineAeval_eval V W p 0
    simp only [zero_smul, add_zero] at hv
    simp only [lineAeval, map_mul, MvPolynomial.aeval_X, derivative_mul, derivative_add,
      derivative_C, derivative_X, derivative_mul, zero_add, zero_mul, one_mul, eval_add, eval_mul,
      eval_C, eval_X, mul_zero, add_zero] at hp hv ⊢
    rw [hp, hv]
    simp only [Derivation.leibniz, MvPolynomial.pderiv_X, smul_eq_mul, map_add, map_mul,
      MvPolynomial.eval_X, Pi.single_apply]
    rw [Finset.sum_congr rfl (fun x _ => show ((MvPolynomial.eval V) p *
        (MvPolynomial.eval V) (if a = x then 1 else 0) +
        V a * (MvPolynomial.eval V) ((MvPolynomial.pderiv x) p)) * W x =
        (if a = x then MvPolynomial.eval V p * W x else 0) +
          V a * ((MvPolynomial.eval V) ((MvPolynomial.pderiv x) p) * W x) by
      split_ifs <;> simp <;> ring)]
    rw [Finset.sum_add_distrib, Finset.sum_ite_eq, ← Finset.mul_sum, Finset.sum_mul]
    simp only [Finset.mem_univ, if_true]
    rw [Finset.mul_sum, add_comm]
    congr 1
    exact Finset.sum_congr rfl fun x _ => by ring

/-- a polynomial in variables where the direction vanishes is constant along the line -/
theorem lineAeval_deriv_eq_zero (V W : σ → ℂ) (p : MvPolynomial σ ℂ)
    (h : ∀ a, a ∈ p.vars → W a = 0) : (lineAeval V W p).derivative.eval 0 = 0 := by
  rw [lineAeval_deriv]
  refine Finset.sum_eq_zero fun a _ => ?_
  by_cases ha : a ∈ p.vars
  · rw [h a ha, mul_zero]
  · rw [MvPolynomial.pderiv_eq_zero_of_notMem_vars ha, map_zero, zero_mul]

end Circle.Grid
