import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Analysis.Complex.Basic

/-!
# S5/Dense — a nonzero polynomial does not vanish near any point

`exists_near_eval_ne_zero`: for `p ≠ 0` in any number of variables over `ℂ`, every point `x₀` and every
`δ > 0`, some `x` with all coordinates within `δ` of `x₀` has `p(x) ≠ 0` (mathlib's
`MvPolynomial.funext_set` on the box of balls).
-/

noncomputable section

namespace Circle.S5c

theorem ball_infinite (z : ℂ) {δ : ℝ} (hδ : 0 < δ) : (Metric.ball z δ).Infinite := by
  refine Set.infinite_of_injective_forall_mem (f := fun n : ℕ => z + ((δ / (n + 2) : ℝ) : ℂ))
    (fun n n' h => ?_) (fun n => ?_)
  · have h' : (δ / (n + 2) : ℝ) = δ / (n' + 2) := by exact_mod_cast add_left_cancel h
    have h2 : ((n : ℝ) + 2) = n' + 2 := by
      field_simp at h'
      nlinarith
    exact_mod_cast (add_right_cancel h2)
  · rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (by positivity)]
    rw [div_lt_iff₀ (by positivity)]
    nlinarith [n.cast_nonneg (α := ℝ)]

/-- **density**: a nonzero polynomial is nonzero at points arbitrarily near any point -/
theorem exists_near_eval_ne_zero {σ : Type*} (p : MvPolynomial σ ℂ) (hp : p ≠ 0) (x0 : σ → ℂ)
    {δ : ℝ} (hδ : 0 < δ) : ∃ x : σ → ℂ, (∀ i, ‖x i - x0 i‖ < δ) ∧ MvPolynomial.eval x p ≠ 0 := by
  by_contra h
  push Not at h
  apply hp
  refine MvPolynomial.funext_set (fun i => Metric.ball (x0 i) δ) (fun i => ball_infinite _ hδ)
    fun x hx => ?_
  rw [map_zero]
  refine h x fun i => ?_
  have := hx i (Set.mem_univ _)
  rwa [Metric.mem_ball, dist_eq_norm] at this

/-- a nonzero polynomial over `ℂ` is nonzero somewhere -/
theorem exists_eval_ne_zero' {σ : Type*} {p : MvPolynomial σ ℂ} (hp : p ≠ 0) :
    ∃ x, MvPolynomial.eval x p ≠ 0 := by
  obtain ⟨x, -, hx⟩ := exists_near_eval_ne_zero p hp 0 one_pos
  exact ⟨x, hx⟩

end Circle.S5c
