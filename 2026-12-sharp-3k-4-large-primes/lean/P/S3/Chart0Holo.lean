import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# S3/Chart0Holo — complex differentiability on an open set of a finite-dimensional space implies `C¹`

Library fact not in Mathlib (which has holomorphic ⇒ analytic only on `ℂ`). Proof: along a complex line
`z ↦ x + z d` the derivative is given by the one-variable Cauchy formula
`fderiv f x d = (2πi)⁻¹ ∮_{|z|=R} z⁻² f(x + z d)` (`fderiv_apply_eq_circle`); the right side is a parametric
integral of a jointly continuous function, hence continuous in `x` (`continuousOn_fderiv_apply`); in finite
dimension this is continuity of `fderiv f` (`continuousOn_clm_apply`), i.e. `C¹` (`holo_contDiffOn`).
-/

open Complex Metric Set Filter Topology Real

noncomputable section

namespace S3.CZ

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]

/-- the Cauchy formula for a directional derivative -/
theorem fderiv_apply_eq_circle {U : Set E} (hU : IsOpen U) {f : E → F} (hf : DifferentiableOn ℂ f U)
    {x : E} (d : E) {R : ℝ} (hR : 0 < R) (hx : ∀ z : ℂ, ‖z‖ ≤ R → x + z • d ∈ U) :
    fderiv ℂ f x d = (2 * π * I : ℂ)⁻¹ • ∮ z in C(0, R), (z ^ 2)⁻¹ • f (x + z • d) := by
  set V : Set ℂ := (fun z : ℂ => x + z • d) ⁻¹' U
  have hV : IsOpen V := hU.preimage (continuous_const.add (continuous_id.smul continuous_const))
  have hc : closedBall (0 : ℂ) R ⊆ V := fun z hz => hx z (by simpa using hz)
  have hg : DifferentiableOn ℂ (fun z : ℂ => f (x + z • d)) V := fun z hz =>
    (((hf _ hz).differentiableAt (hU.mem_nhds hz)).comp z
      ((differentiableAt_const _).add (differentiableAt_id.smul_const d))).differentiableWithinAt
  have h0 : (0 : ℂ) ∈ ball (0 : ℂ) R := mem_ball_self hR
  have key := two_pi_I_inv_smul_circleIntegral_sub_sq_inv_smul_of_differentiable hV hc hg h0
  simp only [sub_zero] at key
  rw [key]
  have hx0 : x ∈ U := by simpa using hx 0 (by simp [hR.le])
  have hfd : HasFDerivAt f (fderiv ℂ f x) x :=
    ((hf x hx0).differentiableAt (hU.mem_nhds hx0)).hasFDerivAt
  have hl : HasDerivAt (fun z : ℂ => x + z • d) d 0 := by
    simpa using ((hasDerivAt_id (0 : ℂ)).smul_const d).const_add x
  exact (hfd.comp_hasDerivAt_of_eq (0 : ℂ) hl (by simp)).deriv.symm

/-- directional derivatives of a complex-differentiable map are continuous -/
theorem continuousOn_fderiv_apply {U : Set E} (hU : IsOpen U) {f : E → F} (hf : DifferentiableOn ℂ f U)
    (d : E) : ContinuousOn (fun x => fderiv ℂ f x d) U := by
  intro x₀ hx₀
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hU x₀ hx₀
  set R : ℝ := ε / (4 * (‖d‖ + 1)) with hRdef
  have hd1 : 0 < ‖d‖ + 1 := by positivity
  have hR : 0 < R := by positivity
  have hRd : R * ‖d‖ ≤ ε / 4 := by
    rw [hRdef, div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith [norm_nonneg d]
  have hmem : ∀ x ∈ ball x₀ (ε / 2), ∀ z : ℂ, ‖z‖ ≤ R → x + z • d ∈ U := by
    intro x hx z hz
    apply hball
    rw [mem_ball, dist_eq_norm] at hx ⊢
    calc ‖x + z • d - x₀‖ ≤ ‖x - x₀‖ + ‖z • d‖ := by
          rw [show x + z • d - x₀ = (x - x₀) + z • d by abel]; exact norm_add_le _ _
      _ < ε / 2 + ε / 4 := by
          refine add_lt_add_of_lt_of_le hx ?_
          rw [norm_smul]
          exact le_trans (mul_le_mul_of_nonneg_right hz (norm_nonneg d)) hRd
      _ < ε := by linarith
  have heq : ∀ x ∈ ball x₀ (ε / 2), fderiv ℂ f x d =
      (2 * π * I : ℂ)⁻¹ • ∮ z in C(0, R), (z ^ 2)⁻¹ • f (x + z • d) :=
    fun x hx => fderiv_apply_eq_circle hU hf d hR (hmem x hx)
  have hcont : ContinuousOn (fun x => (2 * π * I : ℂ)⁻¹ • ∮ z in C(0, R), (z ^ 2)⁻¹ • f (x + z • d))
      (ball x₀ (ε / 2)) := by
    rw [continuousOn_iff_continuous_restrict]
    refine Continuous.const_smul ?_ _
    have hc : Continuous fun p : ball x₀ (ε / 2) × ℝ => circleMap 0 R p.2 :=
      (continuous_circleMap 0 R).comp continuous_snd
    have hF : Continuous (Function.uncurry fun (x : ball x₀ (ε / 2)) (θ : ℝ) =>
        deriv (circleMap 0 R) θ • ((circleMap 0 R θ) ^ 2)⁻¹ • f ((x : E) + circleMap 0 R θ • d)) := by
      have e : (Function.uncurry fun (x : ball x₀ (ε / 2)) (θ : ℝ) =>
          deriv (circleMap 0 R) θ • ((circleMap 0 R θ) ^ 2)⁻¹ • f ((x : E) + circleMap 0 R θ • d)) =
          fun p => (circleMap 0 R p.2 * I) • ((circleMap 0 R p.2) ^ 2)⁻¹ • f ((p.1 : E) + circleMap 0 R p.2 • d) := by
        funext p; simp only [Function.uncurry, deriv_circleMap]
      rw [e]
      have h1 : Continuous fun p : ball x₀ (ε / 2) × ℝ => circleMap 0 R p.2 * I := hc.mul continuous_const
      have h2 : Continuous fun p : ball x₀ (ε / 2) × ℝ => ((circleMap 0 R p.2) ^ 2)⁻¹ :=
        (hc.pow 2).inv₀ fun p => pow_ne_zero 2 (circleMap_ne_center hR.ne')
      have h4 : Continuous fun p : ball x₀ (ε / 2) × ℝ => (p.1 : E) + circleMap 0 R p.2 • d :=
        (continuous_subtype_val.comp continuous_fst).add (hc.smul continuous_const)
      have h3 : Continuous fun p : ball x₀ (ε / 2) × ℝ => f ((p.1 : E) + circleMap 0 R p.2 • d) := by
        refine hf.continuousOn.comp_continuous h4 fun p => ?_
        refine hmem _ p.1.2 _ ?_
        rw [norm_circleMap_zero, abs_of_pos hR]
      exact h1.smul (h2.smul h3)
    exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hF 0 (2 * π)
  have hw : ContinuousWithinAt (fun x => fderiv ℂ f x d) (ball x₀ (ε / 2)) x₀ :=
    (hcont.congr heq) x₀ (mem_ball_self (by positivity))
  exact (hw.continuousAt (ball_mem_nhds _ (by positivity))).continuousWithinAt

/-- **complex differentiable on an open set ⇒ `C¹`** (finite-dimensional source) -/
theorem holo_contDiffOn [FiniteDimensional ℂ E] {U : Set E} (hU : IsOpen U) {f : E → F}
    (hf : DifferentiableOn ℂ f U) : ContDiffOn ℂ 1 f U := by
  rw [show (1 : WithTop ℕ∞) = 0 + 1 from rfl, contDiffOn_succ_iff_fderiv_of_isOpen hU]
  refine ⟨hf, fun h => absurd h (by decide), ?_⟩
  rw [contDiffOn_zero]
  exact (continuousOn_clm_apply).2 fun d => continuousOn_fderiv_apply hU hf d

theorem holo_contDiffAt [FiniteDimensional ℂ E] {U : Set E} (hU : IsOpen U) {f : E → F}
    (hf : DifferentiableOn ℂ f U) {x : E} (hx : x ∈ U) : ContDiffAt ℂ 1 f x :=
  (holo_contDiffOn hU hf).contDiffAt (hU.mem_nhds hx)

end S3.CZ
