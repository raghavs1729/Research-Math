import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.Calculus.FDeriv.Measurable

/-!
# S45/AlgBranchHol — holomorphic functions of several variables have holomorphic derivatives (library)

`AlgBranch.holFDeriv`: the library fact `S3.HolFDeriv` (`P/S3/ChartNormalGen.lean`),
statement unfolded word for word. `AlgBranch.differentiableOn_fderiv`: the same for maps between finite-dimensional
complex normed spaces.

Proof. For `x` near `x₀` the Cauchy formula in one variable on the line `x + ℂ v` gives
`f'(x) v = (2πi)⁻¹ ∮_{|ζ| = r} ζ⁻² f(x + ζ v) dζ`. The right side is complex differentiable in `x` by differentiation
under the integral sign: `f` is Lipschitz near `x₀` (Schwarz lemma), and `ζ ↦ f'(x₀ + ζ v)` is measurable.
Reference: L. Hörmander, *An Introduction to Complex Analysis in Several Variables*, §2.2.
-/

open Metric Topology MeasureTheory Filter

noncomputable section

namespace Circle

namespace S45

namespace AlgBranch

variable {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [NormedAddCommGroup G] [NormedSpace ℂ G] [FiniteDimensional ℂ G]

omit [FiniteDimensional ℂ G] in
/-- a family of continuous linear maps is differentiable if all its values are -/
theorem differentiableAt_clm_of_apply {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] {L : X → E →L[ℂ] G}
    {x₀ : X} (h : ∀ v, DifferentiableAt ℂ (fun x => L x v) x₀) : DifferentiableAt ℂ L x₀ := by
  let e : (E →L[ℂ] G) ≃L[ℂ] Fin (Module.finrank ℂ E) → G :=
    ((ContinuousLinearEquiv.ofFinrankEq (Module.finrank_fin_fun ℂ).symm).arrowCongr
      (1 : G ≃L[ℂ] G)).trans (ContinuousLinearEquiv.piRing _)
  rw [← e.comp_differentiableAt_iff]
  exact differentiableAt_pi.2 fun i => h _

omit [FiniteDimensional ℂ E] [FiniteDimensional ℂ G] in
/-- near a point of `U`: a ball on which `f` is differentiable with bounded derivative -/
theorem exists_ball {f : E → G} {U : Set E} (hU : IsOpen U) (hf : DifferentiableOn ℂ f U) {x₀ : E}
    (hx₀ : x₀ ∈ U) : ∃ ρ > 0, ∃ C : ℝ, 0 ≤ C ∧ ∀ y ∈ ball x₀ (2 * ρ), DifferentiableAt ℂ f y ∧ ‖fderiv ℂ f y‖ ≤ C := by
  have h0 : ∀ᶠ y in 𝓝 x₀, y ∈ U ∧ ‖f y‖ < ‖f x₀‖ + 1 := (hU.eventually_mem hx₀).and
    ((hf.differentiableAt (hU.mem_nhds hx₀)).continuousAt.norm.eventually_lt_const (lt_add_one ‖f x₀‖))
  obtain ⟨R, hR, h⟩ := Metric.eventually_nhds_iff_ball.1 h0
  have hd : ∀ y ∈ ball x₀ R, DifferentiableAt ℂ f y := fun y hy => hf.differentiableAt (hU.mem_nhds (h y hy).1)
  refine ⟨R / 4, by positivity, (2 * (‖f x₀‖ + 1)) / (R / 2), by positivity, fun y hy => ?_⟩
  rw [mem_ball] at hy
  have hsub : ball y (R / 2) ⊆ ball x₀ R := ball_subset_ball' (by linarith)
  refine ⟨hd y (hsub (mem_ball_self (by positivity))), Complex.norm_fderiv_le_div_of_mapsTo_ball
    (fun w hw => (hd w (hsub hw)).differentiableWithinAt) (fun w hw => ?_) (by positivity)⟩
  rw [mem_closedBall, dist_eq_norm]
  have h1 := (h w (hsub hw)).2
  have h2 := (h y (hsub (mem_ball_self (by positivity)))).2
  linarith [norm_sub_le (f w) (f y)]

/-- differentiation under the integral sign for `∫ c(θ) f(x + h(θ)) dθ` -/
theorem differentiableAt_integral {f : E → G} {x₀ : E} {ρ C : ℝ} (hρ : 0 < ρ) (hC0 : 0 ≤ C)
    (hf : ∀ y ∈ ball x₀ (2 * ρ), DifferentiableAt ℂ f y ∧ ‖fderiv ℂ f y‖ ≤ C) {c : ℝ → ℂ} (hc : Continuous c)
    {h : ℝ → E} (hh : Continuous h) (hhρ : ∀ θ, ‖h θ‖ < ρ) (a b : ℝ) :
    DifferentiableAt ℂ (fun x => ∫ θ in a..b, c θ • f (x + h θ)) x₀ := by
  have : CompleteSpace G := FiniteDimensional.completeSpace ℂ G
  have : CompleteSpace E := FiniteDimensional.completeSpace ℂ E
  have : ProperSpace (E →L[ℂ] G) := FiniteDimensional.proper ℂ _
  borelize E
  have hmem : ∀ x ∈ ball x₀ ρ, ∀ θ, x + h θ ∈ ball x₀ (2 * ρ) := fun x hx θ => by
    rw [mem_ball, dist_eq_norm] at hx ⊢
    have h1 := norm_add_le (x - x₀) (h θ)
    rw [sub_add_eq_add_sub] at h1
    linarith [hhρ θ]
  have hcontF : ∀ x ∈ ball x₀ ρ, Continuous fun θ => c θ • f (x + h θ) := fun x hx =>
    hc.smul (continuous_iff_continuousAt.2 fun θ =>
      ContinuousAt.comp (f := fun θ => x + h θ) (hf _ (hmem x hx θ)).1.continuousAt
        (continuous_const.add hh).continuousAt)
  have hx₀ := mem_ball_self (x := x₀) hρ
  have hmeas : AEStronglyMeasurable (fun θ => c θ • fderiv ℂ f (x₀ + h θ))
      (volume.restrict (Set.uIoc a b)) := by
    have h1 : Measurable fun θ => fderiv ℂ f (x₀ + h θ) :=
      (measurable_fderiv ℂ f).comp (continuous_const.add hh).measurable
    exact (hc.stronglyMeasurable.smul h1.stronglyMeasurable).aestronglyMeasurable
  have hlip : ∀ θ, LipschitzOnWith (Real.nnabs (‖c θ‖ * C)) (fun x => c θ • f (x + h θ)) (ball x₀ ρ) := fun θ => by
    refine LipschitzOnWith.of_dist_le_mul fun x hx y hy => ?_
    have h1 := (convex_ball x₀ (2 * ρ)).norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℂ)
      (fun w hw => (hf w hw).1) (fun w hw => (hf w hw).2) (hmem y hy θ) (hmem x hx θ)
    rw [add_sub_add_right_eq_sub] at h1
    rw [dist_eq_norm, dist_eq_norm, ← smul_sub, norm_smul, Real.coe_nnabs, abs_of_nonneg (by positivity),
      mul_assoc]
    exact mul_le_mul_of_nonneg_left h1 (norm_nonneg _)
  have hder : ∀ θ, HasFDerivAt (fun x => c θ • f (x + h θ)) (c θ • fderiv ℂ f (x₀ + h θ)) x₀ := fun θ => by
    have h1 : HasFDerivAt (fun x => x + h θ) (ContinuousLinearMap.id ℂ E) x₀ := (hasFDerivAt_id x₀).add_const _
    have h2 := (hf _ (hmem x₀ hx₀ θ)).1.hasFDerivAt.comp x₀ h1
    rw [ContinuousLinearMap.comp_id] at h2
    exact h2.const_smul (c θ)
  exact (intervalIntegral.hasFDerivAt_integral_of_dominated_loc_of_lip (𝕜 := ℂ) (μ := volume)
    (F := fun x θ => c θ • f (x + h θ)) (F' := fun θ => c θ • fderiv ℂ f (x₀ + h θ))
    (bound := fun θ => ‖c θ‖ * C) (ball_mem_nhds x₀ hρ)
    (Filter.mem_of_superset (ball_mem_nhds x₀ hρ) fun x hx => (hcontF x hx).aestronglyMeasurable)
    ((hcontF x₀ hx₀).intervalIntegrable _ _) hmeas (Eventually.of_forall fun θ _ => hlip θ)
    ((hc.norm.mul continuous_const).intervalIntegrable _ _)
    (Eventually.of_forall fun θ _ => hder θ)).2.differentiableAt

omit [FiniteDimensional ℂ E] in
/-- the Cauchy formula on the line `x + ℂ v` -/
theorem fderiv_apply_eq_cderiv {f : E → G} {x v : E} {O : Set E} (hO : IsOpen O)
    (hf : ∀ y ∈ O, DifferentiableAt ℂ f y) {r : ℝ} (hr : 0 < r) (h : ∀ ζ : ℂ, ‖ζ‖ ≤ r → x + ζ • v ∈ O) :
    fderiv ℂ f x v = Complex.cderiv r (fun z : ℂ => f (x + z • v)) 0 := by
  have : CompleteSpace G := FiniteDimensional.completeSpace ℂ G
  have hline : ∀ z : ℂ, HasDerivAt (fun z : ℂ => x + z • v) v z := fun z => by
    simpa using ((hasDerivAt_id z).smul_const v).const_add x
  have hcont : Continuous fun z : ℂ => x + z • v :=
    continuous_iff_continuousAt.2 fun z => (hline z).continuousAt
  have hd : DifferentiableOn ℂ (fun z : ℂ => f (x + z • v)) ((fun z : ℂ => x + z • v) ⁻¹' O) := fun z hz =>
    ((hf _ hz).hasFDerivAt.comp_hasDerivAt z (hline z)).differentiableAt.differentiableWithinAt
  rw [Complex.cderiv_eq_deriv (hO.preimage hcont) hd hr fun z hz => h z (by simpa using hz)]
  have h0 : x + (0 : ℂ) • v = x := by rw [zero_smul, add_zero]
  have h2 := (hf _ (h 0 (by simpa using hr.le))).hasFDerivAt.comp_hasDerivAt (0 : ℂ) (hline 0)
  rw [h0] at h2
  exact h2.deriv.symm

/-- a directional derivative of a holomorphic map is holomorphic -/
theorem differentiableAt_fderiv_apply {f : E → G} {U : Set E} (hU : IsOpen U)
    (hf : DifferentiableOn ℂ f U) (v : E) {x₀ : E} (hx₀ : x₀ ∈ U) :
    DifferentiableAt ℂ (fun x => fderiv ℂ f x v) x₀ := by
  obtain ⟨ρ, hρ, C, hC0, hb⟩ := exists_ball hU hf hx₀
  have hv : 0 < ‖v‖ + 1 := by positivity
  obtain ⟨r, hr, hrv⟩ : ∃ r > 0, ∀ ζ : ℂ, ‖ζ‖ ≤ r → ‖ζ • v‖ < ρ := by
    refine ⟨ρ / (‖v‖ + 1), by positivity, fun ζ hζ => ?_⟩
    rw [norm_smul]
    rw [le_div_iff₀ hv] at hζ
    rcases (norm_nonneg ζ).eq_or_lt with h0 | h0
    · rw [← h0, zero_mul]; exact hρ
    · linarith
  let c : ℝ → ℂ := fun θ => deriv (circleMap 0 r) θ * ((circleMap 0 r θ - 0) ^ 2)⁻¹
  have hc : Continuous c := by
    refine Continuous.mul ?_ ((((continuous_circleMap 0 r).sub continuous_const).pow 2).inv₀ fun θ => ?_)
    · exact ((continuous_circleMap 0 r).mul continuous_const).congr fun θ => (deriv_circleMap 0 r θ).symm
    · simpa using circleMap_ne_center (c := 0) (θ := θ) hr.ne'
  have hcauchy : ∀ x ∈ ball x₀ ρ, fderiv ℂ f x v = (2 * Real.pi * Complex.I : ℂ)⁻¹ •
      ∫ θ in (0 : ℝ)..2 * Real.pi, c θ • f (x + circleMap 0 r θ • v) := fun x hx => by
    rw [fderiv_apply_eq_cderiv isOpen_ball (fun y hy => (hb y hy).1) hr fun ζ hζ => ?_]
    · simp only [Complex.cderiv, circleIntegral, c, smul_smul]
    · rw [mem_ball, dist_eq_norm] at hx ⊢
      have h1 := norm_add_le (x - x₀) (ζ • v)
      rw [sub_add_eq_add_sub] at h1
      linarith [hrv ζ hζ]
  have hint := differentiableAt_integral hρ hC0 hb hc
    ((continuous_circleMap 0 r).smul (continuous_const (y := v)))
    (fun θ => hrv _ (by simp [abs_of_pos hr])) 0 (2 * Real.pi)
  exact (hint.const_smul (2 * Real.pi * Complex.I : ℂ)⁻¹).congr_of_eventuallyEq
    (Filter.mem_of_superset (ball_mem_nhds x₀ hρ) hcauchy)

/-- **holomorphic maps between finite-dimensional spaces have holomorphic derivatives** -/
theorem differentiableOn_fderiv {f : E → G} {U : Set E} (hU : IsOpen U) (hf : DifferentiableOn ℂ f U) :
    DifferentiableOn ℂ (fderiv ℂ f) U := fun _ hx =>
  (differentiableAt_clm_of_apply fun v => differentiableAt_fderiv_apply hU hf v hx).differentiableWithinAt

/-- **`S3.HolFDeriv`**, word for word -/
theorem holFDeriv : ∀ (n : ℕ) (f : (Fin n → ℂ) → ℂ) (U : Set (Fin n → ℂ)), IsOpen U → DifferentiableOn ℂ f U →
    DifferentiableOn ℂ (fderiv ℂ f) U := fun _ _ _ hU hf => differentiableOn_fderiv hU hf

end AlgBranch

end S45

end Circle
