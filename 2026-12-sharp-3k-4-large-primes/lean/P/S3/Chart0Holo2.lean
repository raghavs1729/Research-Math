import P.S3.Chart0Holo

/-!
# S3/Chart0Holo2 — the derivative of a complex-differentiable map is complex-differentiable (finite dimension)

`holo_fderiv_differentiableOn`: hence `holo_contDiffOn_two` (`C²`).
-/

open Complex Metric Set Filter Topology Real

noncomputable section

namespace S3.CZ

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]

omit [CompleteSpace F] in
/-- in finite dimension, a family of CLMs is differentiable once all its applications are -/
theorem differentiableAt_clm_of_apply {g : E → E →L[ℂ] F} {x : E}
    (h : ∀ v, DifferentiableAt ℂ (fun y => g y v) x) : DifferentiableAt ℂ g x := by
  let e : (E →L[ℂ] F) ≃L[ℂ] Fin (Module.finrank ℂ E) → F :=
    ((ContinuousLinearEquiv.ofFinrankEq (Module.finrank_fin_fun ℂ).symm).arrowCongr
      (1 : F ≃L[ℂ] F)).trans (ContinuousLinearEquiv.piRing _)
  have : DifferentiableAt ℂ (e ∘ g) x := by
    refine differentiableAt_pi.2 fun i => ?_
    exact h _
  exact e.comp_differentiableAt_iff.1 this

theorem holo_fderiv_differentiableOn {U : Set E} (hU : IsOpen U) {f : E → F} (hf : DifferentiableOn ℂ f U) :
    DifferentiableOn ℂ (fderiv ℂ f) U := by
  intro x₀ hx₀
  refine (differentiableAt_clm_of_apply fun d => ?_).differentiableWithinAt
  have hC1 := holo_contDiffOn hU hf
  have hfd : ContinuousOn (fderiv ℂ f) U :=
    hC1.continuousOn_fderiv_of_isOpen hU le_rfl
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
  have hmem' : ∀ x ∈ ball x₀ (ε / 2), ∀ θ : ℝ, x + circleMap 0 R θ • d ∈ U := fun x hx θ =>
    hmem x hx _ (by rw [norm_circleMap_zero, abs_of_pos hR])
  have heq : ∀ x ∈ ball x₀ (ε / 2), fderiv ℂ f x d =
      (2 * π * I : ℂ)⁻¹ • ∮ z in C(0, R), (z ^ 2)⁻¹ • f (x + z • d) :=
    fun x hx => fderiv_apply_eq_circle hU hf d hR (hmem x hx)
  set G : E → ℝ → F := fun x θ =>
    deriv (circleMap 0 R) θ • ((circleMap 0 R θ) ^ 2)⁻¹ • f (x + circleMap 0 R θ • d) with hG
  have hGd : ∀ x ∈ ball x₀ (ε / 2), ∀ θ : ℝ, HasFDerivAt (fun y => G y θ)
      (deriv (circleMap 0 R) θ • ((circleMap 0 R θ) ^ 2)⁻¹ •
        fderiv ℂ f (x + circleMap 0 R θ • d)) x := by
    intro x hx θ
    have h1 : HasFDerivAt f (fderiv ℂ f (x + circleMap 0 R θ • d)) (x + circleMap 0 R θ • d) :=
      ((hf _ (hmem' x hx θ)).differentiableAt (hU.mem_nhds (hmem' x hx θ))).hasFDerivAt
    have h2 : HasFDerivAt (fun y : E => f (y + circleMap 0 R θ • d))
        (fderiv ℂ f (x + circleMap 0 R θ • d)) x := by
      exact (hasFDerivAt_comp_add_right (circleMap 0 R θ • d)).2 h1
    exact (h2.const_smul _).const_smul _
  have hc : Continuous fun p : E × ℝ => circleMap 0 R p.2 :=
    (continuous_circleMap 0 R).comp continuous_snd
  have hderiv : deriv (circleMap 0 R) = fun θ => circleMap 0 R θ * I := by
    funext θ; simp only [deriv_circleMap]
  have h1 : Continuous fun p : E × ℝ => deriv (circleMap 0 R) p.2 := by
    rw [hderiv]; exact hc.mul continuous_const
  have h2 : Continuous fun p : E × ℝ => ((circleMap 0 R p.2) ^ 2)⁻¹ :=
    (hc.pow 2).inv₀ fun p => pow_ne_zero 2 (circleMap_ne_center hR.ne')
  have h4 : Continuous fun p : E × ℝ => p.1 + circleMap 0 R p.2 • d :=
    continuous_fst.add (hc.smul continuous_const)
  have hmaps : MapsTo (fun p : E × ℝ => p.1 + circleMap 0 R p.2 • d)
      (ball x₀ (ε / 2) ×ˢ uIcc 0 (2 * π)) U := fun p hp => hmem' p.1 hp.1 p.2
  have hHas : HasFDerivAt (fun x => ∫ θ in (0 : ℝ)..2 * π, G x θ)
      (∫ θ in (0 : ℝ)..2 * π, fderiv ℂ (fun x ↦ G x θ) x₀) x₀ := by
    refine intervalIntegral.hasFDerivAt_integral_of_continuousOn_fderiv
      (ball_mem_nhds x₀ (show 0 < ε / 2 by positivity)) ?_ ?_ ?_
    · exact (h1.continuousOn.smul (h2.continuousOn.smul
        (hf.continuousOn.comp h4.continuousOn hmaps)))
    · intro θ _ x hx
      exact (hGd x hx θ).differentiableAt.differentiableWithinAt
    · have hcont : ContinuousOn (fun p : E × ℝ => deriv (circleMap 0 R) p.2 •
          ((circleMap 0 R p.2) ^ 2)⁻¹ • fderiv ℂ f (p.1 + circleMap 0 R p.2 • d))
          (ball x₀ (ε / 2) ×ˢ uIcc 0 (2 * π)) :=
        h1.continuousOn.smul (h2.continuousOn.smul (hfd.comp h4.continuousOn hmaps))
      refine hcont.congr fun p hp => ?_
      exact (hGd p.1 hp.1 p.2).fderiv
  have hdiff : DifferentiableAt ℂ (fun x => (2 * π * I : ℂ)⁻¹ • ∮ z in C(0, R), (z ^ 2)⁻¹ • f (x + z • d)) x₀ :=
    (hHas.differentiableAt).const_smul _
  refine hdiff.congr_of_eventuallyEq ?_
  filter_upwards [ball_mem_nhds x₀ (show 0 < ε / 2 by positivity)] with x hx
  exact heq x hx

end S3.CZ
