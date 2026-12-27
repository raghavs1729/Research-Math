import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Analytic.IsolatedZeros

/-!
# S3/Chart0Ident — identity theorem for complex-differentiable functions on convex open sets

Along the complex line through two points the restriction is analytic in one variable (Mathlib), so a
complex-differentiable function on a convex open set vanishing near one point vanishes everywhere
(`eq_zero_of_convex`); hence it is nonzero somewhere in every nonempty open subset unless identically zero
(`exists_ne_zero_of_convex`).
-/

open Set Filter Topology

noncomputable section

namespace S3.CZ

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

theorem eq_zero_of_convex {U : Set E} (hU : IsOpen U) (hc : Convex ℝ U) {f : E → ℂ}
    (hf : DifferentiableOn ℂ f U) {x₀ : E} (hx₀ : x₀ ∈ U) (h0 : f =ᶠ[𝓝 x₀] 0) {x : E} (hx : x ∈ U) :
    f x = 0 := by
  set L : ℂ → E := fun z => x₀ + z • (x - x₀) with hL
  have hLc : Continuous L := continuous_const.add (continuous_id.smul continuous_const)
  set V := L ⁻¹' U
  have hV : IsOpen V := hU.preimage hLc
  have hVc : Convex ℝ V := by
    intro a ha b hb s t hs ht hst
    show L (s • a + t • b) ∈ U
    have e : L (s • a + t • b) = s • L a + t • L b := by
      simp only [hL, smul_add, add_smul, smul_assoc]
      rw [show s • x₀ + s • (a • (x - x₀)) + (t • x₀ + t • (b • (x - x₀))) =
        (s + t) • x₀ + (s • (a • (x - x₀)) + t • (b • (x - x₀))) by rw [add_smul]; abel, hst, one_smul]
    rw [e]; exact hc ha hb hs ht hst
  have hLd : Differentiable ℂ L := (differentiable_const _).add (differentiable_id.smul_const _)
  have hg : DifferentiableOn ℂ (f ∘ L) V := hf.comp hLd.differentiableOn (fun z hz => hz)
  have ha : AnalyticOnNhd ℂ (f ∘ L) V := hg.analyticOnNhd hV
  have hL0 : L 0 = x₀ := by simp [hL]
  have h0' : (f ∘ L) =ᶠ[𝓝 0] 0 := by
    have := hLc.continuousAt (x := (0 : ℂ))
    rw [ContinuousAt, hL0] at this
    exact this.eventually h0
  have hV0 : (0 : ℂ) ∈ V := by show L 0 ∈ U; rw [hL0]; exact hx₀
  have hz := ha.eqOn_zero_of_preconnected_of_eventuallyEq_zero hVc.isPreconnected hV0 h0'
  have h1 : (1 : ℂ) ∈ V := by show L 1 ∈ U; simpa [hL] using hx
  have := hz h1
  simpa [hL] using this

/-- a complex-differentiable function on a convex open set, nonzero at one point, is nonzero somewhere in every
nonempty open subset -/
theorem exists_ne_zero_of_convex {U : Set E} (hU : IsOpen U) (hc : Convex ℝ U) {f : E → ℂ}
    (hf : DifferentiableOn ℂ f U) {x₁ : E} (hx₁ : x₁ ∈ U) (hf1 : f x₁ ≠ 0) {O : Set E} (hO : IsOpen O)
    {x₀ : E} (hx₀ : x₀ ∈ O ∩ U) : ∃ x ∈ O ∩ U, f x ≠ 0 := by
  by_contra h
  push Not at h
  have h0 : f =ᶠ[𝓝 x₀] 0 := by
    filter_upwards [(hO.inter hU).mem_nhds hx₀] with x hx using h x hx
  exact hf1 (eq_zero_of_convex hU hc hf hx₀.2 h0 hx₁)

end S3.CZ
