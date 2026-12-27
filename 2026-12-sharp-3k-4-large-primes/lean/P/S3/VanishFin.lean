import P.Curve.GermHeight

/-!
# L2, L3 and the identity theorem on any finite-dimensional complex space (B3.8)

The library facts `CirclePlan.Curve.vanishingIdealPrime` (L2), `exists_irreducible_vanishingIdeal` (L3 with M9)
and `eqOn_zero_of_preconnected` are stated on `Fin k → ℂ`; here they are transported along a continuous linear
equivalence to an arbitrary finite-dimensional normed space `E'`.
-/

open MvPolynomial Filter Topology

noncomputable section

namespace S3

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℂ E'] [FiniteDimensional ℂ E']

/-- the coordinates of `E'` -/
def finEquiv (E' : Type*) [NormedAddCommGroup E'] [NormedSpace ℂ E'] [FiniteDimensional ℂ E'] :
    E' ≃L[ℂ] (Fin (Module.finrank ℂ E') → ℂ) :=
  ContinuousLinearEquiv.ofFinrankEq (Module.finrank_fin_fun ℂ).symm

variable {U : Set E'}

theorem transport_open (hU : IsOpen U) : IsOpen ((finEquiv E').symm ⁻¹' U) :=
  hU.preimage (finEquiv E').symm.continuous

theorem transport_preconnected (hU : IsPreconnected U) : IsPreconnected ((finEquiv E').symm ⁻¹' U) := by
  have : (finEquiv E').symm ⁻¹' U = finEquiv E' '' U := by
    ext y; constructor
    · intro hy; exact ⟨_, hy, (finEquiv E').apply_symm_apply y⟩
    · rintro ⟨x, hx, rfl⟩; simpa using hx
  rw [this]; exact hU.image _ (finEquiv E').continuous.continuousOn

theorem transport_image {σ : Type*} (φ : E' → σ → ℂ) :
    (φ ∘ (finEquiv E').symm) '' ((finEquiv E').symm ⁻¹' U) = φ '' U := by
  ext y; constructor
  · rintro ⟨x, hx, rfl⟩; exact ⟨_, hx, rfl⟩
  · rintro ⟨x, hx, rfl⟩; exact ⟨finEquiv E' x, by simpa using hx, by simp⟩

theorem transport_diff {F' : Type*} [NormedAddCommGroup F'] [NormedSpace ℂ F'] {φ : E' → F'}
    (hφ : DifferentiableOn ℂ φ U) : DifferentiableOn ℂ (φ ∘ (finEquiv E').symm) ((finEquiv E').symm ⁻¹' U) :=
  hφ.comp (finEquiv E').symm.differentiable.differentiableOn fun _ h => h

/-- **L2** on `E'` -/
theorem vanishingIdeal_isPrime' {σ : Type} [Fintype σ] {φ : E' → σ → ℂ} (hU : IsOpen U)
    (hUc : IsPreconnected U) (hne : U.Nonempty) (hφ : DifferentiableOn ℂ φ U) :
    (vanishingIdeal ℂ (φ '' U) : Ideal (MvPolynomial σ ℂ)).IsPrime := by
  rw [← transport_image]
  obtain ⟨x, hx⟩ := hne
  exact CirclePlan.Curve.vanishingIdealPrime _ σ _ _ (transport_open hU) (transport_preconnected hUc)
    ⟨finEquiv E' x, by simpa using hx⟩ (transport_diff hφ)

/-- the identity theorem on `E'` -/
theorem eqOn_zero' {h : E' → ℂ} (hU : IsOpen U) (hUc : IsPreconnected U) (hh : DifferentiableOn ℂ h U)
    {q : E'} (hq : q ∈ U) (hq0 : h =ᶠ[𝓝 q] 0) : ∀ u ∈ U, h u = 0 := by
  intro u hu
  have h1 := CirclePlan.Curve.eqOn_zero_of_preconnected (transport_open hU) (transport_preconnected hUc)
    (transport_diff hh) (q := finEquiv E' q) (by simpa using hq) (by
      have hc : Tendsto (finEquiv E').symm (𝓝 (finEquiv E' q)) (𝓝 q) := by
        have := (finEquiv E').symm.continuous.tendsto (finEquiv E' q)
        simpa using this
      exact hq0.comp_tendsto hc) (finEquiv E' u) (by simpa using hu)
  simpa using h1

/-- **L3 with M9** on `E'`: one irreducible equation -/
theorem exists_irreducible_vanishingIdeal' {σ : Type} [Fintype σ] {φ : E' → σ → ℂ} (hU : IsOpen U)
    (hUc : IsPreconnected U) (hφ : DifferentiableOn ℂ φ U) {x₀ : E'} (hx₀ : x₀ ∈ U)
    (hr : Module.finrank ℂ (LinearMap.range (fderiv ℂ φ x₀ : E' →ₗ[ℂ] σ → ℂ)) + 1 = Fintype.card σ)
    {p : MvPolynomial σ ℂ} (hp0 : p ≠ 0) (hp : ∀ x ∈ U, eval (φ x) p = 0) :
    ∃ f : MvPolynomial σ ℂ, Irreducible f ∧ vanishingIdeal ℂ (φ '' U) = Ideal.span {f} := by
  rw [← transport_image]
  set e := finEquiv E'
  have hd : fderiv ℂ (φ ∘ e.symm) (e x₀) = (fderiv ℂ φ x₀).comp (e.symm : _ →L[ℂ] E') := by
    have h1 : DifferentiableAt ℂ φ (e.symm (e x₀)) := by
      rw [e.symm_apply_apply]; exact hφ.differentiableAt (hU.mem_nhds hx₀)
    rw [fderiv_comp _ h1 e.symm.differentiableAt, e.symm_apply_apply, e.symm.fderiv]
  refine CirclePlan.Curve.exists_irreducible_vanishingIdeal (transport_open hU) (transport_preconnected hUc)
    (transport_diff hφ) (x₀ := e x₀) (by simpa using hx₀) ?_ hp0 fun x hx => hp _ hx
  rw [hd]
  have h2 : LinearMap.range ((fderiv ℂ φ x₀).comp e.symm.toContinuousLinearMap).toLinearMap =
      LinearMap.range (fderiv ℂ φ x₀ : E' →ₗ[ℂ] σ → ℂ) := by
    rw [ContinuousLinearMap.toLinearMap_comp, LinearMap.range_comp_of_range_eq_top]
    exact LinearMap.range_eq_top.2 e.symm.surjective
  rw [h2]; exact hr


end S3
