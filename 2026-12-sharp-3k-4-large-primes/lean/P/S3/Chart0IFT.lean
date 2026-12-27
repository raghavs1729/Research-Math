import P.S3.Chart0Holo
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff

/-!
# S3/Chart0IFT — a holomorphic implicit function theorem with parameters

`Ψ : P × X → X` complex-differentiable on an open neighbourhood of `(p₀, x₀)` (finite-dimensional spaces),
`Ψ (p₀, x₀) = 0`, the partial derivative in `x` injective at `(p₀, x₀)`. Then near `p₀` there is a
complex-differentiable `u` with `u p₀ = x₀` and `Ψ (p, u p) = 0` (`implicit_holo`). Proof: the inverse function
theorem (`ContDiffAt.to_localInverse`) for `(p, x) ↦ (p, Ψ (p, x))`, which is `C¹` by `holo_contDiffAt`.
-/

open Set Filter Topology

noncomputable section

namespace S3.CZ

variable {P X : Type*} [NormedAddCommGroup P] [NormedSpace ℂ P] [FiniteDimensional ℂ P]
  [NormedAddCommGroup X] [NormedSpace ℂ X] [FiniteDimensional ℂ X]

theorem implicit_holo_uniq {W : Set (P × X)} (hW : IsOpen W) {Ψ : P × X → X} (hΨ : DifferentiableOn ℂ Ψ W)
    {p₀ : P} {x₀ : X} (h₀ : (p₀, x₀) ∈ W) (hz : Ψ (p₀, x₀) = 0)
    (hinj : ∀ dx : X, fderiv ℂ Ψ (p₀, x₀) (0, dx) = 0 → dx = 0) :
    ∃ N ∈ 𝓝 p₀, ∃ u : P → X, DifferentiableOn ℂ u N ∧ u p₀ = x₀ ∧ (∀ p ∈ N, Ψ (p, u p) = 0) ∧
      ∃ S : Set (P × X), IsOpen S ∧ (∀ p ∈ N, (p, u p) ∈ S) ∧
        ∀ p ∈ N, ∀ x, (p, x) ∈ S → Ψ (p, x) = 0 → x = u p := by
  classical
  haveI : CompleteSpace P := FiniteDimensional.complete ℂ P
  haveI : CompleteSpace X := FiniteDimensional.complete ℂ X
  set F : P × X → P × X := fun z => (z.1, Ψ z)
  have hFd : DifferentiableOn ℂ F W := fun z hz =>
    (differentiableWithinAt_fst.prodMk (hΨ z hz))
  have hFc : ContDiffAt ℂ 1 F (p₀, x₀) := holo_contDiffAt hW hFd h₀
  have hΨd : HasFDerivAt Ψ (fderiv ℂ Ψ (p₀, x₀)) (p₀, x₀) :=
    ((hΨ _ h₀).differentiableAt (hW.mem_nhds h₀)).hasFDerivAt
  set f' : (P × X) →L[ℂ] (P × X) := (ContinuousLinearMap.fst ℂ P X).prod (fderiv ℂ Ψ (p₀, x₀))
  have hF' : HasFDerivAt F f' (p₀, x₀) := hasFDerivAt_fst.prodMk hΨd
  have hinj' : Function.Injective (f' : (P × X) →ₗ[ℂ] (P × X)) := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    rintro ⟨dp, dx⟩ h
    have h1 := congrArg Prod.fst h
    have h2 := congrArg Prod.snd h
    simp only [f', ContinuousLinearMap.coe_coe, ContinuousLinearMap.prod_apply,
      ContinuousLinearMap.coe_fst', Prod.fst_zero, Prod.snd_zero] at h1 h2
    subst h1
    rw [hinj dx h2]; rfl
  set e : (P × X) ≃L[ℂ] (P × X) :=
    (LinearEquiv.ofInjectiveEndo (f' : (P × X) →ₗ[ℂ] (P × X)) hinj').toContinuousLinearEquiv
  have he : (e : (P × X) →L[ℂ] (P × X)) = f' := by
    ext z <;> rfl
  have hF'' : HasFDerivAt F (e : (P × X) →L[ℂ] (P × X)) (p₀, x₀) := by rw [he]; exact hF'
  have hn : (1 : WithTop ℕ∞) ≠ 0 := by decide
  set φ := hFc.toOpenPartialHomeomorph F hF'' hn
  have hsymm : ContDiffAt ℂ 1 φ.symm (F (p₀, x₀)) := hFc.to_localInverse hF'' hn
  have hF0 : F (p₀, x₀) = (p₀, 0) := by simp [F, hz]
  rw [hF0] at hsymm
  have htgt : (p₀, (0 : X)) ∈ φ.target := by
    rw [← hF0]; exact hFc.image_mem_toOpenPartialHomeomorph_target hF'' hn
  have hsrc : (p₀, x₀) ∈ φ.source := hFc.mem_toOpenPartialHomeomorph_source hF'' hn
  have hev : ∀ᶠ y in 𝓝 (p₀, (0 : X)), y ∈ φ.target ∧ DifferentiableAt ℂ φ.symm y := by
    filter_upwards [φ.open_target.mem_nhds htgt, hsymm.eventually (by decide)] with y hy1 hy2
    exact ⟨hy1, hy2.differentiableAt (by decide)⟩
  have hcont : Continuous fun p : P => (p, (0 : X)) := continuous_id.prodMk continuous_const
  have hev' : ∀ᶠ p in 𝓝 p₀, (p, (0 : X)) ∈ φ.target ∧ DifferentiableAt ℂ φ.symm (p, 0) :=
    hcont.continuousAt.eventually hev
  have hfst : ∀ p, (p, (0 : X)) ∈ φ.target → (φ.symm (p, 0)).1 = p := by
    intro p hp
    have h := φ.right_inv hp
    simp only [φ, ContDiffAt.toOpenPartialHomeomorph_coe] at h
    exact congrArg Prod.fst h
  have hpair : ∀ p, (p, (0 : X)) ∈ φ.target → φ.symm (p, 0) = (p, (φ.symm (p, 0)).2) := fun p hp =>
    Prod.ext (hfst p hp) rfl
  refine ⟨{p | (p, (0 : X)) ∈ φ.target ∧ DifferentiableAt ℂ φ.symm (p, 0)}, hev',
    fun p => (φ.symm (p, 0)).2, ?_, ?_, ?_, φ.source, φ.open_source, ?_, ?_⟩
  · intro p hp
    exact (differentiableAt_snd.comp p (hp.2.comp p
      (differentiableAt_id.prodMk (differentiableAt_const _)))).differentiableWithinAt
  · have := φ.left_inv hsrc
    simp only [φ, ContDiffAt.toOpenPartialHomeomorph_coe] at this
    rw [hF0] at this
    simp only [φ]
    rw [this]
  · intro p hp
    have h := φ.right_inv hp.1
    simp only [φ, ContDiffAt.toOpenPartialHomeomorph_coe] at h
    have h2 := congrArg Prod.snd h
    simp only [F] at h2
    rw [hpair p hp.1] at h2
    exact h2
  · intro p hp
    have := φ.map_target hp.1
    rw [hpair p hp.1] at this
    exact this
  · intro p hp x hx hΨx
    have h1 : φ (p, x) = (p, 0) := by
      simp only [φ, ContDiffAt.toOpenPartialHomeomorph_coe, F, hΨx]
    have h2 : φ.symm (p, 0) ∈ φ.source := φ.map_target hp.1
    have h3 : φ (φ.symm (p, 0)) = (p, 0) := φ.right_inv hp.1
    have := φ.injOn hx h2 (h1.trans h3.symm)
    show x = (φ.symm (p, 0)).2
    rw [← this]

theorem implicit_holo {W : Set (P × X)} (hW : IsOpen W) {Ψ : P × X → X} (hΨ : DifferentiableOn ℂ Ψ W)
    {p₀ : P} {x₀ : X} (h₀ : (p₀, x₀) ∈ W) (hz : Ψ (p₀, x₀) = 0)
    (hinj : ∀ dx : X, fderiv ℂ Ψ (p₀, x₀) (0, dx) = 0 → dx = 0) :
    ∃ N ∈ 𝓝 p₀, ∃ u : P → X, DifferentiableOn ℂ u N ∧ u p₀ = x₀ ∧ ∀ p ∈ N, Ψ (p, u p) = 0 := by
  obtain ⟨N, hN, u, h1, h2, h3, -⟩ := implicit_holo_uniq hW hΨ h₀ hz hinj
  exact ⟨N, hN, u, h1, h2, h3⟩

end S3.CZ
