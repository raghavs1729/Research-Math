import Mathlib

/-!
# M10 (first part): the analytic (holomorphic) implicit function theorem

MISSING M10; BLUEPRINT-35 C1 (focallocus.md l.43–45, positiveorbit.md l.269–270, activepotential.md
l.95–96, activelog.md l.107–109, graphroots.md l.89–90, 105–115, focalroots.md l.143–147);
BLUEPRINT-QUARTER C12 ("an analytic IFT with a parameter `t`"; the parameter is part of `E₁`).

mathlib has the `C^n` implicit function theorem over `ℝ` or `ℂ` (`ContDiffAt.implicitFunction`,
`Analysis/Calculus/ImplicitContDiff.lean`). With `n = ω` (`C^ω` = analytic, `AnalyticAt.contDiffAt`,
`ContDiffAt.analyticAt`) it gives the analytic version directly; over `ℂ` analytic = holomorphic.

`CirclePlan.Poly.analytic_implicit_function`: if `f : E₁ × E₂ → F` is analytic at `u` and
`y ↦ f'(0, y)` is invertible, there is `ψ` analytic at `u₁` with `ψ u₁ = u₂`, `f (x, ψ x) = f u`
near `u₁`, and near `u` the level set `f = f u` is exactly the graph of `ψ` (uniqueness).
-/

open scoped Topology ContDiff

namespace CirclePlan.Poly

variable {𝕜 : Type*} [RCLike 𝕜]
  {E₁ : Type*} [NormedAddCommGroup E₁] [NormedSpace 𝕜 E₁] [CompleteSpace E₁]
  {E₂ : Type*} [NormedAddCommGroup E₂] [NormedSpace 𝕜 E₂] [CompleteSpace E₂]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F] [CompleteSpace F]

/-- **Analytic implicit function theorem.** -/
theorem analytic_implicit_function {f : E₁ × E₂ → F} {u : E₁ × E₂} (hf : AnalyticAt 𝕜 f u)
    (hinv : (fderiv 𝕜 f u ∘L ContinuousLinearMap.inr 𝕜 E₁ E₂).IsInvertible) :
    ∃ ψ : E₁ → E₂, ψ u.1 = u.2 ∧ AnalyticAt 𝕜 ψ u.1 ∧
      (∀ᶠ x in 𝓝 u.1, f (x, ψ x) = f u) ∧
      (∀ᶠ v in 𝓝 u, f v = f u ↔ ψ v.1 = v.2) := by
  have cdf : ContDiffAt 𝕜 ω f u := hf.contDiffAt
  have pn : (ω : WithTop ℕ∞) ≠ 0 := by simp
  refine ⟨cdf.implicitFunction pn hinv, cdf.implicitFunction_apply_self pn hinv,
    (cdf.contDiffAt_implicitFunction pn hinv).analyticAt,
    cdf.eventually_apply_implicitFunction pn hinv,
    cdf.eventually_apply_eq_iff_implicitFunction pn hinv⟩

end CirclePlan.Poly
