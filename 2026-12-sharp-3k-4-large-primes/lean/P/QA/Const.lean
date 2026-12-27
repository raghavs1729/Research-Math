import P.Fuchs.MaxPrinciple
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.Complex.Convex

/-!
# QA/Const — Q5, a bounded covariant is constant (w3-rank.tex `prop:w3-covariant`, constancy part;
quarter/unitary.md l.160–171)

**Statement (Q5, analytic core).** Let `V` be a complex inner product space (any strictly convex normed space)
and `g : ℂ → ℝ` locally the norm of a holomorphic map on `ℂ ∖ {0, 1}` and bounded near `0`, `1`, `∞` in the
logarithmic sense of `Fuchs.LogBoundedAt*` (this is what single-valuedness of `‖P(F_u)‖` under unitary
monodromy and the boundedness of `P(F)` at the three points give). Then every holomorphic `h` on a connected
open `U ⊆ ℂ ∖ {0, 1}` with `g = ‖h‖` on `U` is constant on `U`.

The source's "`P(F_u)` is one vector `C` on all branches" follows by applying this to the branches on the two
half-planes (connected) and to the local frames across the real axis; the invariance `ρ(g) C = C` is then the
comparison of branches (Q9).
-/

open Complex Set Filter Topology

namespace QA

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [StrictConvexSpace ℝ V]

/-- **Q5** -/
theorem const_of_punctures {g : ℂ → ℝ} (hg : Fuchs.LocallyNormHol V g {0, 1}ᶜ)
    (h0 : Fuchs.LogBoundedAtZero V g) (hinf : Fuchs.LogBoundedAtInfty V g)
    (h1 : Fuchs.LogBoundedAtOne V g) {U : Set ℂ} (hUo : IsOpen U) (hUc : IsPreconnected U)
    (hU : U ⊆ {0, 1}ᶜ) {h : ℂ → V} (hh : DifferentiableOn ℂ h U) (hgh : ∀ z ∈ U, g z = ‖h z‖)
    {c : ℂ} (hc : c ∈ U) : ∀ z ∈ U, h z = h c := by
  obtain ⟨C, hC⟩ := Fuchs.exists_const_of_punctures hg h0 hinf h1
  have hconst : ∀ z ∈ U, ‖h z‖ = C := fun z hz => by
    have hz' := hU hz
    simp only [mem_compl_iff, mem_insert_iff, mem_singleton_iff, not_or] at hz'
    rw [← hgh z hz, hC z hz'.1 hz'.2]
  have hmax : IsMaxOn (norm ∘ h) U c := fun z hz => by
    simp only [mem_ofPred_eq, Function.comp_apply, hconst z hz, hconst c hc, le_refl]
  intro z hz
  exact Complex.eqOn_of_isPreconnected_of_isMaxOn_norm hUc hUo hh hc hmax hz

/-- the two half-planes are connected open subsets of `ℂ ∖ {0, 1}` -/
theorem upper_sub : {z : ℂ | 0 < z.im} ⊆ ({0, 1}ᶜ : Set ℂ) := fun z hz => by
  simp only [mem_compl_iff, mem_insert_iff, mem_singleton_iff, not_or]
  constructor <;> rintro rfl <;> simp at hz

theorem lower_sub : {z : ℂ | z.im < 0} ⊆ ({0, 1}ᶜ : Set ℂ) := fun z hz => by
  simp only [mem_compl_iff, mem_insert_iff, mem_singleton_iff, not_or]
  constructor <;> rintro rfl <;> simp at hz

/-- **Q5 on a half-plane** -/
theorem const_upper {g : ℂ → ℝ} (hg : Fuchs.LocallyNormHol V g {0, 1}ᶜ)
    (h0 : Fuchs.LogBoundedAtZero V g) (hinf : Fuchs.LogBoundedAtInfty V g)
    (h1 : Fuchs.LogBoundedAtOne V g) {h : ℂ → V} (hh : DifferentiableOn ℂ h {z : ℂ | 0 < z.im})
    (hgh : ∀ z : ℂ, 0 < z.im → g z = ‖h z‖) : ∀ z : ℂ, 0 < z.im → h z = h I :=
  fun z hz => const_of_punctures hg h0 hinf h1 (isOpen_lt continuous_const continuous_im)
    (convex_halfSpace_im_gt 0).isPreconnected upper_sub hh hgh (by simp) z hz

end QA
