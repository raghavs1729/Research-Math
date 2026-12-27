import P.Circle.Generic
import Mathlib

/-!
# M8 / U18: specialization of generic statements and the analytic-to-algebraic transfer

MISSING M8, UNCLEAR U18. Conventions of `P/Circle/Generic.lean` (`Circle.Generically`).

* `CirclePlan.Poly.eq_zero_of_eval_eq_zero_on_open` (**U18**): a polynomial over a nontrivially normed
  field (`ℝ`, `ℂ`) vanishing on a nonempty open subset of `𝕜^σ` (`σ` finite) is zero. Hence an algebraic
  identity holding on a nonempty open set of `ℂ^n` in the usual topology holds identically
  (`eq_of_eval_eq_on_open`), and the restriction map from polynomials to germs at any point is
  injective — the embedding of `ℂ[x]` (and so of `ℂ(x)`) into germs used at activelines.md l.86–93.
* `Circle.Generically.exists`: over an infinite field a generic property holds somewhere.
* `Circle.Generically.exists_mem_open`: over `ℝ` or `ℂ` a generic property holds at some point of any
  nonempty open set ("generic points are dense").

Proof of U18: an open set contains a box `∏ ball(x_i, ε)` (`ball_pi`); balls are infinite
(`infinite_of_mem_nhds`); a polynomial vanishing on a box with infinite sides is zero
(`MvPolynomial.funext_set`).
-/

open MvPolynomial

namespace CirclePlan.Poly

variable {𝕜 σ : Type*} [NontriviallyNormedField 𝕜] [Fintype σ]

/-- **U18.** A polynomial vanishing on a nonempty open set is zero. -/
theorem eq_zero_of_eval_eq_zero_on_open (p : MvPolynomial σ 𝕜) {U : Set (σ → 𝕜)}
    (hU : IsOpen U) (hne : U.Nonempty) (h : ∀ x ∈ U, eval x p = 0) : p = 0 := by
  obtain ⟨x, hx⟩ := hne
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hU x hx
  have hbox : Set.pi Set.univ (fun i => Metric.ball (x i) ε) ⊆ U := by
    rw [← ball_pi x hε]; exact hball
  refine funext_set (fun i => Metric.ball (x i) ε)
    (fun i => infinite_of_mem_nhds (x i) (Metric.ball_mem_nhds (x i) hε)) ?_
  intro y hy
  rw [h y (hbox hy), map_zero]

/-- **U18**, identity form: two polynomials agreeing on a nonempty open set are equal. -/
theorem eq_of_eval_eq_on_open {p q : MvPolynomial σ 𝕜} {U : Set (σ → 𝕜)} (hU : IsOpen U)
    (hne : U.Nonempty) (h : ∀ x ∈ U, eval x p = eval x q) : p = q :=
  sub_eq_zero.mp (eq_zero_of_eval_eq_zero_on_open (p - q) hU hne fun x hx => by
    rw [map_sub, h x hx, sub_self])

/-- **U18**, germ form: polynomials that agree near a point are equal. -/
theorem eq_of_eventuallyEq {p q : MvPolynomial σ 𝕜} {x : σ → 𝕜}
    (h : (fun y => eval y p) =ᶠ[nhds x] fun y => eval y q) : p = q := by
  obtain ⟨s, hs, hpq⟩ := Filter.eventuallyEq_iff_exists_mem.mp h
  obtain ⟨U, hUs, hU, hxU⟩ := mem_nhds_iff.mp hs
  exact eq_of_eval_eq_on_open hU ⟨x, hxU⟩ fun y hy => hpq (hUs hy)

end CirclePlan.Poly

namespace Circle

open MvPolynomial

/-- Over an infinite field, a generic property holds at some point. -/
theorem Generically.exists_inf {σ K : Type*} [Field K] [Infinite K] {P : (σ → K) → Prop}
    (h : Generically P) : ∃ x, P x := by
  obtain ⟨p, hp, hP⟩ := h
  by_contra hne
  push Not at hne
  apply hp
  apply MvPolynomial.funext
  intro x
  rw [map_zero]
  by_contra hx
  exact hne x (hP x hx)

/-- Over `ℝ` or `ℂ` (any nontrivially normed field), a generic property holds at a point of every
nonempty open set. -/
theorem Generically.exists_mem_open {σ 𝕜 : Type*} [NontriviallyNormedField 𝕜] [Fintype σ]
    {P : (σ → 𝕜) → Prop} (h : Generically P) {U : Set (σ → 𝕜)} (hU : IsOpen U)
    (hne : U.Nonempty) : ∃ x ∈ U, P x := by
  obtain ⟨p, hp, hP⟩ := h
  by_contra hno
  push Not at hno
  apply hp
  refine CirclePlan.Poly.eq_zero_of_eval_eq_zero_on_open p hU hne fun x hx => ?_
  by_contra h0
  exact hno x hx (hP x h0)

end Circle
