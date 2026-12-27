import P.Circle.S3Defs
import P.Circle.LineStatements
import P.Circle.PositivePlane

/-!
# Circle/S3Statements — statements of PROOF.md §3 (BLUEPRINT-35 B3.1–B3.18)

Named hypotheses: `UnitaryRankBound`, `StripTheorem`, and the
outputs of earlier layers passed as arguments (`IsLineResponse`, claim (4) through `hb4`).

**B3.11–B3.16 (U17).** The positive plane `𝒰_Q` is now the concrete `Trio.posPlane` of
`PositivePlane.lean` (sections of the twisted bundle `ℋ_Q(−k·∞)` of fielddescent.md, in the variables
`x`, descended along `z = T^Q`). `positivePlane_orbit` states its properties in U17's form
`∃ Q₀ ∀ Q ≥ Q₀` with one orbit `Δ` independent of `Q`. (An earlier version asserted only the existence
of some family with these properties.)
-/

open Matrix Module Classical

noncomputable section

namespace Circle

variable {m₁ m₂ m₃ : ℕ}

/-- the properties of a focal chart claimed in B3.1 (focallocus.md l.12–56) -/
def IsFocalChart (T : Trio m₁ m₂ m₃) (Rsp : SeparatedResponse m₁ m₂ m₃)
    (G : FocalChart m₁ m₂ m₃) : Prop :=
  G.v₀ ∈ (zeroSum : Submodule ℂ (Idx m₁ m₂ m₃ → ℂ)) ∧ 0 < G.ε ∧ 0 < G.ρ ∧
  DifferentiableOn ℂ (fun tv : ℂ × (Idx m₁ m₂ m₃ → ℂ) => G.p tv.1 tv.2)
    (Metric.ball 0 G.ε ×ˢ Metric.ball G.v₀ G.ρ) ∧
  (∀ v, ‖v - G.v₀‖ < G.ρ → ∀ l, G.p 0 v l = -Rsp.F l v) ∧
  (∀ t v, 0 < ‖t‖ → ‖t‖ < G.ε → v ∈ (zeroSum : Submodule ℂ (Idx m₁ m₂ m₃ → ℂ)) →
      ‖v - G.v₀‖ < G.ρ → (T.Lt t (G.y t v)).rank = twoK T) ∧
  -- locality (B-3: the neighbourhood is part of the data)
  ∃ δ > 0, ∀ t y', 0 < ‖t‖ → ‖t‖ < G.ε → ‖y' - G.v₀‖ < δ → (T.Lt t y').rank ≤ twoK T →
      ∃ v ∈ (zeroSum : Submodule ℂ (Idx m₁ m₂ m₃ → ℂ)), ‖v - G.v₀‖ < G.ρ ∧ y' = G.y t v

/-- **B3.8** projected equations (positiveorbit.md l.259–277): each list has an irreducible,
Laurent-primitive, `x`-homogeneous equation cutting out the projected graph (U18 via M9). -/
abbrev projectedEquationsStatement : Prop :=
  ∀ {m₁ m₂ m₃ : ℕ} (hU : UnitaryRankBound) (hstrip : StripTheorem)
    (MM : MatchedMinimum m₁ m₂ m₃) (Rsp : SeparatedResponse m₁ m₂ m₃)
    (hR : IsLineResponse MM.T Rsp) (G : FocalChart m₁ m₂ m₃) (hG : IsFocalChart MM.T Rsp G),
    ∃ f : Fin 3 → MvPolynomial (ZX m₁ m₂ m₃) ℂ, ∀ l,
      IsProjEq (G.graphPoints MM.T) l (f l) ∧ Irreducible (f l) ∧ LaurentPrimitive (f l) ∧
        HomogX (f l)

/-- **B3.9(b)** individual tangency (gausstangent.md): on `f_l = 0`, at points of maximal contraction
rank, `d_{x_l} f_l` kills the kernel. -/
abbrev tangencyStatement : Prop :=
  ∀ {m₁ m₂ m₃ : ℕ} (hU : UnitaryRankBound) (hstrip : StripTheorem) (MM : MatchedMinimum m₁ m₂ m₃)
    (Rsp : SeparatedResponse m₁ m₂ m₃) (G : FocalChart m₁ m₂ m₃) (hG : IsFocalChart MM.T Rsp G)
    (f : Fin 3 → MvPolynomial (ZX m₁ m₂ m₃) ℂ) (hf : ∀ l, IsProjEq (G.graphPoints MM.T) l (f l))
    (l : Fin 3) (z : ℂ) (hz : z ≠ 0) (x : Idx m₁ m₂ m₃ → ℂ)
    (hzero : evalZX (z, x) (f l) = 0) (hrank : (contract (MM.T.tauZ z) x).rank = twoR MM.T)
    (h : Idx m₁ m₂ m₃ → ℂ) (hh : contract (MM.T.tauZ z) x *ᵥ h = 0),
    ∑ a ∈ Finset.univ.filter (fun a => listOf a = l),
      evalZX (z, x) (MvPolynomial.pderiv (some a) (f l)) * h a = 0

end Circle
