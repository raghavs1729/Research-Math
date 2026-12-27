import P.Bridge.Assemble.Main
import P.Bridge.Assemble.LowDensityProof

/-!
# The final glue: the paper's Theorem C

Paper (`paper-large/main.tex`, Theorem C): there is `p₀` such that Conjecture 1.2 of arXiv:2402.15028, with both
corrections, holds for every prime `p ≥ p₀`. In Lean this is `BridgePlan.LargePrimeTheorem`
(`∃ P0, ∀ p prime, P0 ≤ p → LowDensity.Conjecture12 p`; `Bridge/Statement.lean` has the comparison with the source).

`theoremC_of` derives it from `CircleTheorem` (circle side: `Circle.Assemble.circle_of`), `QuarterTheoremSmall`
in either of its two verbatim-equal copies (circle side: `quarter_of` gives the `CirclePlan` one) and the empty structure
`H`. The low-density theorems are proved (`lowDensityHyps`, `LowDensityProof.lean`).
-/

namespace BridgePlan.Assemble

/-- The two copies of the quarter statement are the same proposition. -/
theorem quarterSmall_copies : CirclePlan.QuarterTheoremSmall = BridgePlan.QuarterTheoremSmall := rfl

/-- **Theorem C** from the circle theorems and the empty structure. -/
theorem theoremC_of (H : OpenHyps) (hC : CirclePlan.CircleTheorem)
    (hQ : CirclePlan.QuarterTheoremSmall) : LargePrimeTheorem :=
  bridge_small_of lowDensityHyps H hC hQ

/-- The same, unfolded to the statement of the paper. -/
theorem theoremC_of' (H : OpenHyps) (hC : CirclePlan.CircleTheorem)
    (hQ : CirclePlan.QuarterTheoremSmall) :
    ∃ p₀ : ℕ, ∀ (p : ℕ) (hp : p.Prime), p₀ ≤ p → haveI : Fact p.Prime := ⟨hp⟩
      ∀ A B : Finset (ZMod p), LowDensity.Hyp A B → LowDensity.Concl A B :=
  theoremC_of H hC hQ

/-- **Theorem C** from the two circle theorems alone (no field is left). -/
theorem theoremC_final (hC : CirclePlan.CircleTheorem) (hQ : CirclePlan.QuarterTheoremSmall) :
    LargePrimeTheorem :=
  theoremC_of ⟨⟩ hC hQ

end BridgePlan.Assemble
