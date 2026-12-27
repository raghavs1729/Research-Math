import P.S45.TanGraphPtWire
import P.S3.GraphPtInputProved
import P.S3.Graph16Main

/-!
# S45/TanGraphFieldFinal — the field `tangentGraph` with B3.16 at points discharged

`tangentGraphInput_fieldL` (TanGraphPtWire.lean) with `S3.GPt.graphPtInput_proved` (B3.16 at points) and
`S3.G16.graphInput_proof` (the graph eigenform of Form 1). Named hypotheses left: `StripTheorem`,
`S3.GPt.BranchValExists`, `PolarGap` (B3.14 at the gap planes), claim (1) (`twoR = twoK + 2`), `ChartSepC S3.G`;
and the bound `2 m₃ + 1 ≤ L` in `IsPositiveActiveL` (see the finding in TanGraphPtWire.lean).
-/

open Circle

noncomputable section

namespace Circle

namespace S45

namespace TG

/-- **Theorem A, field `tangentGraph`**: B3.16 at points discharged -/
theorem tangentGraphInput_fieldL_proved (hstrip : StripTheorem) (hbr : _root_.S3.GPt.BranchValExists)
    (hPol : ∀ {m₁ m₂ m₃ : ℕ} (MM : MatchedMinimum m₁ m₂ m₃) (S3 : S3Data MM.T), _root_.S3.PolarGap MM S3.Rsp)
    (hc1 : ∀ {m₁ m₂ m₃ : ℕ} (MM : MatchedMinimum m₁ m₂ m₃), twoR MM.T = twoK MM.T + 2)
    (hsep : ∀ {m₁ m₂ m₃ : ℕ} (MM : MatchedMinimum m₁ m₂ m₃) (S3 : S3Data MM.T), ChartSepC S3.G) :
    ∀ {m₁ m₂ m₃ : ℕ} (MM : MatchedMinimum m₁ m₂ m₃) (S3 : S3Data MM.T) (ED : EigenData MM.T)
      (Δ : Finset (Fin ED.n)), IsPositiveActiveL MM S3 ED Δ → TangentGraphInput MM S3 ED Δ := by
  have hU : UnitaryRankBound := fun MM => (hc1 MM).le
  have hlt : ∀ {m₁ m₂ m₃ : ℕ} (MM : MatchedMinimum m₁ m₂ m₃), twoK MM.T < (omegaGen MM.T).rank := fun MM => by
    show twoK MM.T < twoR MM.T
    have := hc1 MM
    omega
  intro m₁ m₂ m₃ MM S3 ED Δ hΔ
  exact tangentGraphInput_fieldL (_root_.S3.GPt.graphPtInput_proved hU hstrip hbr hlt)
    (_root_.S3.G16.graphInput_proof hU) hPol hc1 hsep MM S3 ED Δ hΔ

end TG

end S45

end Circle

#print axioms Circle.S45.TG.tangentGraphInput_fieldL_proved
