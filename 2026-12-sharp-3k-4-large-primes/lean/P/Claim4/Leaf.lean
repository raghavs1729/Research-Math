import P.Claim4.GenMax

/-!
# `g ≥ b_E` from the response-leaf facts (secondsections.md l.57–67)

At the generic point `(genE4, genPt)` over `ℂ(x)`: the two maximal-rank conditions hold (`isMax_famE`,
`isMax_simFamily`, Claim4/GenMax.lean), so `Trio.bE_le_gNum` (Claim4/LeafCore.lean) applies.
-/

noncomputable section

namespace Circle.Trio

variable {m₁ m₂ m₃ : ℕ} (T : Trio m₁ m₂ m₃)

/-- **l.67, `g ≥ b_E`**, from the response-leaf facts -/
theorem bE_le_gGen (hleaf : T.LeafFacts) : T.bEGen ≤ T.gGen :=
  T.bE_le_gNum xE genPt T.isMax_famE T.isMax_simFamily hleaf

end Circle.Trio
