import P.S3.GraphPtSeedProved
import P.S3.GraphPtJoin
import P.S3.Chart0Main
import P.S45.AlgBranchHol

/-!
# S3/GraphPtInputProved — B3.16 at points (`GraphPtInput`), joined

`graphPtInput_proved : GraphPtInput` from the seed (`rootSeedB_proved`), the continuation and the join of the graph continuation
(`graphPtInput_of_seed`), the chart near `s = 0` (`S3.CZ.chartNearZero_of`) and the library fact
`HolFDeriv` (`Circle.S45.AlgBranch.holFDeriv`). Remaining named inputs: `UnitaryRankBound`,
`StripTheorem`, `BranchValExists`, and `twoK < rank ω` for every matched minimum (first conjunct of claim (1),
`twoR = twoK + 2`).
-/

open Circle

noncomputable section

namespace S3.GPt

open S3.O15 S3.G16

/-- the library fact `HolFDeriv`, proved by the algebraic branch -/
theorem holFDeriv_proved : HolFDeriv := Circle.S45.AlgBranch.holFDeriv

/-- **B3.16 at points** -/
theorem graphPtInput_proved (hU : UnitaryRankBound) (hstrip : StripTheorem) (hbr : BranchValExists)
    (hlt : ∀ {m₁ m₂ m₃ : ℕ} (MM : MatchedMinimum m₁ m₂ m₃), twoK MM.T < (omegaGen MM.T).rank) :
    GraphPtInput :=
  graphPtInput_of_seed holFDeriv_proved fun MM S3 ED hd sℓ hGP =>
    rootSeedB_proved holFDeriv_proved hU hstrip hbr MM S3 ED hd (hlt MM) sℓ hGP
      fun _ hG _ => _root_.S3.CZ.chartNearZero_of (nonempty3_of_MM MM) hG

end S3.GPt

#print axioms S3.GPt.graphPtInput_proved
