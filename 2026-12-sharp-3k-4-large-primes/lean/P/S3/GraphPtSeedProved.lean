import P.S3.GraphPtGlueR
import P.S3.GraphPtPolarId
import P.S3.GraphPtSeedSelPf

/-!
# S3/GraphPtSeedProved — the seed `RootSeedB`, joined

`rootSeedB_proved`: `RootSeedB MM S3 ED sℓ` from the selection (`seedSelAt_proof`), the polar identification
(`polarIdent_proof`) and the glue (`seedGlue'`). Inputs: the library fact `HolFDeriv`,
`UnitaryRankBound`, `StripTheorem`, `BranchValExists`, all `d ≥ 1`, `twoK < rank ω`, `GraphPolar` for `sℓ`, and the
chart `ChartNearZero` for every focal chart.
-/

open Circle

noncomputable section

namespace S3.GPt

open S3.O15 S3.G16

variable {m₁ m₂ m₃ : ℕ}

/-- **the seed of B3.16 at points** -/
theorem rootSeedB_proved (hHol : HolFDeriv) (hU : UnitaryRankBound) (hstrip : StripTheorem)
    (hbr : BranchValExists) (MM : MatchedMinimum m₁ m₂ m₃) (S3 : S3Data MM.T) (ED : EigenData MM.T)
    (hd : ∀ s, 1 ≤ ED.d s) (hlt : twoK MM.T < (omegaGen MM.T).rank) (sℓ : Fin ED.n)
    (hGP : O15.GraphPolar MM.T S3.Rsp ED sℓ)
    (hchart : ∀ G : FocalChart m₁ m₂ m₃, IsFocalChart MM.T S3.Rsp G → ChartSep G →
      ChartNearZero MM.T S3.Rsp G) : RootSeedB MM S3 ED sℓ :=
  seedGlue' hHol hU hstrip hbr MM S3 ED sℓ hd hchart (seedSelAt_proof hHol MM S3 ED hd hlt)
    (PolarId.polarIdent_of hU MM S3 ED hd sℓ hGP)

end S3.GPt

#print axioms S3.GPt.rootSeedB_proved
