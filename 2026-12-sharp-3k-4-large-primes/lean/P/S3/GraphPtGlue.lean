import P.S3.GraphPtGlueMain
import P.S3.GraphPtGlueFacts

/-!
# S3/GraphPtGlue — the glue of the seed, final form

**`seedGlue`**: `S3.GPt.SeedGlue MM S3 ED sℓ` (`SeedSelAt → PolarIdent → RootSeedB`, statement of
GraphPtSeedGlue.lean, verbatim) under the named inputs
`HolFDeriv`, `UnitaryRankBound`, `StripTheorem` (the inputs of `S3.normalMaps_generic`), `BranchValExists`,
`∀ s, 1 ≤ ED.d s`, `ChartNearZero` for every focal chart, and `RGeneric` (generic `r_l(v, t) ≠ 0`).
-/

open Circle

noncomputable section

namespace S3.GPt

open S3.O15 S3.G16

variable {m₁ m₂ m₃ : ℕ}

/-- **the glue of the seed** -/
theorem seedGlue (hHol : HolFDeriv) (hU : UnitaryRankBound) (hstrip : StripTheorem) (hbr : BranchValExists)
    (MM : MatchedMinimum m₁ m₂ m₃) (S3 : S3Data MM.T) (ED : EigenData MM.T) (sℓ : Fin ED.n)
    (hd : ∀ s, 1 ≤ ED.d s)
    (hchart : ∀ G : FocalChart m₁ m₂ m₃, IsFocalChart MM.T S3.Rsp G → ChartSep G →
      ChartNearZero MM.T S3.Rsp G)
    (hrgen : RGeneric MM.T S3.Rsp) : SeedGlue MM S3 ED sℓ :=
  seedGlue_of hHol hbr MM S3 ED sℓ hd (fun G hG hsep => seedFacts_of hHol hU hstrip MM S3 G hG hsep)
    hchart hrgen

/-- the seed from the two pieces of the pointwise graph -/
theorem rootSeedB_of_sel_ident (hHol : HolFDeriv) (hU : UnitaryRankBound) (hstrip : StripTheorem)
    (hbr : BranchValExists) (MM : MatchedMinimum m₁ m₂ m₃) (S3 : S3Data MM.T) (ED : EigenData MM.T)
    (sℓ : Fin ED.n) (hd : ∀ s, 1 ≤ ED.d s)
    (hchart : ∀ G : FocalChart m₁ m₂ m₃, IsFocalChart MM.T S3.Rsp G → ChartSep G →
      ChartNearZero MM.T S3.Rsp G)
    (hrgen : RGeneric MM.T S3.Rsp) (h1 : SeedSelAt MM S3 ED) (h2 : PolarIdent MM S3 ED sℓ) :
    RootSeedB MM S3 ED sℓ :=
  seedGlue hHol hU hstrip hbr MM S3 ED sℓ hd hchart hrgen h1 h2

end S3.GPt

#print axioms S3.GPt.seedGlue
#print axioms S3.GPt.rootSeedB_of_sel_ident
