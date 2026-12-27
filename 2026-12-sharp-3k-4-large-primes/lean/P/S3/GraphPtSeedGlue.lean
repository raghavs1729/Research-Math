import P.S3.GraphPtSeedSel

/-!
# S3/GraphPtSeedGlue — the glue of the seed: `SeedSelAt` and `PolarIdent` give `RootSeedB`

**`SeedGlue MM S3 ED sℓ`** (NOT proved here): `SeedSelAt MM S3 ED → PolarIdent MM S3 ED sℓ → RootSeedB MM S3 ED sℓ`.
To be proved under the standing inputs (`∀ s, 1 ≤ ED.d s`, `HolFDeriv`, `twoK < rank ω`, the chart
`S3.G16.ChartNearZeroR MM.T S3.Rsp G` for every focal chart, the B3.5 facts `S3.normalMaps_generic` with
`Circle.S45.PtFacts.{mem_ker_iff_block, eigen_K}`, `BranchValExists`), in three steps:

1. at a chart point `q₀` (`s ≠ 0` small, generic) the bundle point `(log(1+s), vc q₀, wc q₀)` satisfies the two
   hypotheses of `SeedSelAt` (`BFacts` on bundle balls arbitrarily near; Zariski density of the bundle map, from the
   dominance of `polarPt` and the continuity of `vc`, `wc`);
2. `BallRoot` on the bundle ball gives the vanishing of `N(polarPt q)(betaF)` for `q` near `q₀`, hence (identity
   theorem on the connected set `N ∩ {s ≠ 0}`, `N` a ball) on the whole punctured neighbourhood;
3. for a general `Y`: selection for `Y + c Y*`, `c = 0, …, M`; pigeonhole with branch values at generic points; one
   orbit carries the roots of both `Y` and `Y*` on an open set, hence everywhere; by `PolarIdent` it is the orbit of `sℓ`.
-/

open Circle

noncomputable section

namespace S3.GPt

open S3.O15 S3.G16

variable {m₁ m₂ m₃ : ℕ}

/-- **the glue of the seed** (statement) -/
def SeedGlue (MM : MatchedMinimum m₁ m₂ m₃) (S3 : S3Data MM.T) (ED : EigenData MM.T) (sℓ : Fin ED.n) : Prop :=
  SeedSelAt MM S3 ED → PolarIdent MM S3 ED sℓ → RootSeedB MM S3 ED sℓ

/-- the seed from the three pieces -/
theorem rootSeedB_of_pieces (MM : MatchedMinimum m₁ m₂ m₃) (S3 : S3Data MM.T) (ED : EigenData MM.T)
    (sℓ : Fin ED.n) (h1 : SeedSelAt MM S3 ED) (h2 : PolarIdent MM S3 ED sℓ) (h3 : SeedGlue MM S3 ED sℓ) :
    RootSeedB MM S3 ED sℓ := h3 h1 h2

end S3.GPt
