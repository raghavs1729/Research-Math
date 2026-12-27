import P.Bridge.Assemble.LowDensityHyps
import P.Bridge.Finite.CutsUnequal
import P.Bridge.Cited.KemVosper
import P.Bridge.Cited.IntR
import P.Bridge.Cited.G41Done
import P.Bridge.Extremal.Iso
import P.Bridge.Extremal.Covers

/-!
# Finite inputs and rigidity

The proofs in `Cited/` give `KneserRes`, `KempermanHyp`, `VosperHyp p`, `IntegerAP`,
`Int3k4Hyp`, `IntDiamHyp` and `Gry41Hyp`. The unequal-diameter argument in
`CutsUnequal.lean` uses `Gry41Hyp`, `DiamPairHyp` and the four-run bound.
The extremal results `no_integer_iso''` and `diam_pair'` give `NoIntIsoHyp p` and `DiamPairHyp p`.
-/

open Finset
open scoped Pointwise

namespace BridgePlan.Assemble

open LowDensity

theorem kneserRes_A : Finite.KneserRes := Cited.kneserRes

theorem vosper_A (p : ℕ) [Fact p.Prime] : Finite.VosperHyp p := Cited.vosper p

/-- Extremal's `VosperHyp` (the low-density `vosper`, `IsAP` unfolded), from `Cited.vosper`. -/
theorem vosperAll_A : VosperHyp := by
  intro p _ U V h1 h2 h3 h4
  obtain ⟨e, u, v, he, hu, hv⟩ := Cited.vosper p U V h1 h2 h3 h4
  exact ⟨e, he, ⟨u, hu⟩, ⟨v, hv⟩⟩

theorem intDiam_A : Finite.IntDiamHyp := Cited.BG.intDiamFinal

theorem noIntIso_A (L : LowDensityHyps) (p : ℕ) [Fact p.Prime] : Finite.NoIntIsoHyp p :=
  fun _ _ _ h hr f g hf hg =>
    no_integer_iso'' (L.prop211 p) L.intThreeKFour vosperAll_A h hr f g hf hg

theorem diamPairHyp_A (L : LowDensityHyps) (p : ℕ) [Fact p.Prime] : Finite.DiamPairHyp p :=
  fun A B C h d hd n m hB hC => diam_pair' (L.prop211 p) A B C h d hd n m hB hC

/-- **2.1(i)** (`rigid_rational`, RIGID): the specified statement, from the low-density theorems. -/
theorem rigid_rational_A (L : LowDensityHyps) : BridgePlan.rigid_rationalStatement :=
  fun h hr f g hfg => Finite.rigid_rational_proof (vosper_A _) intDiam_A (noIntIso_A L _) h hr f g hfg

/-- `Finite.Gry41Hyp` (Grynkiewicz, Theorem 4.1, residue form), proved in `Cited/`. -/
theorem gry41_A : Finite.Gry41Hyp := Cited.gry41Body

end BridgePlan.Assemble
