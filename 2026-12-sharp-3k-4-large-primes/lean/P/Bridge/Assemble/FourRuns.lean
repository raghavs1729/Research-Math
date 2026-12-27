import P.Bridge.Assemble.B2a
import P.Bridge.Finite2.Runs3.FourRuns
import P.Bridge.Finite2.Data.All34
import P.Bridge.Finite2.Data.All35
import P.Bridge.Finite2.Data.All44
import P.Bridge.Finite2.Data.All45
import P.Bridge.Triple3.Pair3
import P.Bridge.Finite2.Data.All55

/-!
# Four runs for `10 ≤ r` (`Finite.Torus.FourRunsR10`), with all certificate data

`four_runs_r10` with every other input supplied: RIGID (`rigid_rational_A`), `diam_pair'`, TORUS
(`torusR10_proof`), PAIR3 (reduction, `(3, 3, 3)` case) and the data `(3, 4)`, `(3, 5)`,
`(4, 4)`, `(4, 5)`, `(5, 5)`. Uses no field of `OpenHyps`.
-/

namespace BridgePlan.Assemble

open LowDensity

theorem fourRunsR10_of55 (L : LowDensityHyps) (h55 : Finite2.AllVerdictsB 5 5) :
    Finite.Torus.FourRunsR10 := by
  have hR : Finite2.RigidH := fun _ _ _ _ _ h hr f g hfg => rigid_rational_A L h hr f g hfg
  have hD : Finite2.DiamPairH := fun p _ A B C h d hd n m hB hC =>
    diam_pair' (L.prop211 p) A B C h d hd n m hB hC
  have hT : Finite2.TorusR10 := Finite.Torus.torusR10_proof (fun p _ => vosper_A p) intDiam_A
    (fun p _ => noIntIso_A L p)
  have hP : Finite2.Pair3R10 := Triple3.pair3R10_of_data34_35 hR hD hT Finite2.Data34.allVerdicts
    Finite2.Data35.allVerdicts
  exact fun _ _ _ _ _ h hr d hd => Finite2.four_runs_r10 hR hD hT hP Finite2.Data44.allVerdicts
    Finite2.Data45.allVerdicts h55 h hr d hd

/-- **Four runs for `10 ≤ r`** (paper `prop:fourruns` in its range of use), from the low-density theorems. -/
theorem fourRunsR10_A (L : LowDensityHyps) : Finite.Torus.FourRunsR10 :=
  fourRunsR10_of55 L Finite2.Data55.allVerdicts

end BridgePlan.Assemble

