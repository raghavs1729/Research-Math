import P.Bridge.Assemble.Hyps
import P.Bridge.Assemble.FourRuns
import P.Bridge.Finite.CutsUnequal

/-!
# Block B2 (finite inputs) for the assembly: loss `≥ 2`, loss `≠ 2`, loss `≥ 3`

The finite theorems with every input supplied: the named inputs and RIGID (`B2a.lean`), four runs for
`10 ≤ r` (`fourRunsR10_A`, `FourRuns.lean`).
-/

open Finset
open scoped Pointwise

namespace BridgePlan.Assemble

open LowDensity

/-- **2.3b** (`loss_ge_two`): the specified statement. -/
theorem loss_ge_two_A (L : LowDensityHyps) (H : OpenHyps) : BridgePlan.loss_ge_twoStatement :=
  fun h hab hbc hr U' V' hU hV => Finite.loss_ge_two_final2 (vosper_A _) intDiam_A (noIntIso_A L _)
    (diamPairHyp_A L _) (fourRunsR10_A L) kneserRes_A Cited.kempermanHyp h hab hbc hr U' V' hU hV

/-- **2.3e** (`loss_ne_two`): the specified statement. -/
theorem loss_ne_two_A (L : LowDensityHyps) (H : OpenHyps) : BridgePlan.loss_ne_twoStatement :=
  fun h hab hbc hr U' V' hU hV => Finite.loss_ne_two_final23 gry41_A (noIntIso_A L _)
    (diamPairHyp_A L _) (fourRunsR10_A L) h hab hbc hr U' V' hU hV

/-- **2.3** (`loss_ge_three`): every lift of the two smaller sides loses at least three sums. -/
theorem loss_ge_three_A (L : LowDensityHyps) (H : OpenHyps) :
    ∀ (p : ℕ) [Fact p.Prime] (A B C : Finset (ZMod p)), Extremal A B C → A.card ≤ B.card →
      B.card ≤ C.card → 10 ≤ trioR A B C → ∀ U' V' : Finset ℤ, IsLift U' A → IsLift V' B →
        3 ≤ loss U' V' A B :=
  fun p _ _ _ _ h hab hbc hr U' V' hU hV => Finite.loss_ge_three_final5 gry41_A (noIntIso_A L p)
    (diamPairHyp_A L p) (fourRunsR10_A L) h hab hbc hr U' V' hU hV

end BridgePlan.Assemble

