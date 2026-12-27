import P.Bridge.Finite.LossFinal5
import P.Bridge.Finite.TorusFinal

/-!
# 2.3e and 2.3 with four runs taken only for `r ≥ 10`

`loss_ne_two_final20`, `loss_ge_three_final2`: as `loss_ne_two_final19`, `loss_ge_three_final`, with
`FourRunsHyp p` (no hypothesis on `r`) replaced by `Torus.FourRunsR10` (the conclusion of
`Finite2.four_runs_r10`), through `Torus.fourRunsHyp_of_r10` (all extremal failures at `p` have the
same `r`).
-/

open Finset
open scoped Pointwise

namespace BridgePlan.Finite

open LowDensity

set_option linter.unusedSectionVars false

variable {p : ℕ} [Fact p.Prime]

/-- **2.3e** (`loss_ne_two`), four runs for `r ≥ 10` only. -/
theorem loss_ne_two_final20 (hAP : IntegerAP) (hK : KneserRes) (hGry : Gry41Hyp)
    (h3k4 : Int3k4Hyp) (hKem : KempermanHyp) (hV : VosperHyp p) (hI : IntDiamHyp)
    (hNI : NoIntIsoHyp p) (hDP : DiamPairHyp p) (hF : Torus.FourRunsR10) (hD : UnequalDataHyp p)
    {A B C : Finset (ZMod p)} (h : Extremal A B C) (hab : A.card ≤ B.card)
    (hbc : B.card ≤ C.card) (hr : 10 ≤ trioR A B C) (U' V' : Finset ℤ) (hU : IsLift U' A)
    (hV' : IsLift V' B) : loss U' V' A B ≠ 2 :=
  loss_ne_two_final19 hAP hK hGry h3k4 hKem hV hI hNI hDP (Torus.fourRunsHyp_of_r10 hF h hr) hD
    h hab hbc hr U' V' hU hV'

/-- **2.3** (`loss_ge_three`), four runs for `r ≥ 10` only. -/
theorem loss_ge_three_final2 (hAP : IntegerAP) (hK : KneserRes) (hGry : Gry41Hyp)
    (h3k4 : Int3k4Hyp) (hKem : KempermanHyp) (hV : VosperHyp p) (hI : IntDiamHyp)
    (hNI : NoIntIsoHyp p) (hDP : DiamPairHyp p) (hF : Torus.FourRunsR10) (hD : UnequalDataHyp p)
    {A B C : Finset (ZMod p)} (h : Extremal A B C) (hab : A.card ≤ B.card)
    (hbc : B.card ≤ C.card) (hr : 10 ≤ trioR A B C) (U' V' : Finset ℤ) (hU : IsLift U' A)
    (hV' : IsLift V' B) : 3 ≤ loss U' V' A B :=
  loss_ge_three_final hAP hK hGry h3k4 hKem hV hI hNI hDP (Torus.fourRunsHyp_of_r10 hF h hr) hD
    h hab hbc hr U' V' hU hV'

/-- **2.3b** (`loss_ge_two`), four runs for `r ≥ 10` only. -/
theorem loss_ge_two_final2 (hV : VosperHyp p) (hI : IntDiamHyp) (hN : NoIntIsoHyp p)
    (hDP : DiamPairHyp p) (hF : Torus.FourRunsR10) (hK : KneserRes) (hKem : KempermanHyp)
    {A B C : Finset (ZMod p)} (h : Extremal A B C) (hab : A.card ≤ B.card)
    (hbc : B.card ≤ C.card) (hr : 10 ≤ trioR A B C) (U' V' : Finset ℤ) (hU : IsLift U' A)
    (hV' : IsLift V' B) : 2 ≤ loss U' V' A B :=
  loss_ge_two_proof hV hI hN hDP (Torus.fourRunsHyp_of_r10 hF h hr) hK hKem h hab hbc hr U' V' hU hV'

/-- **2.3d** (`loss_ge_threshold`), four runs for `r ≥ 10` only. -/
theorem threshold_final2 (hV : VosperHyp p) (hI : IntDiamHyp) (hN : NoIntIsoHyp p)
    (hDP : DiamPairHyp p) (hF : Torus.FourRunsR10) (hK : KneserRes) (hKem : KempermanHyp)
    (hAP : IntegerAP) (hGry : Gry41Hyp) {A B C : Finset (ZMod p)} (h : Extremal A B C)
    (hab : A.card ≤ B.card) (hbc : B.card ≤ C.card) (hr : 10 ≤ trioR A B C) (U' V' : Finset ℤ)
    (hU : IsLift U' A) (hV' : IsLift V' B) : (A.card : ℤ) - trioR A B C - 1 ≤ loss U' V' A B :=
  threshold_final hV hI hN hDP (Torus.fourRunsHyp_of_r10 hF h hr) hK hKem hAP hGry A B C h hab hbc hr
    U' V' hU hV'

end BridgePlan.Finite
