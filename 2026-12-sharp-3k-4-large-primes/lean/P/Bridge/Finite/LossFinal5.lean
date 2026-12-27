import P.Bridge.Finite.EqS

/-!
# 2.3e and 2.3 with `EqSizeHyp` discharged

`loss_ne_two_final19`, `loss_ge_three_final`: as `loss_ne_two_final18`, `loss_ge_three_proof`
without `EqSizeHyp` (now `eqSize_proof` from THRESHOLD, w9 `lem:w9-eqsize`).
-/

open Finset
open scoped Pointwise

namespace BridgePlan.Finite

open LowDensity

set_option linter.unusedSectionVars false

variable {p : ℕ} [Fact p.Prime]

/-- **2.3e** (`loss_ne_two`). -/
theorem loss_ne_two_final19 (hAP : IntegerAP) (hK : KneserRes) (hGry : Gry41Hyp)
    (h3k4 : Int3k4Hyp) (hKem : KempermanHyp) (hV : VosperHyp p) (hI : IntDiamHyp)
    (hNI : NoIntIsoHyp p) (hDP : DiamPairHyp p) (hF : FourRunsHyp p) (hD : UnequalDataHyp p)
    {A B C : Finset (ZMod p)} (h : Extremal A B C) (hab : A.card ≤ B.card)
    (hbc : B.card ≤ C.card) (hr : 10 ≤ trioR A B C) (U' V' : Finset ℤ) (hU : IsLift U' A)
    (hV' : IsLift V' B) : loss U' V' A B ≠ 2 :=
  loss_ne_two_final18 hAP hK hGry h3k4 hKem hV hI hNI hDP hF
    (eqSize_proof hK hKem (threshold_final hV hI hNI hDP hF hK hKem hAP hGry)) hD h hab hbc hr
    U' V' hU hV'

/-- **2.3** (`loss_ge_three`). -/
theorem loss_ge_three_final (hAP : IntegerAP) (hK : KneserRes) (hGry : Gry41Hyp)
    (h3k4 : Int3k4Hyp) (hKem : KempermanHyp) (hV : VosperHyp p) (hI : IntDiamHyp)
    (hNI : NoIntIsoHyp p) (hDP : DiamPairHyp p) (hF : FourRunsHyp p) (hD : UnequalDataHyp p)
    {A B C : Finset (ZMod p)} (h : Extremal A B C) (hab : A.card ≤ B.card)
    (hbc : B.card ≤ C.card) (hr : 10 ≤ trioR A B C) (U' V' : Finset ℤ) (hU : IsLift U' A)
    (hV' : IsLift V' B) : 3 ≤ loss U' V' A B :=
  loss_ge_three_proof hAP hK hGry h3k4 hKem hV hI hNI hDP hF
    (eqSize_proof hK hKem (threshold_final hV hI hNI hDP hF hK hKem hAP hGry)) hD h hab hbc hr
    U' V' hU hV'

end BridgePlan.Finite
