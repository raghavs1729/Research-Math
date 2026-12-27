import P.Bridge.Finite.LossFinal2
import P.Bridge.Finite.Th7
import P.Bridge.Finite.LossFinal

/-!
# 2.3d and 2.3e with THRESHOLD reduced to the identical-lift case

`threshold_proof`: `ThresholdHyp` (2.3d `loss_ge_threshold`) from the cited inputs and `IdentHyp`.
`loss_ne_two_final17`: `loss_ne_two_final16` with `ThresholdHyp` replaced by `IdentHyp`.
-/

open Finset
open scoped Pointwise

namespace BridgePlan.Finite

open LowDensity

set_option linter.unusedSectionVars false

variable {p : ℕ} [Fact p.Prime]

/-- **2.3d** from the cited inputs and the identical-lift case. -/
theorem threshold_proof (hV : VosperHyp p) (hI : IntDiamHyp) (hN : NoIntIsoHyp p)
    (hDP : DiamPairHyp p) (hF : FourRunsHyp p) (hK : KneserRes) (hKem : KempermanHyp)
    (hId : IdentHyp p) : ThresholdHyp p :=
  threshold_of hV hI hK hKem hDP (lossGeTwo_of hV hI hN hDP hF hK hKem) hId

/-- **2.3e** with THRESHOLD reduced to `IdentHyp`. -/
theorem loss_ne_two_final17 (hAP : IntegerAP) (hK : KneserRes) (hGry : Gry41Hyp)
    (h3k4 : Int3k4Hyp) (hKem : KempermanHyp) (hV : VosperHyp p) (hI : IntDiamHyp)
    (hNI : NoIntIsoHyp p) (hDP : DiamPairHyp p)
    (hId : IdentHyp p) (hF : FourRunsHyp p) (hES : EqSizeHyp p) (hD : UnequalDataHyp p)
    {A B C : Finset (ZMod p)} (h : Extremal A B C) (hab : A.card ≤ B.card)
    (hbc : B.card ≤ C.card) (hr : 10 ≤ trioR A B C) (U' V' : Finset ℤ) (hU : IsLift U' A)
    (hV' : IsLift V' B) : loss U' V' A B ≠ 2 :=
  loss_ne_two_final16 hAP hK hGry h3k4 hKem hV hI hNI hDP
    (threshold_proof hV hI hNI hDP hF hK hKem hId) hF hES hD h hab hbc hr U' V' hU hV'

end BridgePlan.Finite
