import P.Bridge.Finite.SpFinal
import P.Bridge.Finite.W4bFinal

/-!
# 2.3b and 2.3e together

`lossGeTwo_of`: the block's input `LossGeTwoHyp` from `loss_ge_two_proof`; `loss_ne_two_final15`:
`loss_ne_two` with that input discharged.
-/

open Finset
open scoped Pointwise

namespace BridgePlan.Finite

open LowDensity

set_option linter.unusedSectionVars false

variable {p : ℕ} [Fact p.Prime]

theorem lossGeTwo_of (hV : VosperHyp p) (hI : IntDiamHyp) (hN : NoIntIsoHyp p)
    (hDP : DiamPairHyp p) (hF : FourRunsHyp p) (hK : KneserRes) (hKem : KempermanHyp) :
    LossGeTwoHyp p :=
  fun _ _ _ h hab hbc hr U' V' hU hV' => loss_ge_two_proof hV hI hN hDP hF hK hKem h hab hbc hr U' V' hU hV'

/-- **2.3e** with `LossGeTwoHyp` discharged. -/
theorem loss_ne_two_final15 (hAP : IntegerAP) (hK : KneserRes) (hGry : Gry41Hyp)
    (h3k4 : Int3k4Hyp) (hKem : KempermanHyp) (hV : VosperHyp p) (hI : IntDiamHyp)
    (hNI : NoIntIsoHyp p) (hDP : DiamPairHyp p)
    (hT : ThresholdHyp p) (hF : FourRunsHyp p) (hN : NormLiftHyp p) (hD : UnequalDataHyp p)
    {A B C : Finset (ZMod p)} (h : Extremal A B C) (hab : A.card ≤ B.card)
    (hbc : B.card ≤ C.card) (hr : 10 ≤ trioR A B C) (U' V' : Finset ℤ) (hU : IsLift U' A)
    (hV' : IsLift V' B) : loss U' V' A B ≠ 2 :=
  loss_ne_two_final14 hAP hK hGry h3k4 hKem (lossGeTwo_of hV hI hNI hDP hF hK hKem) hT hF hN hD h
    hab hbc hr U' V' hU hV'

end BridgePlan.Finite
