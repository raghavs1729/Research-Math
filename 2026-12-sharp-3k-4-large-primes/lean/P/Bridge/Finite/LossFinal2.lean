import P.Bridge.Finite.NormRigid

/-!
# 2.3e with (I2), (I3) discharged

`loss_ne_two_final16`: `NormLiftHyp` replaced by `EqSizeHyp` (its equal-diameter size clause).
-/

open Finset
open scoped Pointwise

namespace BridgePlan.Finite

open LowDensity

set_option linter.unusedSectionVars false

variable {p : ℕ} [Fact p.Prime]

/-- **2.3e** with `LossGeTwoHyp` and the normalization and rigidity parts of `NormLiftHyp`
discharged. -/
theorem loss_ne_two_final16 (hAP : IntegerAP) (hK : KneserRes) (hGry : Gry41Hyp)
    (h3k4 : Int3k4Hyp) (hKem : KempermanHyp) (hV : VosperHyp p) (hI : IntDiamHyp)
    (hNI : NoIntIsoHyp p) (hDP : DiamPairHyp p)
    (hT : ThresholdHyp p) (hF : FourRunsHyp p) (hES : EqSizeHyp p) (hD : UnequalDataHyp p)
    {A B C : Finset (ZMod p)} (h : Extremal A B C) (hab : A.card ≤ B.card)
    (hbc : B.card ≤ C.card) (hr : 10 ≤ trioR A B C) (U' V' : Finset ℤ) (hU : IsLift U' A)
    (hV' : IsLift V' B) : loss U' V' A B ≠ 2 :=
  loss_ne_two_final15 hAP hK hGry h3k4 hKem hV hI hNI hDP hT hF
    (normLift_of hV hI hNI hDP hF hK hKem hES) hD h hab hbc hr U' V' hU hV'

end BridgePlan.Finite
