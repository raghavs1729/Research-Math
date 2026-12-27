import P.Bridge.Finite.LossFinal3
import P.Bridge.Finite.Th8

/-!
# 2.3d THRESHOLD and 2.3e from the cited inputs

`threshold_final`: `ThresholdHyp` (2.3d `loss_ge_threshold`) from cited theorems and block B1's
auxiliary statements only. `loss_ne_two_final18`: `loss_ne_two_final17` with `IdentHyp` discharged.
`loss_ge_three_proof`: 2.3 (`loss_ge_three`), from 2.3b and 2.3e as in the auxiliary proof.
-/

open Finset
open scoped Pointwise

namespace BridgePlan.Finite

open LowDensity

set_option linter.unusedSectionVars false

variable {p : ℕ} [Fact p.Prime]

/-- **2.3d** (`loss_ge_threshold`). -/
theorem threshold_final (hV : VosperHyp p) (hI : IntDiamHyp) (hN : NoIntIsoHyp p)
    (hDP : DiamPairHyp p) (hF : FourRunsHyp p) (hK : KneserRes) (hKem : KempermanHyp)
    (hAP : IntegerAP) (hGry : Gry41Hyp) : ThresholdHyp p :=
  threshold_proof hV hI hN hDP hF hK hKem (identHyp_proof hK hKem hAP hGry hF)

/-- **2.3e** with THRESHOLD discharged. -/
theorem loss_ne_two_final18 (hAP : IntegerAP) (hK : KneserRes) (hGry : Gry41Hyp)
    (h3k4 : Int3k4Hyp) (hKem : KempermanHyp) (hV : VosperHyp p) (hI : IntDiamHyp)
    (hNI : NoIntIsoHyp p) (hDP : DiamPairHyp p)
    (hF : FourRunsHyp p) (hES : EqSizeHyp p) (hD : UnequalDataHyp p)
    {A B C : Finset (ZMod p)} (h : Extremal A B C) (hab : A.card ≤ B.card)
    (hbc : B.card ≤ C.card) (hr : 10 ≤ trioR A B C) (U' V' : Finset ℤ) (hU : IsLift U' A)
    (hV' : IsLift V' B) : loss U' V' A B ≠ 2 :=
  loss_ne_two_final17 hAP hK hGry h3k4 hKem hV hI hNI hDP (identHyp_proof hK hKem hAP hGry hF) hF
    hES hD h hab hbc hr U' V' hU hV'

/-- **2.3** (`loss_ge_three`). -/
theorem loss_ge_three_proof (hAP : IntegerAP) (hK : KneserRes) (hGry : Gry41Hyp)
    (h3k4 : Int3k4Hyp) (hKem : KempermanHyp) (hV : VosperHyp p) (hI : IntDiamHyp)
    (hNI : NoIntIsoHyp p) (hDP : DiamPairHyp p)
    (hF : FourRunsHyp p) (hES : EqSizeHyp p) (hD : UnequalDataHyp p)
    {A B C : Finset (ZMod p)} (h : Extremal A B C) (hab : A.card ≤ B.card)
    (hbc : B.card ≤ C.card) (hr : 10 ≤ trioR A B C) (U' V' : Finset ℤ) (hU : IsLift U' A)
    (hV' : IsLift V' B) : 3 ≤ loss U' V' A B := by
  have h2 := loss_ge_two_proof hV hI hNI hDP hF hK hKem h hab hbc hr U' V' hU hV'
  have h2' := loss_ne_two_final18 hAP hK hGry h3k4 hKem hV hI hNI hDP hF hES hD h hab hbc hr U' V'
    hU hV'
  omega

end BridgePlan.Finite
