import P.Bridge.Finite.W4bAssembly
import P.Bridge.Finite.W4bUnequal
import P.Bridge.Finite.LProof
import P.Bridge.Finite.LNoAssembly
import P.Bridge.Finite.LNo4All
import P.Bridge.Finite.LLm2h
import P.Bridge.Finite.LCS4
import P.Bridge.Finite.LPQ6
import P.Bridge.Finite.Sat
import P.Bridge.Finite.LQL5
import P.Bridge.Finite.LTS4
import P.Bridge.Finite.E0B0
import P.Bridge.Finite.EO4
import P.Bridge.Finite.TC8
import P.Bridge.Finite.TC16
import P.Bridge.Finite.TC22

/-!
# 2.3e (`BridgePlan.loss_ne_twoStatement`): the assembled reduction

`loss_ne_two_of'`: from the named inputs with the unequal case through (I5) and Lemma L.
`loss_ne_two_final`: the same with Lemma L replaced by its proof from Kneser, Prop Q and the case
`1, m − 1 ∉ B` (`NoNbHyp`).
-/

open Finset
open scoped Pointwise

namespace BridgePlan.Finite

open LowDensity

set_option linter.unusedSectionVars false

variable {p : ℕ} [Fact p.Prime]

/-- **2.3e** (`loss_ne_two`) with the unequal case reduced to (I5) and Lemma L. -/
theorem loss_ne_two_of' (hAP : IntegerAP) (hK : KneserRes) (hE0 : PropE0) (hL : LemmaL)
    (hL2 : LossGeTwoHyp p) (hT : ThresholdHyp p) (hF : FourRunsHyp p) (hS : SaturatedHyp p)
    (hN : NormLiftHyp p) (hD : UnequalDataHyp p)
    {A B C : Finset (ZMod p)} (h : Extremal A B C) (hab : A.card ≤ B.card)
    (hbc : B.card ≤ C.card) (hr : 10 ≤ trioR A B C) (U' V' : Finset ℤ) (hU : IsLift U' A)
    (hV : IsLift V' B) : loss U' V' A B ≠ 2 :=
  loss_ne_two_of hAP hK hE0 hT hF hS hN (unequal_of hL hD hL2 hF hS) h hab hbc hr U' V' hU hV

/-- **2.3e** with Lemma L reduced to Kneser, Prop Q and `NoNbHyp`. -/
theorem loss_ne_two_final (hAP : IntegerAP) (hK : KneserRes) (hE0 : PropE0) (hQ : PropQHyp)
    (hNN : NoNbHyp) (hL2 : LossGeTwoHyp p) (hT : ThresholdHyp p) (hF : FourRunsHyp p)
    (hS : SaturatedHyp p) (hN : NormLiftHyp p) (hD : UnequalDataHyp p)
    {A B C : Finset (ZMod p)} (h : Extremal A B C) (hab : A.card ≤ B.card)
    (hbc : B.card ≤ C.card) (hr : 10 ≤ trioR A B C) (U' V' : Finset ℤ) (hU : IsLift U' A)
    (hV : IsLift V' B) : loss U' V' A B ≠ 2 :=
  loss_ne_two_of' hAP hK hE0 (lemmaL_of hK hQ hNN) hL2 hT hF hS hN hD h hab hbc hr U' V' hU hV

/-- **2.3e** with the case `1, m − 1 ∉ B` of Lemma L reduced to Kneser, the quotient lemma,
`CritSplitHyp` (Kemperman), step (iv) and the case `l = m − 2`. -/
theorem loss_ne_two_final2 (hAP : IntegerAP) (hK : KneserRes) (hE0 : PropE0) (hQ : PropQHyp)
    (hQL : QuotLemmaHyp) (hCS : CritSplitHyp) (hIV : NoNbIVHyp) (hLm2 : NoNbLm2Hyp)
    (hL2 : LossGeTwoHyp p) (hT : ThresholdHyp p) (hF : FourRunsHyp p)
    (hS : SaturatedHyp p) (hN : NormLiftHyp p) (hD : UnequalDataHyp p)
    {A B C : Finset (ZMod p)} (h : Extremal A B C) (hab : A.card ≤ B.card)
    (hbc : B.card ≤ C.card) (hr : 10 ≤ trioR A B C) (U' V' : Finset ℤ) (hU : IsLift U' A)
    (hV : IsLift V' B) : loss U' V' A B ≠ 2 :=
  loss_ne_two_final hAP hK hE0 hQ (noNb_of hK hQL hCS hIV hLm2) hL2 hT hF hS hN hD h hab hbc hr
    U' V' hU hV

/-- `loss_ne_two_final2` with step (iv) (`NoNbIVHyp`) discharged by `noNbIV_proof`. -/
theorem loss_ne_two_final3 (hAP : IntegerAP) (hK : KneserRes) (hE0 : PropE0) (hQ : PropQHyp)
    (hQL : QuotLemmaHyp) (hCS : CritSplitHyp) (hLm2 : NoNbLm2Hyp)
    (hL2 : LossGeTwoHyp p) (hT : ThresholdHyp p) (hF : FourRunsHyp p)
    (hS : SaturatedHyp p) (hN : NormLiftHyp p) (hD : UnequalDataHyp p)
    {A B C : Finset (ZMod p)} (h : Extremal A B C) (hab : A.card ≤ B.card)
    (hbc : B.card ≤ C.card) (hr : 10 ≤ trioR A B C) (U' V' : Finset ℤ) (hU : IsLift U' A)
    (hV : IsLift V' B) : loss U' V' A B ≠ 2 :=
  loss_ne_two_final2 hAP hK hE0 hQ hQL hCS (noNbIV_proof hK hQL) hLm2 hL2 hT hF hS hN hD h hab
    hbc hr U' V' hU hV

/-- `loss_ne_two_final3` with the case `l = m − 2` (`NoNbLm2Hyp`) discharged by `noNbLm2_proof`. -/
theorem loss_ne_two_final4 (hAP : IntegerAP) (hK : KneserRes) (hE0 : PropE0) (hQ : PropQHyp)
    (hQL : QuotLemmaHyp) (hCS : CritSplitHyp)
    (hL2 : LossGeTwoHyp p) (hT : ThresholdHyp p) (hF : FourRunsHyp p)
    (hS : SaturatedHyp p) (hN : NormLiftHyp p) (hD : UnequalDataHyp p)
    {A B C : Finset (ZMod p)} (h : Extremal A B C) (hab : A.card ≤ B.card)
    (hbc : B.card ≤ C.card) (hr : 10 ≤ trioR A B C) (U' V' : Finset ℤ) (hU : IsLift U' A)
    (hV : IsLift V' B) : loss U' V' A B ≠ 2 :=
  loss_ne_two_final3 hAP hK hE0 hQ hQL hCS (noNbLm2_proof hK) hL2 hT hF hS hN hD h hab hbc hr
    U' V' hU hV

/-- `loss_ne_two_final4` with the critical splitting (`CritSplitHyp`) discharged by
`critSplit_proof` from Kemperman's theorem (`KempermanHyp`) and the quotient lemma. -/
theorem loss_ne_two_final5 (hAP : IntegerAP) (hK : KneserRes) (hE0 : PropE0) (hQ : PropQHyp)
    (hQL : QuotLemmaHyp) (hKem : KempermanHyp)
    (hL2 : LossGeTwoHyp p) (hT : ThresholdHyp p) (hF : FourRunsHyp p)
    (hS : SaturatedHyp p) (hN : NormLiftHyp p) (hD : UnequalDataHyp p)
    {A B C : Finset (ZMod p)} (h : Extremal A B C) (hab : A.card ≤ B.card)
    (hbc : B.card ≤ C.card) (hr : 10 ≤ trioR A B C) (U' V' : Finset ℤ) (hU : IsLift U' A)
    (hV : IsLift V' B) : loss U' V' A B ≠ 2 :=
  loss_ne_two_final4 hAP hK hE0 hQ hQL (critSplit_proof hKem hQL) hL2 hT hF hS hN hD h hab hbc hr
    U' V' hU hV

/-- `loss_ne_two_final5` with Prop Q (`PropQHyp`) discharged by `propQ_proof` (from Kneser,
Kemperman, the quotient lemma and the two-singletons lemma). -/
theorem loss_ne_two_final6 (hAP : IntegerAP) (hK : KneserRes) (hE0 : PropE0)
    (hQL : QuotLemmaHyp) (hKem : KempermanHyp) (hTS : TwoSingHyp)
    (hL2 : LossGeTwoHyp p) (hT : ThresholdHyp p) (hF : FourRunsHyp p)
    (hS : SaturatedHyp p) (hN : NormLiftHyp p) (hD : UnequalDataHyp p)
    {A B C : Finset (ZMod p)} (h : Extremal A B C) (hab : A.card ≤ B.card)
    (hbc : B.card ≤ C.card) (hr : 10 ≤ trioR A B C) (U' V' : Finset ℤ) (hU : IsLift U' A)
    (hV : IsLift V' B) : loss U' V' A B ≠ 2 :=
  loss_ne_two_final5 hAP hK hE0 (propQ_proof hK hKem hQL hTS) hQL hKem hL2 hT hF hS hN hD h hab
    hbc hr U' V' hU hV

/-- `loss_ne_two_final6` with saturation (`SaturatedHyp`) discharged by `saturated_proof`. -/
theorem loss_ne_two_final7 (hAP : IntegerAP) (hK : KneserRes) (hE0 : PropE0)
    (hQL : QuotLemmaHyp) (hKem : KempermanHyp) (hTS : TwoSingHyp)
    (hL2 : LossGeTwoHyp p) (hT : ThresholdHyp p) (hF : FourRunsHyp p)
    (hN : NormLiftHyp p) (hD : UnequalDataHyp p)
    {A B C : Finset (ZMod p)} (h : Extremal A B C) (hab : A.card ≤ B.card)
    (hbc : B.card ≤ C.card) (hr : 10 ≤ trioR A B C) (U' V' : Finset ℤ) (hU : IsLift U' A)
    (hV : IsLift V' B) : loss U' V' A B ≠ 2 :=
  loss_ne_two_final6 hAP hK hE0 hQL hKem hTS hL2 hT hF saturated_proof hN hD h hab hbc hr U' V' hU hV

/-- `loss_ne_two_final7` with the quotient lemma (`QuotLemmaHyp`) discharged by `quotLemma_proof`
(from Kneser). -/
theorem loss_ne_two_final8 (hAP : IntegerAP) (hK : KneserRes) (hE0 : PropE0)
    (hKem : KempermanHyp) (hTS : TwoSingHyp)
    (hL2 : LossGeTwoHyp p) (hT : ThresholdHyp p) (hF : FourRunsHyp p)
    (hN : NormLiftHyp p) (hD : UnequalDataHyp p)
    {A B C : Finset (ZMod p)} (h : Extremal A B C) (hab : A.card ≤ B.card)
    (hbc : B.card ≤ C.card) (hr : 10 ≤ trioR A B C) (U' V' : Finset ℤ) (hU : IsLift U' A)
    (hV : IsLift V' B) : loss U' V' A B ≠ 2 :=
  loss_ne_two_final7 hAP hK hE0 (quotLemma_proof hK) hKem hTS hL2 hT hF hN hD h hab hbc hr U' V' hU hV

/-- The two-singletons lemma is now proved from Kneser's theorem (`twoSing_proof`). -/
theorem loss_ne_two_final9 (hAP : IntegerAP) (hK : KneserRes) (hE0 : PropE0)
    (hKem : KempermanHyp)
    (hL2 : LossGeTwoHyp p) (hT : ThresholdHyp p) (hF : FourRunsHyp p)
    (hN : NormLiftHyp p) (hD : UnequalDataHyp p)
    {A B C : Finset (ZMod p)} (h : Extremal A B C) (hab : A.card ≤ B.card)
    (hbc : B.card ≤ C.card) (hr : 10 ≤ trioR A B C) (U' V' : Finset ℤ) (hU : IsLift U' A)
    (hV : IsLift V' B) : loss U' V' A B ≠ 2 :=
  loss_ne_two_final8 hAP hK hE0 hKem (twoSing_proof hK) hL2 hT hF hN hD h hab hbc hr U' V' hU hV

/-- Prop E0 (a) is now proved (`propE0a`); only its part (b) remains a named input. -/
theorem loss_ne_two_final10 (hAP : IntegerAP) (hK : KneserRes) (hE0b : PropE0b)
    (hKem : KempermanHyp)
    (hL2 : LossGeTwoHyp p) (hT : ThresholdHyp p) (hF : FourRunsHyp p)
    (hN : NormLiftHyp p) (hD : UnequalDataHyp p)
    {A B C : Finset (ZMod p)} (h : Extremal A B C) (hab : A.card ≤ B.card)
    (hbc : B.card ≤ C.card) (hr : 10 ≤ trioR A B C) (U' V' : Finset ℤ) (hU : IsLift U' A)
    (hV : IsLift V' B) : loss U' V' A B ≠ 2 :=
  loss_ne_two_final9 hAP hK (propE0_of hK hKem hE0b) hKem hL2 hT hF hN hD h hab hbc hr U' V' hU hV

/-- Prop E0 is now proved (`propE0b_proof`): `PropE0b` is replaced by THRESHOLD's integer
consequence `IntConsHyp` and the auxiliary B1 statement `Int3k4Hyp`. -/
theorem loss_ne_two_final11 (hAP : IntegerAP) (hK : KneserRes) (hIC : IntConsHyp)
    (h3k4 : Int3k4Hyp) (hKem : KempermanHyp)
    (hL2 : LossGeTwoHyp p) (hT : ThresholdHyp p) (hF : FourRunsHyp p)
    (hN : NormLiftHyp p) (hD : UnequalDataHyp p)
    {A B C : Finset (ZMod p)} (h : Extremal A B C) (hab : A.card ≤ B.card)
    (hbc : B.card ≤ C.card) (hr : 10 ≤ trioR A B C) (U' V' : Finset ℤ) (hU : IsLift U' A)
    (hV : IsLift V' B) : loss U' V' A B ≠ 2 :=
  loss_ne_two_final10 hAP hK (propE0b_proof hIC h3k4 hK hAP) hKem hL2 hT hF hN hD h hab hbc hr U' V'
    hU hV

/-- THRESHOLD's integer consequence is now proved (`intCons_of`) except Lemmas `lem:th2u`,
`lem:th2uend` (`Th2uHyp`). -/
theorem loss_ne_two_final12 (hAP : IntegerAP) (hK : KneserRes) (hT2 : Th2uHyp)
    (h3k4 : Int3k4Hyp) (hKem : KempermanHyp)
    (hL2 : LossGeTwoHyp p) (hT : ThresholdHyp p) (hF : FourRunsHyp p)
    (hN : NormLiftHyp p) (hD : UnequalDataHyp p)
    {A B C : Finset (ZMod p)} (h : Extremal A B C) (hab : A.card ≤ B.card)
    (hbc : B.card ≤ C.card) (hr : 10 ≤ trioR A B C) (U' V' : Finset ℤ) (hU : IsLift U' A)
    (hV : IsLift V' B) : loss U' V' A B ≠ 2 :=
  loss_ne_two_final11 hAP hK (intCons_of hK hKem hAP hT2) h3k4 hKem hL2 hT hF hN hD h hab hbc hr
    U' V' hU hV

/-- `lem:th2u` is now proved (`th2u_of`) from Grynkiewicz's Theorem 4.1 and `lem:th2uend`. -/
theorem loss_ne_two_final13 (hAP : IntegerAP) (hK : KneserRes) (hGry : Gry41Hyp)
    (hT2e : Th2uEndHyp) (h3k4 : Int3k4Hyp) (hKem : KempermanHyp)
    (hL2 : LossGeTwoHyp p) (hT : ThresholdHyp p) (hF : FourRunsHyp p)
    (hN : NormLiftHyp p) (hD : UnequalDataHyp p)
    {A B C : Finset (ZMod p)} (h : Extremal A B C) (hab : A.card ≤ B.card)
    (hbc : B.card ≤ C.card) (hr : 10 ≤ trioR A B C) (U' V' : Finset ℤ) (hU : IsLift U' A)
    (hV : IsLift V' B) : loss U' V' A B ≠ 2 :=
  loss_ne_two_final12 hAP hK (th2u_of hK hKem hGry hT2e) h3k4 hKem hL2 hT hF hN hD h hab hbc hr
    U' V' hU hV

/-- THRESHOLD's integer consequence is now fully proved from Kneser, Kemperman, Grynkiewicz's
Theorem 4.1 and Lemma integer (`th2uend_proof`). -/
theorem loss_ne_two_final14 (hAP : IntegerAP) (hK : KneserRes) (hGry : Gry41Hyp)
    (h3k4 : Int3k4Hyp) (hKem : KempermanHyp)
    (hL2 : LossGeTwoHyp p) (hT : ThresholdHyp p) (hF : FourRunsHyp p)
    (hN : NormLiftHyp p) (hD : UnequalDataHyp p)
    {A B C : Finset (ZMod p)} (h : Extremal A B C) (hab : A.card ≤ B.card)
    (hbc : B.card ≤ C.card) (hr : 10 ≤ trioR A B C) (U' V' : Finset ℤ) (hU : IsLift U' A)
    (hV : IsLift V' B) : loss U' V' A B ≠ 2 :=
  loss_ne_two_final13 hAP hK hGry (th2uend_proof hK hKem) h3k4 hKem hL2 hT hF hN hD h hab hbc hr
    U' V' hU hV

end BridgePlan.Finite
