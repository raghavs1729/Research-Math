import P.Bridge.Finite.CutsMain
import P.Bridge.Finite.LossFinal7

/-!
# `Uq.CutsConf` discharged

`Uq.unequalData_proof2`: input (I5) `UnequalDataHyp` with `Uq.CutsConf` replaced by `IntegerAP`
(`Cuts.cutsConf_proof`). `loss_ne_two_final22`, `loss_ge_three_final4`: 2.3e and 2.3 as
`loss_ne_two_final21`, `loss_ge_three_final3` without `Uq.CutsConf` (they already take `IntegerAP`); the
remaining block statement is `Uq.W4cConf` (Lemma `w4c:main`).
-/

namespace BridgePlan.Finite

open LowDensity

variable {p : ℕ} [Fact p.Prime]

/-- **Input (I5)** with `Uq.CutsConf` discharged. -/
theorem Uq.unequalData_proof2 (hAP : IntegerAP) (hKn : KneserRes) (hKem : KempermanHyp)
    (hQL : QuotLemmaHyp) (hGry : Gry41Hyp) (hW : Uq.W4cConf) (hDP : DiamPairHyp p)
    (hF : FourRunsHyp p) : UnequalDataHyp p :=
  Uq.unequalData_proof hKn hKem hQL hGry hW (Cuts.cutsConf_proof hAP) hDP hF

/-- **2.3e** (`loss_ne_two`). -/
theorem loss_ne_two_final22 (hAP : IntegerAP) (hK : KneserRes) (hGry : Gry41Hyp)
    (h3k4 : Int3k4Hyp) (hKem : KempermanHyp) (hV : VosperHyp p) (hI : IntDiamHyp)
    (hNI : NoIntIsoHyp p) (hDP : DiamPairHyp p) (hF : Torus.FourRunsR10) (hW : Uq.W4cConf)
    {A B C : Finset (ZMod p)} (h : Extremal A B C) (hab : A.card ≤ B.card)
    (hbc : B.card ≤ C.card) (hr : 10 ≤ trioR A B C) (U' V' : Finset ℤ) (hU : IsLift U' A)
    (hV' : IsLift V' B) : loss U' V' A B ≠ 2 :=
  loss_ne_two_final21 hAP hK hGry h3k4 hKem hV hI hNI hDP hF hW (Cuts.cutsConf_proof hAP) h hab hbc hr
    U' V' hU hV'

/-- **2.3** (`loss_ge_three`). -/
theorem loss_ge_three_final4 (hAP : IntegerAP) (hK : KneserRes) (hGry : Gry41Hyp)
    (h3k4 : Int3k4Hyp) (hKem : KempermanHyp) (hV : VosperHyp p) (hI : IntDiamHyp)
    (hNI : NoIntIsoHyp p) (hDP : DiamPairHyp p) (hF : Torus.FourRunsR10) (hW : Uq.W4cConf)
    {A B C : Finset (ZMod p)} (h : Extremal A B C) (hab : A.card ≤ B.card)
    (hbc : B.card ≤ C.card) (hr : 10 ≤ trioR A B C) (U' V' : Finset ℤ) (hU : IsLift U' A)
    (hV' : IsLift V' B) : 3 ≤ loss U' V' A B :=
  loss_ge_three_final3 hAP hK hGry h3k4 hKem hV hI hNI hDP hF hW (Cuts.cutsConf_proof hAP) h hab hbc hr
    U' V' hU hV'

end BridgePlan.Finite
