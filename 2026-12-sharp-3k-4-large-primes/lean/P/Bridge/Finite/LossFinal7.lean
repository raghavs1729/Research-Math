import P.Bridge.Finite.UqFinal
import P.Bridge.Finite.LossFinal6

/-!
# 2.3e and 2.3 with `UnequalDataHyp` discharged

`loss_ne_two_final21`, `loss_ge_three_final3`: as `loss_ne_two_final20`, `loss_ge_three_final2`, with
input (I5) from `Uq.unequalData_proof` (the quotient lemma from `quotLemma_proof`); the remaining block
statements are `Uq.W4cConf` (Lemma `w4c:main`) and `Uq.CutsConf` (Lemma `lem:uneqcuts`).
-/

open Finset
open scoped Pointwise

namespace BridgePlan.Finite

open LowDensity

set_option linter.unusedSectionVars false

variable {p : ℕ} [Fact p.Prime]

/-- **2.3e** (`loss_ne_two`). -/
theorem loss_ne_two_final21 (hAP : IntegerAP) (hK : KneserRes) (hGry : Gry41Hyp)
    (h3k4 : Int3k4Hyp) (hKem : KempermanHyp) (hV : VosperHyp p) (hI : IntDiamHyp)
    (hNI : NoIntIsoHyp p) (hDP : DiamPairHyp p) (hF : Torus.FourRunsR10) (hW : Uq.W4cConf)
    (hC : Uq.CutsConf) {A B C : Finset (ZMod p)} (h : Extremal A B C) (hab : A.card ≤ B.card)
    (hbc : B.card ≤ C.card) (hr : 10 ≤ trioR A B C) (U' V' : Finset ℤ) (hU : IsLift U' A)
    (hV' : IsLift V' B) : loss U' V' A B ≠ 2 :=
  loss_ne_two_final20 hAP hK hGry h3k4 hKem hV hI hNI hDP hF
    (Uq.unequalData_proof hK hKem (quotLemma_proof hK) hGry hW hC hDP
      (Torus.fourRunsHyp_of_r10 hF h hr)) h hab hbc hr U' V' hU hV'

/-- **2.3** (`loss_ge_three`). -/
theorem loss_ge_three_final3 (hAP : IntegerAP) (hK : KneserRes) (hGry : Gry41Hyp)
    (h3k4 : Int3k4Hyp) (hKem : KempermanHyp) (hV : VosperHyp p) (hI : IntDiamHyp)
    (hNI : NoIntIsoHyp p) (hDP : DiamPairHyp p) (hF : Torus.FourRunsR10) (hW : Uq.W4cConf)
    (hC : Uq.CutsConf) {A B C : Finset (ZMod p)} (h : Extremal A B C) (hab : A.card ≤ B.card)
    (hbc : B.card ≤ C.card) (hr : 10 ≤ trioR A B C) (U' V' : Finset ℤ) (hU : IsLift U' A)
    (hV' : IsLift V' B) : 3 ≤ loss U' V' A B :=
  loss_ge_three_final2 hAP hK hGry h3k4 hKem hV hI hNI hDP hF
    (Uq.unequalData_proof hK hKem (quotLemma_proof hK) hGry hW hC hDP
      (Torus.fourRunsHyp_of_r10 hF h hr)) h hab hbc hr U' V' hU hV'

end BridgePlan.Finite
