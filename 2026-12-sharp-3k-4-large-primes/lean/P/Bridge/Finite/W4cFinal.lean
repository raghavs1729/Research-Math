import P.Bridge.Finite.W4cMain
import P.Bridge.Finite.UqFinal

/-!
# w4c: `W4cConf` discharged in `UnequalDataHyp`

`unequalData_w4c`: input (I5) from the named inputs, with `W4cConf` replaced by `AlignHyp`
(Lemma `w4c:align`; `alignHyp_of_gkst` derives it from `GryKSTHyp`). Open block statement:
`CutsConf` (Lemma `lem:uneqcuts`).
-/

namespace BridgePlan.Finite

namespace Uq

open LowDensity

variable {p : ℕ} [Fact p.Prime]

/-- **Input (I5), `UnequalDataHyp`**, with `W4cConf` proved (`w4cConf_proof`). -/
theorem unequalData_w4c (hKn : KneserRes) (hKem : KempermanHyp) (hQL : QuotLemmaHyp)
    (hGry : Gry41Hyp) (hAl : AlignHyp) (hC : CutsConf) (hDP : DiamPairHyp p) (hF : FourRunsHyp p) :
    UnequalDataHyp p :=
  unequalData_proof hKn hKem hQL hGry (w4cConf_proof hKn hKem hQL hAl) hC hDP hF

end Uq

end BridgePlan.Finite
