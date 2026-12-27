import P.Bridge.Finite.W4cFinal
import P.Bridge.Finite.CutsFinal
import P.Bridge.Finite.CutsAlign3
import P.Bridge.Cited.KemVosper
import P.Bridge.Cited.IntR

/-!
# Input (I5) `UnequalDataHyp` from proved inputs

Combines `Cuts.cutsConf_proof`, `Cuts.alignHyp_proof`, `Uq.w4cConf_proof` and
(`Cited.kneserRes`, `Cited.kempermanHyp`, `Cited.BG.integerAPFinal`; their `*Body` definitions are
the finite block's definitions, checked here by `example … := rfl`/by elaboration).

`Uq.unequalData_final : Gry41Hyp → DiamPairHyp p → FourRunsHyp p → UnequalDataHyp p`: the remaining
hypotheses are exactly `Gry41Hyp` (cited, Grynkiewicz Theorem 4.1), `DiamPairHyp p`, `FourRunsHyp p`.
`loss_ne_two_final23`, `loss_ge_three_final5` (2.3e, 2.3): every proved input plugged in (also
`Cited.vosper`, `Cited.BG.int3k4Final`, `Cited.BG.intDiamFinal`); remaining hypotheses exactly `Gry41Hyp`,
`NoIntIsoHyp p`, `DiamPairHyp p`, `Torus.FourRunsR10`.
-/

namespace BridgePlan.Finite

open LowDensity

theorem kneserRes_proved : KneserRes := Cited.kneserRes
theorem kempermanHyp_proved : KempermanHyp := Cited.kempermanHyp
theorem integerAP_proved : IntegerAP := Cited.BG.integerAPFinal

example : Cuts.AlignHyp = Uq.AlignHyp := rfl

theorem Uq.alignHyp_proved : Uq.AlignHyp := Cuts.alignHyp_proof kneserRes_proved kempermanHyp_proved

/-- `W4cConf` (Lemma `w4c:main`) from proved inputs only. -/
theorem Uq.w4cConf_proved : Uq.W4cConf :=
  Uq.w4cConf_proof kneserRes_proved kempermanHyp_proved (quotLemma_proof kneserRes_proved)
    Uq.alignHyp_proved

/-- `CutsConf` (Lemma `lem:uneqcuts`) from proved inputs only. -/
theorem Uq.cutsConf_proved : Uq.CutsConf := Cuts.cutsConf_proof integerAP_proved

variable {p : ℕ} [Fact p.Prime]

/-- **Input (I5), `UnequalDataHyp`**: remaining hypotheses `Gry41Hyp`, `DiamPairHyp p`, `FourRunsHyp p`. -/
theorem Uq.unequalData_final (hGry : Gry41Hyp) (hDP : DiamPairHyp p) (hF : FourRunsHyp p) :
    UnequalDataHyp p :=
  Uq.unequalData_proof kneserRes_proved kempermanHyp_proved (quotLemma_proof kneserRes_proved) hGry
    Uq.w4cConf_proved Uq.cutsConf_proved hDP hF

theorem int3k4_proved : Int3k4Hyp := Cited.BG.int3k4Final
theorem intDiam_proved : IntDiamHyp := Cited.BG.intDiamFinal
theorem vosper_proved : VosperHyp p := Cited.vosper p

/-- **2.3e** (`loss_ne_two`) from proved inputs and `Gry41Hyp`, `NoIntIsoHyp p`, `DiamPairHyp p`,
`Torus.FourRunsR10`. -/
theorem loss_ne_two_final23 (hGry : Gry41Hyp) (hNI : NoIntIsoHyp p) (hDP : DiamPairHyp p)
    (hF : Torus.FourRunsR10) {A B C : Finset (ZMod p)} (h : Extremal A B C) (hab : A.card ≤ B.card)
    (hbc : B.card ≤ C.card) (hr : 10 ≤ trioR A B C) (U' V' : Finset ℤ) (hU : IsLift U' A)
    (hV' : IsLift V' B) : loss U' V' A B ≠ 2 :=
  loss_ne_two_final22 integerAP_proved kneserRes_proved hGry int3k4_proved kempermanHyp_proved
    vosper_proved intDiam_proved hNI hDP hF Uq.w4cConf_proved h hab hbc hr U' V' hU hV'

/-- **2.3** (`loss_ge_three`), same remaining hypotheses. -/
theorem loss_ge_three_final5 (hGry : Gry41Hyp) (hNI : NoIntIsoHyp p) (hDP : DiamPairHyp p)
    (hF : Torus.FourRunsR10) {A B C : Finset (ZMod p)} (h : Extremal A B C) (hab : A.card ≤ B.card)
    (hbc : B.card ≤ C.card) (hr : 10 ≤ trioR A B C) (U' V' : Finset ℤ) (hU : IsLift U' A)
    (hV' : IsLift V' B) : 3 ≤ loss U' V' A B :=
  loss_ge_three_final4 integerAP_proved kneserRes_proved hGry int3k4_proved kempermanHyp_proved
    vosper_proved intDiam_proved hNI hDP hF Uq.w4cConf_proved h hab hbc hr U' V' hU hV'

end BridgePlan.Finite
