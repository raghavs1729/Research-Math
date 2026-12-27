import P.Circle.Assemble.QuarterHyps
import P.Circle.Assemble.EigenData
import P.QA.UnitaryBound
import P.QA.Q16Final
import P.LibBundle.BundleQB
import P.QE.Q38Main
import P.QA.Claim1
import P.QB.QuarterFinal
import P.QF2.GroupAdapter
import P.QPol.Main
import P.QC.QC2Fi1
import P.QC.QBStep2
import P.QC.QSMain
import P.QC.QIntDegFinal2
import P.QC.QC2CPJoin
import P.QC.AlgBranchQuarterGroup
import P.QD.QSectChain
import P.QD.QD3NormPoly
import P.QD.QPSimple
import P.QD.QPZeroInf
import P.QD.BQCover
import P.QD.QGActiveVanish
import P.QE2.QuarterFinalQE3
import P.Mono.QGalFinal
import P.S45.BranchLibQuarter
import P.QC.BQBridge

/-!
# Circle/Assemble/QuarterMain — Theorem B' (small form) from the open statements

`quarter_of : QuarterOpenHyps → CirclePlan.QuarterTheoremSmall`, from the rank bound, Q11 and
Q16, and the assembly (`QB.quarterTheoremSmall_of_itemProps`).
-/

noncomputable section

namespace CirclePlan.Assemble

open Circle

/-- Q16 at every quarter model -/
theorem q16_A {m₁ m₂ m₃ : ℕ} (QM : QuarterModel m₁ m₂ m₃) : bDs QM.T = bEs QM.T :=
  QA.quarter_bD_eq_bE_final QM

/-- Q17-Q20, `quarter_S3` -/
theorem s3Item_A : QB.S3Item := by
  intro hQU m₁ m₂ m₃ QM
  have hT : QB.S3Hyp QM.T := QB.S3Hyp.of_quarter QM (QA.quarter_claim1_proof hQU QM) (q16_A QM)
  obtain ⟨Rsp, G, hR, hG⟩ := QC.focalChartTrio_proof QM.T hT
  obtain ⟨f, hf⟩ := QC.projEqTrio_proof QM.T hT Rsp G hR hG
  exact ⟨⟨Rsp, hR, G, hG, f, hf⟩⟩

/-- `S3Data` at every quarter model (Q17-Q20, `s3Item_A`) -/
theorem quarterS3_A {m₁ m₂ m₃ : ℕ} (QM : QuarterModel m₁ m₂ m₃) : Nonempty (S3Data QM.T) :=
  s3Item_A QA.quarterUnitaryRankBound QM

/-- `lem:w3-degU` (`quarterDegU0_of_polar'`: Q11, `lem:w3-polar` (a), (b), `S3Data`) -/
theorem degU0_A : QBun.QuarterDegU0 :=
  QInt.quarterDegU0_of_polar' (fun QM => (QA.quarter_claim1_proof QA.quarterUnitaryRankBound QM).1)
    _root_.S3.QP.quarterPolarExists _root_.S3.QP.quarterPolarB quarterS3_A

/-- **`lem:w3-response`, proved** (`quarterResponse_of` with the bundle step from `lem:w3-degU` and
`QuarterSumsVanish`, `quarterGroupInput`, `quarterCP_proved`, `quarterDimH` and the
outputs `quarterPolarB`) -/
theorem response_A : QC2.QuarterResponse :=
  QC2.quarterResponse_of (QBun.quarterBundleStep_of degU0_A QSums.quarterSumsVanish)
    (fun QM => QC.AlgBranchQG.quarterGroupInput QM) (QC2.CP.quarterCP_proved quarterS3_A) QC2.quarterDimH
    _root_.S3.QP.quarterPolarB

/-- Q21-Q26, corrected `quarter_orbit` (`QuarterOrbitD`), from the inputs and the proved quarter tangency -/
theorem orbit_Q (_H : QuarterOpenHyps) {m₁ m₂ m₃ : ℕ} (QM : QuarterModel m₁ m₂ m₃) (S : S3Data QM.T)
    (ED : EigenData QM.T) (hd : ∀ s, 1 ≤ ED.d s) : ∃ Δ : Finset (Fin ED.n), IsQuarterActive QM S ED Δ :=
  QC2.quarter_orbit_field QD.quarterTangency _root_.S3.QP.quarterPolar response_A
    (BQB.quarterMultOne_of_response response_A) QM S ED hd

/-- eq:fi1 (`w3-orbit.tex` l.297) for every list, from the quarter orbit inputs (`quarter_fi1Div`, pruned
eigen-data) -/
theorem fi1_Q (_H : QuarterOpenHyps) {m₁ m₂ m₃ : ℕ} (QM : QuarterModel m₁ m₂ m₃) (S : S3Data QM.T) (l : Fin 3) :
    QF.Fi1 S l := by
  obtain ⟨ED₀⟩ := exists_eigenData QM.T
  exact QF.fi1_of_div (QC2.quarter_fi1Div QD.quarterTangency _root_.S3.QP.quarterPolar response_A
    (BQB.quarterMultOne_of_response response_A) QM S (pruneED ED₀) (pruneED_d ED₀) l)

/-- the charts input of Q37 at every quarter model (`ChartsHypT`), proved: `chartsHypT_quarter` -/
theorem charts_Q (hQU : QuarterUnitaryRankBound) {m₁ m₂ m₃ : ℕ} (QM : QuarterModel m₁ m₂ m₃) (S3 : S3Data QM.T) :
    QE2.ChartsHypT QM.T S3 :=
  S45.BranchLib.chartsHypT_quarter hQU QM S3

end CirclePlan.Assemble

