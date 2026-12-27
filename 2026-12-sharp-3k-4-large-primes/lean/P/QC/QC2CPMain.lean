import P.QC.QC2CPAdapter
import P.QC.QC2CPStep2h
import P.QC.QC2CPStep3
import P.QC.QC2CPStep2
import P.QC.QC2CPWindow
import P.QC.AlgBranchQuarterClosureProof

/-!
# QC/QC2CPMain — `lem:w3-cp` (`QuarterCP`) from the steps still open

Proved here (compiles, standard axioms): `quarterCP_of_1` (`QuarterCP` from `CPStep1`, `QC2.QuarterIntegral` and
`Nonempty (S3Data QM.T)`), `cpStep2 : QuarterIntegral → CPStep2`, `quarterCP_of_12` (`QuarterCP` from `CPStep1`, `CPStep2` and
`Nonempty (S3Data QM.T)`; step 3 is `cpStep3`) and `quarterCP_of_open` — `QuarterCP` from the frozen statements `CPStep1`
(the norm), `CPStep2` (`𝖥 ∈ ℂ(P)`), `CPStep3` (`T ↦ qT` and the limits) and `Nonempty (S3Data QM.T)`. The other steps
are proved: `cpStep2h`, `cpStep4a`, `cpStep4` (with `suDense`), and the group hypothesis is discharged by the block-A
theorem `QC.AlgBranchQG.quarterGroupClosure` through `groupClosureCP_of`.
-/

namespace Circle.QC2.CP

/-- the group hypothesis in the form used here, without hypotheses -/
theorem groupClosureCP {m₁ m₂ m₃ : ℕ} (QM : QuarterModel m₁ m₂ m₃) : GroupClosureCP QM :=
  groupClosureCP_of QM (QC.AlgBranchQG.quarterGroupClosure QM)

/-- **`lem:w3-cp` from steps 1, 2, 3** -/
theorem quarterCP_of_open (h1 : CPStep1) (h2 : CPStep2) (h3 : CPStep3)
    (hSD : ∀ {m₁ m₂ m₃ : ℕ} (QM : QuarterModel m₁ m₂ m₃), Nonempty (S3Data QM.T)) : QuarterCP :=
  quarterCP_of_steps h1 h2 cpStep2h h3 hSD (fun QM => groupClosureCP QM) cpStep4a

/-- **`lem:w3-cp` from steps 1 and 2** (step 3 is proved: `cpStep3`) -/
theorem quarterCP_of_12 (h1 : CPStep1) (h2 : CPStep2)
    (hSD : ∀ {m₁ m₂ m₃ : ℕ} (QM : QuarterModel m₁ m₂ m₃), Nonempty (S3Data QM.T)) : QuarterCP :=
  quarterCP_of_open h1 h2 cpStep3 hSD

/-- **step 2** from `lem:w3-integral` (the window of the Pfaffians is proved: `psi_window`) -/
theorem cpStep2 (hInt : QuarterIntegral) : CPStep2 :=
  cpStep2_of hInt (fun QM => psi_window QM)

/-- **`lem:w3-cp`** from step 1 (the norm), `lem:w3-integral` and `Nonempty (S3Data QM.T)` -/
theorem quarterCP_of_1 (h1 : CPStep1) (hInt : QuarterIntegral)
    (hSD : ∀ {m₁ m₂ m₃ : ℕ} (QM : QuarterModel m₁ m₂ m₃), Nonempty (S3Data QM.T)) : QuarterCP :=
  quarterCP_of_12 h1 (cpStep2 hInt) hSD

end Circle.QC2.CP

#print axioms Circle.QC2.CP.groupClosureCP
#print axioms Circle.QC2.CP.quarterCP_of_open
#print axioms Circle.QC2.CP.quarterCP_of_12
#print axioms Circle.QC2.CP.cpStep2
#print axioms Circle.QC2.CP.quarterCP_of_1
