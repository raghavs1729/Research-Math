import P.QC.QIntDegFinal
import P.QC.SatBasisBridge
import P.QC.CP1Pf

/-!
# QC/QIntDegFinal2 — `lem:w3-degU` with the two library facts discharged

`SatBasisBridge.lean`, `SatBasisProof.lean` copied unchanged; `CP1Pf.lean` copied
unchanged. Remaining hypotheses: Q11, `lem:w3-polar`(a),(b) (or `QuarterIntegral`), `S3Data`.
-/

namespace Circle.QInt

/-- **`lem:w3-degU`**, library facts proved -/
theorem quarterDegU0_of_polar' (h11 : ∀ {m₁ m₂ m₃ : ℕ} (QM : QuarterModel m₁ m₂ m₃), twoR QM.T = twoK QM.T + 2)
    (hE : QC2.QuarterPolarExists) (hb : QC2.QuarterPolarB)
    (hSD : ∀ {m₁ m₂ m₃ : ℕ} (QM : QuarterModel m₁ m₂ m₃), Nonempty (S3Data QM.T)) :
    QBun.QuarterDegU0 :=
  quarterDegU0_of_polar QC.satBasisHyp QC.pfPluckerHyp h11 hE hb hSD

end Circle.QInt

#print axioms Circle.QInt.quarterDegU0_of_polar'
