import P.QC.QIntDeg
import P.QC.QIntDegCore
import P.QC.QIntCompl
import P.QC.QIntFinal

/-!
# QC/QIntDegFinal — `lem:w3-degU`: `QBun.QuarterDegU0`

Source: `w3-orbit.tex` l.207–222. Inputs: `deg ℋ_Q ≥ 0` (`QC.quarter_degrees_kernel`: `SatBasisHyp`, `PfPluckerHyp`,
Q11), `lem:w3-integral` (`QuarterIntegral`, or `lem:w3-polar`(a),(b) through `quarterIntegral_of`).
**Statement finding**: `QuarterDegU0` has no `S3Data` argument, while `QuarterIntegral` (and `lem:w3-polar`, through
the response vector) is stated at an `S3Data`; exact difference of the theorem proved here: the hypothesis
`∀ QM, Nonempty (S3Data QM.T)`.
-/

namespace Circle.QInt

/-- **`lem:w3-degU`** from `lem:w3-integral` -/
theorem quarterDegU0_of (hSat : QC.SatBasisHyp) (hPf : QC.PfPluckerHyp)
    (h11 : ∀ {m₁ m₂ m₃ : ℕ} (QM : QuarterModel m₁ m₂ m₃), twoR QM.T = twoK QM.T + 2)
    (hInt : QC2.QuarterIntegral)
    (hSD : ∀ {m₁ m₂ m₃ : ℕ} (QM : QuarterModel m₁ m₂ m₃), Nonempty (S3Data QM.T)) :
    QBun.QuarterDegU0 :=
  quarterDegU0_of' degCore inactiveComplement hSat hPf h11 hInt hSD

/-- **`lem:w3-degU`** from `lem:w3-polar`(a),(b) -/
theorem quarterDegU0_of_polar (hSat : QC.SatBasisHyp) (hPf : QC.PfPluckerHyp)
    (h11 : ∀ {m₁ m₂ m₃ : ℕ} (QM : QuarterModel m₁ m₂ m₃), twoR QM.T = twoK QM.T + 2)
    (hE : QC2.QuarterPolarExists) (hb : QC2.QuarterPolarB)
    (hSD : ∀ {m₁ m₂ m₃ : ℕ} (QM : QuarterModel m₁ m₂ m₃), Nonempty (S3Data QM.T)) :
    QBun.QuarterDegU0 :=
  quarterDegU0_of hSat hPf h11 (quarterIntegral_of hE hb) hSD

end Circle.QInt

#print axioms Circle.QInt.quarterDegU0_of
#print axioms Circle.QInt.quarterDegU0_of_polar
