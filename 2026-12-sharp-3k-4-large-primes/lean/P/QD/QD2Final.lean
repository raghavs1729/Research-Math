import P.QD.QD2Grid
import P.QD.Final

/-!
# QD/QD2Final — the field `cover`, Q30 (corrected) and Q31 with `NormSpecZInput` replaced by the section input

`NormSpecZInput` is proved from `QuarterSectionNormInput` (`QD2Spec`: `lem:w3-section` (c) = Q29, `N ∈ ℂ(T)[p]`,
and the step "Poles of `N`" of `lem:w3-norm`); the steps "Divisibility" (`QD2Div`) and "Zeros of `L̂`" (no constant
point at `𝒮`, `QD2Grid`; the rest in `QD/Zeros`, `QD/NormZeros`) are proved.
-/

noncomputable section

namespace Circle.QD2

open QD

/-- **`NormSpecZInput` from the section input** -/
theorem normSpecZ_final (hSN : QuarterSectionNormInput) : NormSpecZInput :=
  normSpecZ_of_section hSN noConstantPointS

/-- **the field `cover` of `QuarterOpenHyps`** -/
theorem cover_final2 (hSN : QuarterSectionNormInput) (hE : QuarterTangentEInput) (hS : QuarterScalarTInput) :
    CoverField :=
  cover_final (normSpecZ_final hSN) hE hS

/-- **Q30, corrected form** -/
theorem quarter_normEstimateC_final2 (hSN : QuarterSectionNormInput) : NormEstimateC :=
  quarter_normEstimateC_final (normSpecZ_final hSN)

/-- **Q31, word for word** -/
theorem quarter_mixed_zero_final2 (hC : QuarterChartInput) (hone : QuarterOneInput)
    (hSN : QuarterSectionNormInput) (hE : QuarterTangentEInput) : quarter_mixed_zeroStatement :=
  quarter_mixed_zero_final hC hone (normSpecZ_final hSN) hE

end Circle.QD2
