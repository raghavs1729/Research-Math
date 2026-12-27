import P.QD.QD3Q29
import P.QD.QD3Poles
import P.QD.QD3Transl
import P.QD.QD3Form
import P.QD.QD3Gal
import P.QD.QD2Final

/-!
# QD/QD3Final — the field `cover`, Q30 (corrected) and Q31 from Q29 and the Poles statement

`QD2.QuarterSectionNormInput` is proved from `Q29Input` (Q29 conclusion) and `QuarterPolesInput`
(`QD3Section.quarterSectionNormInput_of`).
-/

noncomputable section

namespace Circle.QD3

open QD QD2

/-- **the field `cover` of `QuarterOpenHyps`** from Q29, the Poles statement and the two tangency inputs -/
theorem cover_final3 (h29 : Q29Input) (hP : QuarterPolesInput) (hE : QuarterTangentEInput)
    (hS : QuarterScalarTInput) : CoverField :=
  cover_final2 (quarterSectionNormInput_of h29 hP) hE hS

/-- **Q30, corrected form** -/
theorem quarter_normEstimateC_final3 (h29 : Q29Input) (hP : QuarterPolesInput) : NormEstimateC :=
  quarter_normEstimateC_final2 (quarterSectionNormInput_of h29 hP)

/-- **Q31, word for word** -/
theorem quarter_mixed_zero_final3 (hC : QuarterChartInput) (hone : QuarterOneInput) (h29 : Q29Input)
    (hP : QuarterPolesInput) (hE : QuarterTangentEInput) : quarter_mixed_zeroStatement :=
  quarter_mixed_zero_final2 hC hone (quarterSectionNormInput_of h29 hP) hE

/-- **the field `cover`** from Q29's two halves (`QuarterSectionY0`, `QuarterTranslates`), the Poles statement and the
two tangency inputs -/
theorem cover_final_split (hY0 : QuarterSectionY0) (hTr : QuarterTranslates) (hP : QuarterPolesInput)
    (hE : QuarterTangentEInput) (hS : QuarterScalarTInput) : CoverField :=
  cover_final2 (quarterSectionNormInput_of_some (q29Some_of_split hY0 hTr) hP) hE hS

/-- **Q30, corrected form**, from the same inputs -/
theorem quarter_normEstimateC_split (hY0 : QuarterSectionY0) (hTr : QuarterTranslates) (hP : QuarterPolesInput) :
    NormEstimateC :=
  quarter_normEstimateC_final2 (quarterSectionNormInput_of_some (q29Some_of_split hY0 hTr) hP)

/-- **the field `cover`** with the Poles statement split into its three local parts -/
theorem cover_final_local (hY0 : QuarterSectionY0) (hTr : QuarterTranslates) (hN : QuarterNormPolyInput)
    (hZ : QuarterPolesZeroInf) (hPS : QuarterPolesSimple) (hE : QuarterTangentEInput) (hS : QuarterScalarTInput) :
    CoverField :=
  cover_final_split hY0 hTr (polesInput_of_split hN hZ hPS) hE hS

/-- **the field `cover`** from the finest split: Q29 (a)+(b), the two halves of the translates, the three local parts of
the Poles statement, and the two tangency inputs -/
theorem cover_final_fine (hY0 : QuarterSectionY0) (hG : QuarterTranslatesGalois) (hF : QuarterTranslatesForm)
    (hN : QuarterNormPolyInput) (hZ : QuarterPolesZeroInf) (hPS : QuarterPolesSimple) (hE : QuarterTangentEInput)
    (hS : QuarterScalarTInput) : CoverField :=
  cover_final_local hY0 (quarterTranslates_of hG hF) hN hZ hPS hE hS

/-- **the field `cover`** with the grid half of the translates proved (`quarterTranslatesForm`): seven named inputs -/
theorem cover_final_7 (hY0 : QuarterSectionY0) (hG : QuarterTranslatesGalois) (hN : QuarterNormPolyInput)
    (hZ : QuarterPolesZeroInf) (hPS : QuarterPolesSimple) (hE : QuarterTangentEInput) (hS : QuarterScalarTInput) :
    CoverField :=
  cover_final_fine hY0 hG quarterTranslatesForm hN hZ hPS hE hS

/-- **the field `cover`** with both halves of the translates proved: six named inputs -/
theorem cover_final_6 (hY0 : QuarterSectionY0) (hN : QuarterNormPolyInput) (hZ : QuarterPolesZeroInf)
    (hPS : QuarterPolesSimple) (hE : QuarterTangentEInput) (hS : QuarterScalarTInput) : CoverField :=
  cover_final_7 hY0 quarterTranslatesGalois hN hZ hPS hE hS

end Circle.QD3
