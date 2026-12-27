import P.QD.CoverTangent
import P.QD.Dist
import P.QD.Norm
import P.QD.NormZeros
import P.QD.Chart19

/-!
# QD/Final — the field `cover` and Q27, Q28, Q30 (corrected), Q31 from the remaining named inputs

Remaining inputs (all statements of the paper read at the quarter):

* `NormSpecZInput` (`QD/NormZeros`) — the steps Divisibility and Poles of `N` of `lem:w3-norm` for `L̂(·, p₀)`
  (with the section of `lem:w3-section` (c), i.e. Q29); the step Zeros of `L̂` and the counting are proved;
* `QuarterScalarTInput` (`QD/CoverTangent`) — `prop:w3-cover`, `prop:w3-sep` (a)–(d) as source-level scalar data;
* `QuarterTangentEInput` (`QD/NormBridge`) — B4.7 (d) at the quarter (`lem:w2-tangdiv` (c));
* `QuarterChartInput` (`QD/Dist`) — section 4's chart inputs (N), (C), (L), (Sub) at some member of `Δ`;
* `QuarterOneInput` (`QD/Mixed`) — the vanishing at `z = 1` of `prop:w2-mixed`.

Q30 is proved in the corrected form `NormEstimateC` (statement finding, `QD/NormC`; form contradicts
every active orbit, `QD/Q30False`).
-/

noncomputable section

namespace Circle.QD

/-- **the field `cover` of `QuarterOpenHyps`** from the remaining inputs -/
theorem cover_final (hZ : NormSpecZInput) (hE : QuarterTangentEInput) (hS : QuarterScalarTInput) :
    CoverField :=
  cover_of_C (normEstimate_of_Z hZ) hE hS

/-- **Q30, corrected form** -/
theorem quarter_normEstimateC_final (hZ : NormSpecZInput) : NormEstimateC :=
  normEstimate_of_Z hZ

/-- **Q31, word for word** -/
theorem quarter_mixed_zero_final (hC : QuarterChartInput) (hone : QuarterOneInput) (hZ : NormSpecZInput)
    (hE : QuarterTangentEInput) : quarter_mixed_zeroStatement :=
  quarter_mixed_zero_chart hC hone (normCount2_of_C (normEstimate_of_Z hZ) hE)

/-- **Q27, word for word** -/
theorem quarter_activeLeaves_final (hC : QuarterChartInput) : quarter_activeLeavesStatement :=
  quarter_activeLeaves_chart hC

/-- **Q28, word for word** -/
theorem quarter_logEquations_final (hC : QuarterChartInput) : quarter_logEquationsStatement :=
  quarter_logEquations_chart hC

end Circle.QD
