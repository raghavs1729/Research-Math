import P.QB.QuarterFinal3
import P.QB.AdaptS3

/-!
# QB/QuarterFinal4 — the quarter theorem with the focal chart from §3's B3.1

`QuarterInputs4` is `QuarterInputs3` with `chart : FocalChartTrio` replaced by `LineResponseTrio`
(`focalChartTrio_of`, B3.1 over a trio from the proof).
-/

namespace Circle.QB

/-- the named inputs of the quarter theorem (current) -/
structure QuarterInputs4 : Prop where
  /-- Q14–Q16: the boundedness (`prop:w3-bounded`) and `lem:w3-kappa` for a `GoodD` pattern -/
  q16P : QuarterPInput13
  /-- Q17–Q18: a separated rational line response at a trio with `S3Hyp` -/
  line : LineResponseTrio
  /-- Q20 over a trio -/
  projEq : ProjEqTrio
  /-- Q21–Q33 at the quarter, with `𝒲(∏ D_j) ≤ 1/4` -/
  cover : QuarterCoverInput
  /-- Q35, Q36 and the monodromy of the root covering, generically -/
  q37gen : Q37Generic
  /-- the incidence of Q37 near the start -/
  q37inc : Q37Incidence
  /-- the bundle part of Q38 -/
  q38sec : Q38Section

theorem QuarterInputs4.toInputs3 (h : QuarterInputs4) : QuarterInputs3 where
  q16P := h.q16P
  chart := focalChartTrio_of h.line
  projEq := h.projEq
  cover := h.cover
  q37gen := h.q37gen
  q37inc := h.q37inc
  q38sec := h.q38sec

/-- **The quarter theorem (small counts)** from `QuarterInputs4` -/
theorem quarterTheoremSmall_of_inputs4 (hI : QuarterInputs4) : CirclePlan.QuarterTheoremSmall :=
  quarterTheoremSmall_of_inputs3 hI.toInputs3

end Circle.QB
