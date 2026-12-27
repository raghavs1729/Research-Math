import P.QB.QuarterFinal2
import P.QB.AdaptQA3

/-!
# QB/QuarterFinal3 — the quarter theorem (small counts) without the unitary rank bound as hypothesis

`QuarterUnitaryRankBound` is proved and Q16 is taken in the current form, its analytic input
`QA.QuarterPInput` with input 2 (proved by the quarter rank) removed (`QuarterPInput13`).
-/

namespace Circle.QB

/-- the named inputs of the quarter theorem after the quarter reduction (no unitary rank bound; Q16 in the form) -/
structure QuarterInputs3 : Prop where
  /-- Q14–Q16: the boundedness (`prop:w3-bounded`) and `lem:w3-kappa` for a `GoodD` pattern -/
  q16P : QuarterPInput13
  /-- Q17–Q18 over a trio -/
  chart : FocalChartTrio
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

theorem QuarterInputs3.toInputs2 (h : QuarterInputs3) : QuarterInputs2 where
  q16 := q16Claim_of (quarterPInput_of13 h.q16P)
  chart := h.chart
  projEq := h.projEq
  cover := h.cover
  q37gen := h.q37gen
  q37inc := h.q37inc
  q38sec := h.q38sec

/-- **The quarter theorem (small counts)** from `QuarterInputs3` alone -/
theorem quarterTheoremSmall_of_inputs3 (hI : QuarterInputs3) : CirclePlan.QuarterTheoremSmall :=
  quarterTheoremSmall_of_inputs2 hI.toInputs2 quarterUnitaryRankBound_proved

end Circle.QB
