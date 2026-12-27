import P.QB.QuarterFinal4
import P.QB.Q37Generic2

/-!
# QB/QuarterFinal5 — the quarter theorem with Q35 in place of Q36's last assertion

`QuarterInputs5` is `QuarterInputs4` with `q37gen : Q37Generic` replaced by `Q37Generic2` (Q35 generic
injectivity, phase counts and monodromy; `q37Generic_of2`).
-/

namespace Circle.QB

/-- the named inputs of the quarter theorem (current) -/
structure QuarterInputs5 : Prop where
  /-- Q14–Q16: the boundedness (`prop:w3-bounded`) and `lem:w3-kappa` for a `GoodD` pattern -/
  q16P : QuarterPInput13
  /-- Q17–Q18: a separated rational line response at a trio with `S3Hyp` -/
  line : LineResponseTrio
  /-- Q20 over a trio -/
  projEq : ProjEqTrio
  /-- Q21–Q33 at the quarter, with `𝒲(∏ D_j) ≤ 1/4` -/
  cover : QuarterCoverInput
  /-- Q35 (generic injectivity), Q36 (phase counts) and the monodromy of the root covering -/
  q37gen : Q37Generic2
  /-- the incidence of Q37 near the start -/
  q37inc : Q37Incidence
  /-- the bundle part of Q38 -/
  q38sec : Q38Section

theorem QuarterInputs5.toInputs4 (h : QuarterInputs5) : QuarterInputs4 where
  q16P := h.q16P
  line := h.line
  projEq := h.projEq
  cover := h.cover
  q37gen := q37Generic_of2 h.q37gen
  q37inc := h.q37inc
  q38sec := h.q38sec

/-- **The quarter theorem (small counts)** from `QuarterInputs5` -/
theorem quarterTheoremSmall_of_inputs5 (hI : QuarterInputs5) : CirclePlan.QuarterTheoremSmall :=
  quarterTheoremSmall_of_inputs4 hI.toInputs4

end Circle.QB
