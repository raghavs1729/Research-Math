import P.QB.ItemsOf
import P.QB.Q37Strong
import P.QB.Q38Reduce
import P.QB.AdaptQA

/-!
# QB/ItemsOf2 — the named inputs after the Q37/Q38 reductions

`QuarterInputs2` replaces `QuarterInputs.q37 : Q37Strong` by `Q37Generic` and `Q37Incidence`
(`q37Strong_of`, which also uses the cover item proved from `cover`), `QuarterInputs.q38 : Q38DegreeZero` by
`Q38Section` (`q38DegreeZero_of`), and drops `q11` (discharged: `q11Claim_proved`).
`QuarterInputs2.toInputs : QuarterInputs2 → QuarterInputs`.
-/

namespace Circle.QB

/-- the named inputs of the quarter theorem besides the unitary rank bound, after the quarter reduction -/
structure QuarterInputs2 : Prop where
  /-- Q13–Q16 (`quarter_bD_eq_bE`) -/
  q16 : Q16Claim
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

theorem QuarterInputs2.toInputs (h : QuarterInputs2) : QuarterInputs where
  q11 := q11Claim_proved
  q16 := h.q16
  chart := h.chart
  projEq := h.projEq
  cover := h.cover
  q37 := q37Strong_of (fun hQU _ _ _ QM S3 => quarter_cover' h.cover hQU QM S3) h.q37gen h.q37inc
  q38 := q38DegreeZero_of h.q38sec

end Circle.QB
