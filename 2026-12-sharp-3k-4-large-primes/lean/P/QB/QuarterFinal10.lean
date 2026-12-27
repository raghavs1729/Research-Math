import P.QB.QuarterFinal9
import P.QB.PH

/-!
# QB/QuarterFinal10 — the quarter theorem with `p_H ≥ 2` proved

`QuarterInputs10` is `QuarterInputs9` with `q38det : Q38Det2` replaced by `Q38Det3` (without `p_H ≥ 2`, proved:
`pH_ge_two`, from Q11 and `MaxPt.finrank_H_add`).
-/

namespace Circle.QB

/-- the named inputs of the quarter theorem (current) -/
structure QuarterInputs10 : Prop where
  /-- Q14–Q16: the boundedness (`prop:w3-bounded`) and `lem:w3-kappa` for a `GoodD` pattern -/
  q16P : QuarterPInput13
  /-- Q17–Q18: a separated rational line response at a trio with `S3Hyp` -/
  line : LineResponseTrio
  /-- Q20 over a trio -/
  projEq : ProjEqTrio
  /-- Q21–Q33 at the quarter, with `𝒲(∏ D_j) ≤ 1/4` -/
  cover : QuarterCoverInput
  /-- Q35: `lem:w3-inj` -/
  q35 : Q35Generic
  /-- Q36: `lem:w3-phases`, simple nonzero roots of the phases -/
  q36simple : Q36PhaseSimple
  /-- Q36: `lem:w3-phases`, phases without common nonzero root -/
  q36disj : Q36PhaseDisjoint
  /-- Q36: `lem:w3-phases`, monodromy (deck step of `lem:w3-unmarked`) -/
  q36mon : Q36Monodromy
  /-- Q37: `lem:w3-incidence` and the genericity of a point of the incidence -/
  q37inc : Q37Incidence
  /-- Q38: the section `Σ` of `det ℋ` (`lem:w3-detH`) -/
  q38det : Q38Det3
  /-- library fact: bundles on `ℙ¹` (Grothendieck splitting, `h⁰(𝒪(d)) = d + 1`) -/
  bundle : BundleSections

theorem QuarterInputs10.toInputs9 (h : QuarterInputs10) : QuarterInputs9 where
  q16P := h.q16P
  line := h.line
  projEq := h.projEq
  cover := h.cover
  q35 := h.q35
  q36simple := h.q36simple
  q36disj := h.q36disj
  q36mon := h.q36mon
  q37inc := h.q37inc
  q38det := q38Det2_of3 h.q38det
  bundle := h.bundle

/-- **The quarter theorem (small counts)** from `QuarterInputs10` -/
theorem quarterTheoremSmall_of_inputs10 (hI : QuarterInputs10) : CirclePlan.QuarterTheoremSmall :=
  quarterTheoremSmall_of_inputs9 hI.toInputs9

end Circle.QB
