import P.QB.QuarterFinal10
import P.QB.Q36Simple

/-!
# QB/QuarterFinal11 — the quarter theorem with one simplicity input for Q36

`QuarterInputs11` is `QuarterInputs10` with `q36simple : Q36PhaseSimple` and `q36disj : Q36PhaseDisjoint`
replaced by the single input `Q36RootSimple` (generic simple nonzero roots of `P = f_l(T^Q, X(T))`):
by (7) the multiplicity of a nonzero root of `P` is the sum of its multiplicities in the phases
(`phases_of_simple`, `q36PhaseSimple_of`, `q36PhaseDisjoint_of`).
-/

namespace Circle.QB

/-- the named inputs of the quarter theorem (current) -/
structure QuarterInputs11 : Prop where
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
  /-- Q36: `lem:w3-phases`, simple nonzero roots of `P` -/
  q36simple : Q36RootSimple
  /-- Q36: `lem:w3-phases`, monodromy (deck step of `lem:w3-unmarked`) -/
  q36mon : Q36Monodromy
  /-- Q37: `lem:w3-incidence` and the genericity of a point of the incidence -/
  q37inc : Q37Incidence
  /-- Q38: the section `Σ` of `det ℋ` (`lem:w3-detH`) -/
  q38det : Q38Det3
  /-- library fact: bundles on `ℙ¹` (Grothendieck splitting, `h⁰(𝒪(d)) = d + 1`) -/
  bundle : BundleSections

theorem QuarterInputs11.toInputs10 (h : QuarterInputs11) : QuarterInputs10 where
  q16P := h.q16P
  line := h.line
  projEq := h.projEq
  cover := h.cover
  q35 := h.q35
  q36simple := q36PhaseSimple_of h.q36simple
  q36disj := q36PhaseDisjoint_of h.q36simple
  q36mon := h.q36mon
  q37inc := h.q37inc
  q38det := h.q38det
  bundle := h.bundle

/-- **The quarter theorem (small counts)** from `QuarterInputs11` -/
theorem quarterTheoremSmall_of_inputs11 (hI : QuarterInputs11) : CirclePlan.QuarterTheoremSmall :=
  quarterTheoremSmall_of_inputs10 hI.toInputs10

end Circle.QB
