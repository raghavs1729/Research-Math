import P.QB.QuarterFinal5
import P.QB.Q37Split

/-!
# QB/QuarterFinal6 — the quarter theorem with one input per lemma of the source for Q35–Q37

`QuarterInputs6` is `QuarterInputs5` with `q37gen : Q37Generic2` split into `Q35Generic` (`lem:w3-inj`),
`Q36Phases` (`lem:w3-phases`, first part) and `Q36Monodromy` (`lem:w3-phases`, second part).
-/

namespace Circle.QB

/-- the named inputs of the quarter theorem (current) -/
structure QuarterInputs6 : Prop where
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
  /-- Q36: `lem:w3-phases`, phase root counts -/
  q36ph : Q36Phases
  /-- Q36: `lem:w3-phases`, monodromy (deck step of `lem:w3-unmarked`) -/
  q36mon : Q36Monodromy
  /-- Q37: `lem:w3-incidence` and the genericity of a point of the incidence -/
  q37inc : Q37Incidence
  /-- Q38: the bundle part (`lem:w3-detH`, Grothendieck) -/
  q38sec : Q38Section

theorem QuarterInputs6.toInputs5 (h : QuarterInputs6) : QuarterInputs5 where
  q16P := h.q16P
  line := h.line
  projEq := h.projEq
  cover := h.cover
  q37gen := q37Generic2_of h.q35 h.q36ph h.q36mon
  q37inc := h.q37inc
  q38sec := h.q38sec

/-- **The quarter theorem (small counts)** from `QuarterInputs6` -/
theorem quarterTheoremSmall_of_inputs6 (hI : QuarterInputs6) : CirclePlan.QuarterTheoremSmall :=
  quarterTheoremSmall_of_inputs5 hI.toInputs5

end Circle.QB
