import P.QB.QuarterFinal8
import P.QB.Q36Phases2

/-!
# QB/QuarterFinal9 — the quarter theorem with Q36's root counts proved from simple roots

`QuarterInputs9` is `QuarterInputs8` with `q36ph : Q36Phases` replaced by `Q36PhaseSimple` (simple nonzero roots
of each phase) and `Q36PhaseDisjoint` (phases without common nonzero root); the finiteness and the count `Q·W/d`
are proved (`q36Phases_of`: extreme coefficients from `generic_low`/`generic_top`, `phase_count`).
-/

namespace Circle.QB

/-- the named inputs of the quarter theorem (current) -/
structure QuarterInputs9 : Prop where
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
  /-- Q38: the section `Σ` of `det ℋ` (`lem:w3-detH`) and `p_H ≥ 2` -/
  q38det : Q38Det2
  /-- library fact: bundles on `ℙ¹` (Grothendieck splitting, `h⁰(𝒪(d)) = d + 1`) -/
  bundle : BundleSections

theorem QuarterInputs9.toInputs8 (h : QuarterInputs9) : QuarterInputs8 where
  q16P := h.q16P
  line := h.line
  projEq := h.projEq
  cover := h.cover
  q35 := h.q35
  q36ph := q36Phases_of h.q36simple h.q36disj
  q36mon := h.q36mon
  q37inc := h.q37inc
  q38det := h.q38det
  bundle := h.bundle

/-- **The quarter theorem (small counts)** from `QuarterInputs9` -/
theorem quarterTheoremSmall_of_inputs9 (hI : QuarterInputs9) : CirclePlan.QuarterTheoremSmall :=
  quarterTheoremSmall_of_inputs8 hI.toInputs8

end Circle.QB
