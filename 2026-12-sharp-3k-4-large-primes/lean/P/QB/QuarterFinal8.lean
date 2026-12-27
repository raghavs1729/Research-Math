import P.QB.QuarterFinal7
import P.QB.Q38Laurent

/-!
# QB/QuarterFinal8 — the quarter theorem with the elementary parts of `Q38Det` proved

`QuarterInputs8` is `QuarterInputs7` with `q38det : Q38Det` replaced by `Q38Det2` (the Laurent form of
`ω(T^Q, X(T))` and its generic kernel dimension `|Idx| − 2r` are proved: `q38Det_of2`).
-/

namespace Circle.QB

/-- the named inputs of the quarter theorem (current) -/
structure QuarterInputs8 : Prop where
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
  /-- Q38: the section `Σ` of `det ℋ` (`lem:w3-detH`) and `p_H ≥ 2` -/
  q38det : Q38Det2
  /-- library fact: bundles on `ℙ¹` (Grothendieck splitting, `h⁰(𝒪(d)) = d + 1`) -/
  bundle : BundleSections

theorem QuarterInputs8.toInputs7 (h : QuarterInputs8) : QuarterInputs7 where
  q16P := h.q16P
  line := h.line
  projEq := h.projEq
  cover := h.cover
  q35 := h.q35
  q36ph := h.q36ph
  q36mon := h.q36mon
  q37inc := h.q37inc
  q38det := q38Det_of2 h.q38det
  bundle := h.bundle

/-- **The quarter theorem (small counts)** from `QuarterInputs8` -/
theorem quarterTheoremSmall_of_inputs8 (hI : QuarterInputs8) : CirclePlan.QuarterTheoremSmall :=
  quarterTheoremSmall_of_inputs7 hI.toInputs7

end Circle.QB
