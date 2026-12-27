import P.QB.QuarterFinal6
import P.QB.Q38Bundle

/-!
# QB/QuarterFinal7 — the quarter theorem with Q38's library fact separated

`QuarterInputs7` is `QuarterInputs6` with `q38sec : Q38Section` replaced by the library fact
`BundleSections` (Grothendieck's splitting theorem on `ℙ¹` with `h⁰(𝒪(d)) = d + 1`, in the concrete form used)
and the quarter input `Q38Det` (the section `Σ` of `det ℋ`, `lem:w3-detH`); `q38Section_of`.
-/

namespace Circle.QB

/-- the named inputs of the quarter theorem (current) -/
structure QuarterInputs7 : Prop where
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
  /-- Q38: the section `Σ` of `det ℋ` (`lem:w3-detH`) -/
  q38det : Q38Det
  /-- library fact: bundles on `ℙ¹` (Grothendieck splitting, `h⁰(𝒪(d)) = d + 1`) -/
  bundle : BundleSections

theorem QuarterInputs7.toInputs6 (h : QuarterInputs7) : QuarterInputs6 where
  q16P := h.q16P
  line := h.line
  projEq := h.projEq
  cover := h.cover
  q35 := h.q35
  q36ph := h.q36ph
  q36mon := h.q36mon
  q37inc := h.q37inc
  q38sec := q38Section_of h.bundle h.q38det

/-- **The quarter theorem (small counts)** from `QuarterInputs7` -/
theorem quarterTheoremSmall_of_inputs7 (hI : QuarterInputs7) : CirclePlan.QuarterTheoremSmall :=
  quarterTheoremSmall_of_inputs6 hI.toInputs6

end Circle.QB
