import P.QB.QuarterFinal11
import P.QB.Q38NoBundle

/-!
# QB/QuarterFinal12 — the quarter theorem without the library fact on bundles

`QuarterInputs12` is `QuarterInputs11` without `bundle : BundleSections`: the special case of Grothendieck's
splitting theorem used (window sections of a subbundle with a nonzero window Plücker section) is proved
elementarily (`Bundle.core_sections`, `Bundle.bundleSectionsNE`: saturation and column reduction of a polynomial
kernel basis), and `Q38Section` follows from `Q38Det3` alone (`q38Section_of_det`).
-/

namespace Circle.QB

/-- the named inputs of the quarter theorem (current) -/
structure QuarterInputs12 : Prop where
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

theorem QuarterInputs12.toInputs6 (h : QuarterInputs12) : QuarterInputs6 where
  q16P := h.q16P
  line := h.line
  projEq := h.projEq
  cover := h.cover
  q35 := h.q35
  q36ph := q36Phases_of (q36PhaseSimple_of h.q36simple) (q36PhaseDisjoint_of h.q36simple)
  q36mon := h.q36mon
  q37inc := h.q37inc
  q38sec := q38Section_of_det (q38Det_of2 (q38Det2_of3 h.q38det))

/-- **The quarter theorem (small counts)** from `QuarterInputs12` -/
theorem quarterTheoremSmall_of_inputs12 (hI : QuarterInputs12) : CirclePlan.QuarterTheoremSmall :=
  quarterTheoremSmall_of_inputs6 hI.toInputs6

end Circle.QB
