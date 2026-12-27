import P.Reduction.Assembly
import P.Linalg.MatchedMin
import P.Kneser.RectBridge

/-!
# The reduction connected to B1.7–B1.11 (merged)

`existsMatchedMinimum_of_polytopeBad`: `ExistsMatchedMinimum` from `Circle.PolytopeBad` (B1.6), via
`Circle.exists_matchedMinimum_of` with M1 and B1.4 proved here.
`circleTheorem_of_polytopeBad`: the circle theorem from B1.6 and the absence of matched minima.
-/

noncomputable section

namespace Reduction

open Circle

/-- B1.4 (least form) in the shape of the linalg hypothesis `RectLeast` -/
theorem rectLeast_holds : RectLeast := fun T hm₁ hm₂ hT h hh u v huv hA hB =>
  rectification_least' T hm₁ hm₂ hT h hh u v huv hA hB

theorem existsMatchedMinimum_of_polytopeBad (hpoly : PolytopeBad) : ExistsMatchedMinimum :=
  fun T hm₁ hm₂ hm₃ hT hbad =>
    exists_matchedMinimum_of circleSumsetIneq_holds hpoly rectLeast_holds T hm₁ hm₂ hm₃ hT hbad

/-- **B1.12 from B1.6**: the circle theorem holds if no matched minimum exists -/
theorem circleTheorem_of_polytopeBad (hpoly : PolytopeBad)
    (h : ∀ m₁ m₂ m₃, IsEmpty (MatchedMinimum m₁ m₂ m₃)) : CirclePlan.CircleTheorem :=
  circleTheorem_of_no_matchedMinimum' (existsMatchedMinimum_of_polytopeBad hpoly) h

end Reduction
