import P.LibBundle.Saturated
import P.S5.KerSec2

/-!
# LibBundle/SaturatedS5 — the circle's library field `saturated` (`S5c.SaturatedSection'`), proved

`S5c.SaturatedSection'` (`P/S5/KerSec2.lean`, unchanged) is `LibBundle.SaturatedSection'` with
`S5c.plk`, `S5c.eMat` (same bodies as the copies); the two agree by unfolding.
-/

namespace LibBundle

/-- **`S5c.SaturatedSection'`** (a saturated subbundle of degree `≥ 0` of a split bundle on `ℙ¹` has a
nonzero section, in complementary Plücker coordinates) -/
theorem s5_saturatedSection' : Circle.S5c.SaturatedSection' := saturatedSection'

end LibBundle
