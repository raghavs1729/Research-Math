import P.LibBundle.Bundle
import P.QB.Q38Bundle

/-!
# LibBundle/BundleQB — the quarter's library field `bundle` (`QB.BundleSections`), proved

`QB.BundleSections` (`P/QB/Q38Bundle.lean`, unchanged) is `LibBundle.BundleSections` with the window
definitions of that file; the two agree by unfolding.
-/

namespace LibBundle

/-- **`QB.BundleSections`** (Grothendieck's splitting theorem on `ℙ¹` in the form used by Q38) -/
theorem qb_bundleSections : Circle.QB.BundleSections := bundleSections

end LibBundle
