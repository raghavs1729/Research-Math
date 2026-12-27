import P.LibBundle.LTensor
import P.S5.TwoPrime

/-!
# LibBundle/LTensorS5 — the library fact `Circle.S5c.LTensor`, proved

`Circle.S5c.LTensor` (`P/S5/TwoPrime.lean`, unchanged) has the same body as `LibBundle.LTensor`.
-/

namespace LibBundle

/-- **`Circle.S5c.LTensor`**: prime polynomials in disjoint variables over `ℂ` generate a prime ideal -/
theorem s5_lTensor : Circle.S5c.LTensor := lTensor

end LibBundle
