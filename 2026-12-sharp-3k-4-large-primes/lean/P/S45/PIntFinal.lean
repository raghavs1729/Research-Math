-- DRAFT: never compiled (argument stopped on the owner's rule). Nothing here is claimed proved.
import P.S45.PIntCases
import P.S45.PIntDer
import P.S45.PIntEigen
import P.S45.PIntJac
import P.S45.PIntGrid

/-!
# S45/PIntFinal — block I of the one-pole grid: integrality off `𝒮` (corrected form)

`integralOffS0 : IntegralOffS0` — the frozen `Sep.IntegralOffS` with the point `T = 1` excluded as well (statement
finding in `PIntDefs.lean`). Source: `w2-a7.tex` l.652–655, `w2-a6.tex` l.868–872.
-/

namespace Circle.S45.PInt

/-- **block I (corrected form)** -/
theorem integralOffS0 : IntegralOffS0 :=
  integralOffS0_of gridData pDerExists eigenRoot kerA jacA

end Circle.S45.PInt

#print axioms Circle.S45.PInt.integralOffS0
