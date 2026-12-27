import P.QC.QIntMain
import P.QC.QIntReg
import P.QC.QIntChart

/-!
# QC/QIntFinal — `lem:w3-integral`: `QC2.QuarterIntegral` from `lem:w3-polar`(a),(b)

Source: `w3-orbit.tex` l.188–205. **Statement finding** (encoding): the frozen `QuarterIntegral` assumes only that
`i₀` is *a* polar form; the source proof at the points of `𝒮` cites `lem:w3-polar`(c) (uniqueness), which is derived
here (`inactiveRegular`) from `QuarterPolarExists` and `QuarterPolarB`. Exact difference: these two hypotheses.
-/

namespace Circle.QInt

/-- **`lem:w3-integral`** -/
theorem quarterIntegral_of (hE : QC2.QuarterPolarExists) (hb : QC2.QuarterPolarB) : QC2.QuarterIntegral :=
  quarterIntegral_of' chartCompare regOfVal (fun T Y hY h => regSecE_of_val T Y hY h) hE hb

end Circle.QInt

#print axioms Circle.QInt.quarterIntegral_of
