import P.Mono.QGalDistinct
import P.LibBundle.LTensorS5

/-!
# Mono/QGalFinal — `Q36GaloisAbs` with (L.tensor) discharged

(L.tensor) is `LibBundle.s5_lTensor` (P/LibBundle/{Tensor, LTensor, LTensorS5}.lean
copied unchanged). The statements `QSimplePoint`, `Q36GaloisAbs` (Mono/QGalSP) take the absolute irreducibility
`∀ n, 0 < n → Irreducible (substTQ n F)` as a hypothesis on the given cover factor `F` only (not for every
`CoverData1`); apply them to the cover's own `F`.
-/

namespace Circle.Mono.QGal

/-- **the quarter's Galois input (corrected form) from the simple tangency of each phase** -/
theorem q36GaloisAbs_of_simplePoint (hS : QSimplePoint) : Q36GaloisAbs :=
  q36GaloisAbs_of LibBundle.s5_lTensor hS

/-- **the quarter's Galois input (corrected form) from the distinctness of the conjugate factors** -/
theorem q36GaloisAbs_of_distinct' (hD : QPhasesDistinct) : Q36GaloisAbs :=
  q36GaloisAbs_of_distinct LibBundle.s5_lTensor hD

/-- **the quarter's Galois input, corrected form, proved** (no named input: `QPhasesDistinct` is
`qPhasesDistinct`, (L.tensor) is `LibBundle.s5_lTensor`) -/
theorem q36GaloisAbs_proof : Q36GaloisAbs := q36GaloisAbs_of_lTensor LibBundle.s5_lTensor

end Circle.Mono.QGal
