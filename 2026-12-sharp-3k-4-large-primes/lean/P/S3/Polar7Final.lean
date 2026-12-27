import P.S3.Polar7Join
import P.S3.PolarBAdapt

/-!
# S3/Polar7Final — B3.14 (`S3.PolarAtGap`, `S3.PolarGap`) from the scalar test alone

(iii) is `S3.PB.polarIIbH_of MM S3 hsc Rsp : PolarIIbH MM.T Rsp` (P/S3/PolarB*.lean, copied unchanged from); (ii) is `S3.F7.polarIIaGap_MM` (transport = the orbit argument's
`transportGap_body_MM`); the join uses `polarGap_of_A`. The only hypothesis left is
`MM.T.ScalarTest` (claim (4) interface input; `CirclePlan.Assemble.scalarTest_of`, from claim (1)).
-/

open MvPolynomial Circle

noncomputable section

namespace S3.F7

variable {m₁ m₂ m₃ : ℕ}

/-- **`PolarIIGap` from the scalar test** -/
theorem polarIIGap_of_scalarTest (MM : MatchedMinimum m₁ m₂ m₃) (S3 : S3Data MM.T) (hsc : MM.T.ScalarTest) :
    PolarIIGap MM S3.Rsp :=
  PB.polarIIGap_of_A MM S3 hsc S3.Rsp (polarIIaGap_MM MM S3)

/-- **B3.14, `PolarGap`, from the scalar test** -/
theorem polarGap_of_scalarTest (MM : MatchedMinimum m₁ m₂ m₃) (S3 : S3Data MM.T) (hsc : MM.T.ScalarTest) :
    PolarGap MM S3.Rsp :=
  PB.polarGap_of_A MM S3 hsc (polarIIaGap_MM MM S3)

/-- **B3.14, `PolarAtGap` (the common form), from the scalar test**, for `0 < q₀`, `2m₃+1 ≤ L` -/
theorem polarAtGap_of_scalarTest (MM : MatchedMinimum m₁ m₂ m₃) (S3 : S3Data MM.T) (hsc : MM.T.ScalarTest)
    (dF L q₀ : ℕ) (hq : 0 < q₀) (hL : 2 * m₃ + 1 ≤ L) : PolarAtGap MM S3.Rsp dF L q₀ :=
  polarAtGap_of_iii MM S3 (PB.polarIIbH_of MM S3 hsc S3.Rsp) dF L q₀ hq hL

end S3.F7
