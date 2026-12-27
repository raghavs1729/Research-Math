import P.Bridge.Assemble.TheoremC
import P.Circle.Assemble.CircleFinal
import P.Circle.Assemble.QuarterFinal

/-!
# The large-primes theorem (Theorem C), with no hypothesis

`BridgePlan.Assemble.theoremC_final` (the bridge) applied to Theorem A (`CirclePlan.Assemble.circle_final`) and
Theorem B′ (`CirclePlan.Assemble.quarter_final`).
-/

namespace BridgePlan.Assemble

/-- **Theorem C** -/
theorem largePrimeTheorem_final : BridgePlan.LargePrimeTheorem :=
  theoremC_final CirclePlan.Assemble.circle_final CirclePlan.Assemble.quarter_final

end BridgePlan.Assemble

#print axioms BridgePlan.Assemble.largePrimeTheorem_final
#check @BridgePlan.Assemble.largePrimeTheorem_final
#print BridgePlan.LargePrimeTheorem
