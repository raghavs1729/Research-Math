import P.Bridge.Defs

/-!
# Auxiliary argument of the bridge

`OpenHyps` is an empty structure. Its constructor supplies this argument of
`bridge_small_of` and `theoremC_of` without additional hypotheses.
-/

namespace BridgePlan.Assemble

open LowDensity

/-- Empty input of `bridge_small_of` and `theoremC_of`, proved by `⟨⟩`. -/
structure OpenHyps : Prop

end BridgePlan.Assemble
