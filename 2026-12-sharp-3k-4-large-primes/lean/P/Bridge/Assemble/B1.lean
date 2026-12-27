import P.Bridge.Extremal.Sequence
import P.Bridge.Extremal.Covers
import P.Bridge.Assemble.LowDensityHyps

/-!
# Growth of the excess along a sequence of extremal failures

The density bounds from `density_window'` give `r₀ ≤ r` eventually for every fixed threshold
`r₀`. The bound `TrioT63` coincides with `T63Hyp` by definition.
-/

open Filter

namespace BridgePlan.Assemble

/-- Along a `FailSeq`, `r₀ ≤ r` eventually (`density_window'` under `trio_T63`). -/
theorem eventually_r_ge_A (hT : TrioT63) (F : FailSeq) (r₀ : ℤ) : ∀ᶠ n in Uf, r₀ ≤ F.r n :=
  (tendsto_atTop.1 (density_window' hT F).2.2) r₀

end BridgePlan.Assemble
