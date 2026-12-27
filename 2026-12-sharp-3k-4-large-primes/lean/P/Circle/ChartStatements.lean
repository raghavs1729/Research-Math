import P.Circle.Chart
import P.Circle.S3Statements

/-!
# Circle/ChartStatements — B3.2, B3.5, B3.6, B3.7 (focallocus.md l.58–72, focalpole.md l.20–45,
focalcentral.md l.11–186)

All statements are at chart points `(t, v)` with
`0 < |t| < ε`, `v ∈ E`, `|v − v₀| < ρ` of a chart with `IsFocalChart`, for the separated
chart of `focalGraph_product` (B3.4) where needed; claim (4) enters as `hb4`. The limits at `t = 0`
(regular continuation of `K`, `θ = S − J_L − γJ`) are stated only through `ρ(0, v) = 1`
(`normalMaps`); the continuation of `K` to `t = 0` is not defined here (UNCLEAR U18, B-1).
-/

open Matrix

noncomputable section

namespace Circle

variable {m₁ m₂ m₃ : ℕ}

/-- chart points -/
def FocalChart.Pt (G : FocalChart m₁ m₂ m₃) (t : ℂ) (v : Idx m₁ m₂ m₃ → ℂ) : Prop :=
  0 < ‖t‖ ∧ ‖t‖ < G.ε ∧ v ∈ (zeroSum : Submodule ℂ (Idx m₁ m₂ m₃ → ℂ)) ∧ ‖v - G.v₀‖ < G.ρ


end Circle
