import P.Circle.B2Statements

/-!
# S45/ChartTrio — the facts about `MatchedMinimum` used by the graph point (B6), as a bundle over the trio

The dependency cone of `Circle.S45.exists_graphPoint_frame` (2064 constants of this project, 161 modules) reads a
`MatchedMinimum` only through: the trio `MM.T`; the positivity of the three counts (`MM.minimal` in
`S45.jointDecomp_proof`, `MM.counts` in `S3.nonempty3_of_MM`); and `UnitaryRankBound` applied to `MM`
(`twoR MM.T ≤ twoK MM.T + 2`). `ChartTrio T` holds exactly these; `ChartTrio.ofMM` is its instance from a matched
minimum. The quarter instance (`QuarterModel.counts`, `QuarterUnitaryRankBound`) lives in the quarter project.
-/

namespace Circle

namespace S45

variable {m₁ m₂ m₃ : ℕ}

/-- the trio-level facts used by the chart theorems behind the graph point -/
structure ChartTrio (T : Trio m₁ m₂ m₃) : Prop where
  pos : 0 < m₁ ∧ 0 < m₂ ∧ 0 < m₃
  rank : twoR T ≤ twoK T + 2

theorem ChartTrio.ofMM (hU : UnitaryRankBound) (MM : MatchedMinimum m₁ m₂ m₃) : ChartTrio MM.T :=
  ⟨⟨by have := MM.counts.1; omega, by have := MM.counts.2.1; omega, by have := MM.counts.2.2; omega⟩, hU MM⟩

end S45

end Circle
