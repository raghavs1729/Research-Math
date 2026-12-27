import P.Circle.B2Statements

/-!
# S45/BranchLibQBase — the data of a matched minimum used by the section 3 chart and tangency proofs

The proofs of `charts` and `tangency` (copied into `P/S45/BranchLibQ*.lean`
files `P/S3/*`) use a `MatchedMinimum` only through its trio `T`, its counts and `UnitaryRankBound` at it (`hU MM`). `TrioN`
keeps `T`, `counts` (same names) and `rank`; in the copies `(hU : UnitaryRankBound)` became `(hU : True)` and
`hU MM` became `MM.rank`, so the copies compile with `MatchedMinimum` replaced by `TrioN`; a `QuarterModel` gives one.
-/

namespace Circle

/-- a trio with all three counts at least two -/
structure TrioN (m₁ m₂ m₃ : ℕ) where
  T : Trio m₁ m₂ m₃
  counts : 2 ≤ m₁ ∧ 2 ≤ m₂ ∧ 2 ≤ m₃
  /-- the unitary rank bound for `T` (the only use of `UnitaryRankBound` in the copied proofs: `hU MM`) -/
  rank : twoR T ≤ twoK T + 2

end Circle

/-- marker, so that the namespace `S3` exists for `open S3` in the copies -/
def S3.branchLibQMarker : Unit := ()
