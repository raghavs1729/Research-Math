import P.Circle.S45Statements

/-!
# Circle/QStatements — statements of QUARTER.md (BLUEPRINT-QUARTER Q1–Q40, assembly level)

The model is `QuarterModel` (BLUEPRINT-QUARTER standing data SD1–SD4:
three lists of at least **three** arcs each (since : target `QuarterTheoremSmall`, see below),
not three mutual translates when all counts are three, every mass `1/4`, lift avoidance, aperiodicity, rational
endpoints). It reuses the §2–§5 definitions (`twoR`, `twoK`, `jOf`, `bD`, `bE`, `S3Data`, `width`, …),
which are stated for an arbitrary `Trio`.

Named hypothesis owned by `lean/P/Fuchs/` (+ the Lie-theoretic items Q6–Q7, MISSING M12):
`QuarterUnitaryRankBound` (Q3–Q9). Intermediate items Q13–Q15, Q21–Q31, Q35–Q37 are not stated
separately; their outputs are the statements below. `QuarterModel.counts` is `≥ 3` (was `≥ 5`, U20) since
the target became `CirclePlan.QuarterTheoremSmall` (LARGEPRIMES §9; bridge plan UB1); the three dimension
checks that make the quarter proof work there are stated in `Circle/QSmallStatements.lean`.
-/

open MvPolynomial Pointwise

noncomputable section

namespace Circle

variable {m₁ m₂ m₃ : ℕ}

/-- standing data of QUARTER.md (SD1–SD4) -/
structure QuarterModel (m₁ m₂ m₃ : ℕ) where
  T : Trio m₁ m₂ m₃
  counts : 3 ≤ m₁ ∧ 3 ≤ m₂ ∧ 3 ≤ m₃
  /-- not three mutual translates when all counts are three (LARGEPRIMES §9, l.1508–1514) -/
  notTriple : m₁ = 3 → m₂ = 3 → m₃ = 3 →
    ¬ ((∃ t : 𝕋, T.listSet 1 = t +ᵥ T.listSet 0) ∧ ∃ t : 𝕋, T.listSet 2 = t +ᵥ T.listSet 0)
  massA : T.A.mass = 1 / 4
  massB : T.B.mass = 1 / 4
  massC : T.C.mass = 1 / 4
  liftAvoid : T.LiftAvoid
  aperiodic : ∀ l : Fin 3, ∀ t : 𝕋, t +ᵥ T.listSet l = T.listSet l → t = 0
  rational : T.Rational

/-- **Q3–Q9** unitary rank test at one quarter, owned by `lean/P/Fuchs/` (+ M12) -/
def QuarterUnitaryRankBound : Prop :=
  ∀ {m₁ m₂ m₃ : ℕ} (QM : QuarterModel m₁ m₂ m₃), twoR QM.T ≤ twoK QM.T + 2

end Circle
