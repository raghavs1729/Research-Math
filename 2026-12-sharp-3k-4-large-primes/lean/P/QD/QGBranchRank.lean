import P.S45.Iso3PtBranch
import P.QD.QGSeedFinal

/-!
# QD/QGBranchRank — `BranchValExists` and `twoK < rank ω` at the quarter, plugged in

* `BranchValExists`: `S45.Iso3.branchValExists` (`P/S45/Iso3PtBranch.lean` with its
  closure copied unchanged) is stated for any trio, with the body of `S3.GPt.BranchValExists`.
* `twoK QM.T < rank ω`: `(omegaGen T).rank = twoR T` by definition, and `twoR = twoK + 2` at the quarter (Q11,
  `QA.quarter_claim1_proof`).
So `QuarterTangentEInputPD` rests on `QuarterActiveGraphVanish` alone.
-/

noncomputable section

namespace Circle.QD

theorem gpt_branchValExists : _root_.S3.GPt.BranchValExists := fun _ ED => S45.Iso3.branchValExists ED

theorem quarter_twoK_lt_rank {m₁ m₂ m₃ : ℕ} (QM : QuarterModel m₁ m₂ m₃) : twoK QM.T < (omegaGen QM.T).rank := by
  have h := (QA.quarter_claim1_proof QA.quarterUnitaryRankBound QM).1
  show twoK QM.T < twoR QM.T
  omega

/-- **`QuarterTangentEInputPD` from `QuarterActiveGraphVanish` alone** -/
theorem quarterTangentEPD_of' (hV : QuarterActiveGraphVanish) : QuarterTangentEInputPD :=
  quarterTangentEPD_of gpt_branchValExists (fun QM => quarter_twoK_lt_rank QM) hV

end Circle.QD
