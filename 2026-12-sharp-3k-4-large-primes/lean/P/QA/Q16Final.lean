import P.QA.Q16
import P.QA.KappaMain
import P.QA.UnitaryBound
import P.QA.Claim1

/-!
# QA/Q16Final — `QA.QuarterPInput` and Q16 without hypotheses

`quarterPInput_proof`: the three analytic inputs for one list pattern `il = il_D ++ il_E` (good for `b_D` and for
`b_E`): boundedness (`QA.quarter_bddOne`), nonvanishing (`QA.quarter_nonvanishing`), `q ≥ (M − 1)ν`
(`QA.quarter_kappa`). **`quarter_bD_eq_bE_final`**: `b_D = b_E` at every quarter (Q16).
-/

open Circle Fuchs

namespace QA

variable {m₁ m₂ m₃ : ℕ}

/-- **the analytic input, proved** -/
theorem quarterPInput_proof : QuarterPInput := by
  intro m₁ m₂ m₃ QM hlt
  obtain ⟨c₁, c₂, c₃⟩ := QM.counts
  have hr2 := (quarter_claim1_proof quarterUnitaryRankBound QM).1
  obtain ⟨N₁, ilD, hD⟩ := exists_good_D QM.T
  obtain ⟨N₂, ilE, hE⟩ := exists_good_E QM.T (by omega) (by omega) (by omega) hr2.le
  have hD' : GoodD QM.T (Fin.append ilD ilE) := Good.append_right hD ilE
  have hE' : GoodE QM.T (Fin.append ilD ilE) := Good.append_left hE ilD
  exact ⟨N₁ + N₂, Fin.append ilD ilE, twoR QM.T * 2 ^ (N₁ + N₂) + bDs QM.T * 2 ^ (N₁ + N₂),
    2 * (bDs QM.T * 2 ^ (N₁ + N₂)), fun FA FB FC => quarter_bddOne QM hr2 hlt hE' FA FB FC,
    quarter_nonvanishing QM.T hD', quarter_kappa QM hr2 hlt hD' hE'⟩

/-- **Q16**: `b_D = b_E` at every quarter, without hypotheses -/
theorem quarter_bD_eq_bE_final (QM : QuarterModel m₁ m₂ m₃) : bDs QM.T = bEs QM.T :=
  quarter_bD_eq_bE_P quarterPInput_proof quarterUnitaryRankBound QM

/-- the original statement of Q16 (`Circle.quarter_bD_eq_bE`), with its hypothesis (not needed) -/
theorem quarter_bD_eq_bE_proved (_hQU : QuarterUnitaryRankBound) (QM : QuarterModel m₁ m₂ m₃) :
    bDs QM.T = bEs QM.T :=
  quarter_bD_eq_bE_final QM

end QA
