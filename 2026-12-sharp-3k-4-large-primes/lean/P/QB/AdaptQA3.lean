import P.QA.Q16
import P.QA.UnitaryBound
import P.QA.NVGen
import P.QB.ItemProps

/-!
# QB/AdaptQA3 — adapters to the quarter's first half

The rank and nonvanishing results come from `P/QA`.
* `quarterUnitaryRankBound_proved` — `QuarterUnitaryRankBound` (`QA.quarterUnitaryRankBound`).
* `q16Claim_of` — `Q16Claim` from the analytic input `QA.QuarterPInput` (`QA.quarter_bD_eq_bE_P`).
* `QuarterPInput13` — `QA.QuarterPInput` without its input 2 (nonvanishing), which the quarter rank proved
  (`QA.quarter_nonvanishing` for patterns `QA.GoodD`): for each quarter model with `b_E < b_D` a `GoodD`
  pattern with inputs 1 (boundedness) and 3 (`lem:w3-kappa`) for `q = (2r + b_D) 2^N`, `b = 2 b_D 2^N`.
  `quarterPInput_of13 : QuarterPInput13 → QA.QuarterPInput`.
-/

open Circle Fuchs

namespace Circle.QB

/-- **the unitary rank bound, proved** (`QA.quarterUnitaryRankBound`) -/
theorem quarterUnitaryRankBound_proved : QuarterUnitaryRankBound := QA.quarterUnitaryRankBound

/-- **Q16 from the analytic input** -/
theorem q16Claim_of (hP : QA.QuarterPInput) : Q16Claim := fun hQU _ _ _ QM =>
  QA.quarter_bD_eq_bE_P hP hQU QM

/-- `QuarterPInput` with input 2 (proved there) removed -/
def QuarterPInput13 : Prop :=
  ∀ {m₁ m₂ m₃ : ℕ} (QM : QuarterModel m₁ m₂ m₃), bEs QM.T < bDs QM.T →
    ∃ (N : ℕ) (il : Fin N → Fin 3), QA.GoodD QM.T il ∧
      (∀ (FA : MonoFrame QM.T.A.b QM.T.A.e) (FB : MonoFrame QM.T.B.b QM.T.B.e)
          (FC : MonoFrame QM.T.C.b QM.T.C.e),
        BddOne (Pcov m₁ m₂ m₃ il (twoR QM.T * 2 ^ N + bDs QM.T * 2 ^ N) (2 * (bDs QM.T * 2 ^ N)))
          QM.T FA.W1 FB.W1 FC.W1) ∧
      (m₁ + m₂ + m₃ - 1) * 2 ^ N ≤ twoR QM.T * 2 ^ N + bDs QM.T * 2 ^ N

theorem quarterPInput_of13 (h : QuarterPInput13) : QA.QuarterPInput := by
  intro m₁ m₂ m₃ QM hlt
  obtain ⟨N, il, hg, hb, hk⟩ := h QM hlt
  exact ⟨N, il, _, _, hb, QA.quarter_nonvanishing QM.T hg, hk⟩

end Circle.QB
