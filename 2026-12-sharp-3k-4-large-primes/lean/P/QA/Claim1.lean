import P.Linalg.Claim1
import P.Circle.QStatements

/-!
# QA/Claim1 — Q10–Q12 output: `quarter_claim1` (QUARTER.md l.46–59)

At the generic point of `E` the local test (B2.1) reaches `2k + 2j + 2⌊(3−j)/2⌋` and is at most `2r`
(B2.2), for any trio with nonempty lists; both are proved in `P/Linalg`. With `2r ≤ 2k + 2` this gives
`j = 0`, `r = k + 1`. The form `claim1_of_bound` takes only the scalar bound of the one trio.
-/

open Matrix Module Circle

noncomputable section

namespace QA

variable {m₁ m₂ m₃ : ℕ}

/-- the argument for any trio with nonempty lists and `2r ≤ 2k + 2` -/
theorem claim1_of_bound (T : Trio m₁ m₂ m₃) (h₁ : 0 < m₁) (h₂ : 0 < m₂) (h₃ : 0 < m₃)
    (hUb : twoR T ≤ twoK T + 2) :
    twoR T = twoK T + 2 ∧ jOf T (genE (m₁ := m₁) (m₂ := m₂) (m₃ := m₃)) = 0 := by
  have hv := genE_mem h₁ h₂ h₃
  have hloc := localTest_rank_proof T genE hv h₁ h₂ h₃
  have hle : sSup {n | ∃ p, n = (contract (T.Sexp (F := Kx m₁ m₂ m₃)) genE +
      contract Jform p).rank} ≤ twoR T := by
    apply csSup_le
    · exact ⟨_, 0, rfl⟩
    rintro n ⟨p, rfl⟩
    exact localTest_le_twoR_gen_proof T genE p hv
  rw [hloc] at hle
  have hk : restrictRank (contract (T.Sexp (F := Kx m₁ m₂ m₃)) genE) zeroSum = twoK T := rfl
  rw [hk] at hle
  constructor <;> omega

/-- **Q11** as stated in `Circle/QStatements.lean` (`quarter_claim1`). -/
theorem quarter_claim1_proof (hQU : QuarterUnitaryRankBound) (QM : QuarterModel m₁ m₂ m₃) :
    twoR QM.T = twoK QM.T + 2 ∧ jOf QM.T (genE (m₁ := m₁) (m₂ := m₂) (m₃ := m₃)) = 0 := by
  obtain ⟨c₁, c₂, c₃⟩ := QM.counts
  exact claim1_of_bound QM.T (by omega) (by omega) (by omega) (hQU QM)

end QA
