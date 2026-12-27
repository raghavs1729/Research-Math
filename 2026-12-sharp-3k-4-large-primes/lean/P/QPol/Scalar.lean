import P.Claim4.GenMax
import P.Claim4.GLeBProof
import P.Claim4.GForm
import P.Claim4.Refined
import P.Linalg.Claim1
import P.Linalg.Specialize
import P.Linalg.LocalTest
import P.QA.Claim1
import P.QA.UnitaryBound

/-!
# QPol/Scalar — `Trio.ScalarTest` for a quarter model

`scalarTest_of`: `lean-plan/lean/P/Circle/Assemble/Claim4.lean`
(the scalar test at the generic point from claim (1), the local test formula and the maximality of the generic
point). At a quarter model claim (1) is `QA.quarter_claim1_proof` with `QA.quarterUnitaryRankBound`
(w3-orbit.tex l.5–8: the inputs of Section w2-A6 hold at the quarter by Theorems `thm:w3-rank`, `thm:w3-second`).
-/

open Module Matrix

noncomputable section

namespace S3.QP

open Circle

variable {m₁ m₂ m₃ : ℕ}

/-- **the scalar test at the generic point** (`scalarTest_of`, verbatim) -/
theorem scalarTest_of (T : Trio m₁ m₂ m₃) (h₁ : 0 < m₁) (h₂ : 0 < m₂) (h₃ : 0 < m₃)
    (hc : twoR T = twoK T + 2 ∧ jOf T (genE (m₁ := m₁) (m₂ := m₂) (m₃ := m₃)) = 0) : T.ScalarTest := by
  have hv := genE_mem h₁ h₂ h₃
  have hloc := localTest_rank_proof T genE hv h₁ h₂ h₃
  set S : Set ℕ := {n | ∃ p, n = (contract (T.Sexp (F := Kx m₁ m₂ m₃)) genE + contract Jform p).rank} with hS
  have hk : restrictRank (contract (T.Sexp (F := Kx m₁ m₂ m₃)) genE) zeroSum = twoK T := rfl
  rw [hc.2, hk] at hloc
  have hsup : sSup S = twoR T := by rw [hloc, hc.1]
  have hbdd : BddAbove S := ⟨twoR T, by
    rintro n ⟨p, rfl⟩; exact localTest_le_twoR_gen_proof T genE p hv⟩
  obtain ⟨p, hp⟩ : sSup S ∈ S := Nat.sSup_mem ⟨_, 0, rfl⟩ hbdd
  have hfam : ∀ w : Idx m₁ m₂ m₃ → KE m₁ m₂ m₃,
      finrank (KE m₁ m₂ m₃) (LinearMap.range (T.simFamily ((xE : ESp (KE m₁ m₂ m₃) m₁ m₂ m₃), w))) =
        (contract (T.Sexp (F := KE m₁ m₂ m₃)) genE4 + contract Jform w).rank := by
    intro w
    rw [← Claim4.finrank_range_toLinearMap₂', map_add]
    rfl
  have hmax := T.isMax_simFamily ((xE : ESp (KE m₁ m₂ m₃) m₁ m₂ m₃), p)
  rw [hfam, hfam] at hmax
  have h1 : (contract (T.tauZ (Circle.zGen : K1 m₁ m₂ m₃)) xGen).rank = twoR T := rfl
  show (contract (T.tauZ (Circle.zGen : K1 m₁ m₂ m₃)) xGen).rank ≤ _
  rw [h1, ← hsup, hp]
  exact hmax

/-- **`ScalarTest` at every quarter model** -/
theorem scalarTest_QM (QM : QuarterModel m₁ m₂ m₃) : QM.T.ScalarTest := by
  obtain ⟨c₁, c₂, c₃⟩ := QM.counts
  exact scalarTest_of QM.T (by omega) (by omega) (by omega)
    (QA.quarter_claim1_proof QA.quarterUnitaryRankBound QM)

end S3.QP
