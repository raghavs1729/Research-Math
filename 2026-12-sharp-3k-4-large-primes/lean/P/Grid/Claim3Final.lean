import P.Grid.Claim3Line
import P.Grid.SepIndep

/-!
# Grid/Claim3Final — claim (3) and B2.10 from claim (1) alone

The separation of the residual vector is proved (`kappaIndep_holds`, `Grid/SepIndep.lean`), so the
hypothesis `hsep` of `Grid/Claim3Line.lean` is discharged:

* `claim3Large_of_claim1 MM hc1 : Claim3Large MM`, `mass_le_two_sevenths_of_claim1`,
  `upper_of_claim1` (input `upper` of claim (4)), `lineStructure_of_claim1` (B2.10), where `hc1` is
  the conclusion of `Circle.claim1` for `MM`;
* the original statements `Circle.claim3`, `Circle.mass_le_two_sevenths`,
  `Circle.lineStructure_resp`, each with exactly type, from the original statement of
  claim (1) as the only hypothesis (`claim3_of_claim1` etc.: `Circle.claim1Statement →
  Circle.claim3Statement`). No other hypothesis remains: the strip theorem and rectification are
  proved (`P/Kneser/*`).
-/

open Module

noncomputable section

namespace Circle.Grid

variable {m₁ m₂ m₃ : ℕ}

/-- **claim (3), large form**, from the conclusion of claim (1) -/
theorem claim3Large_of_claim1 (MM : MatchedMinimum m₁ m₂ m₃)
    (hc1 : twoR MM.T = twoK MM.T + 2 ∧ jOf MM.T (genE (m₁ := m₁) (m₂ := m₂) (m₃ := m₃)) = 0) :
    Claim3Large MM :=
  claim3Large_of_separation MM hc1 (kappaIndep_holds MM hc1.2)

/-- `a ≤ 2/7` from the conclusion of claim (1) -/
theorem mass_le_two_sevenths_of_claim1 (MM : MatchedMinimum m₁ m₂ m₃)
    (hc1 : twoR MM.T = twoK MM.T + 2 ∧ jOf MM.T (genE (m₁ := m₁) (m₂ := m₂) (m₃ := m₃)) = 0) :
    MM.T.A.mass ≤ 2 / 7 :=
  mass_le_two_sevenths_of_separation MM hc1 (kappaIndep_holds MM hc1.2)

/-- **B2.10** (`lineStructure_resp`) from the conclusion of claim (1) -/
theorem lineStructure_of_claim1 (MM : MatchedMinimum m₁ m₂ m₃)
    (hc1 : twoR MM.T = twoK MM.T + 2 ∧ jOf MM.T (genE (m₁ := m₁) (m₂ := m₂) (m₃ := m₃)) = 0) :
    ∃ Rsp : SeparatedResponse m₁ m₂ m₃, IsLineResponse MM.T Rsp :=
  lineStructure_of_separation MM hc1 (kappaIndep_holds MM hc1.2)

/-- **input `upper` of claim (4)** (see `upper_of_lineResponse`) from the conclusion of claim (1) -/
theorem upper_of_claim1 (MM : MatchedMinimum m₁ m₂ m₃)
    (hc1 : twoR MM.T = twoK MM.T + 2 ∧ jOf MM.T (genE (m₁ := m₁) (m₂ := m₂) (m₃ := m₃)) = 0) :
    ∃ L₀ : ℕ, ∀ L ≥ L₀, ∃ (q₀ : ℕ) (C : ℝ), 0 < q₀ ∧ ∀ Q, ∀ [NeZero Q], Admissible q₀ Q →
      Generically (fun c => ∀ (N : ℕ) (n D : ℝ),
        n ≤ 2 * N * (finrank ℂ (multipliers Q (⌊MM.T.A.mass * Q⌋₊ - L) (digits MM Q)
          (inputsOf Q (⌊MM.T.A.mass * Q⌋₊ - L) (digits MM Q) c)) : ℝ) + D →
        n ≤ N * Q * MM.T.A.mass + (N * C + D)) :=
  upper_of_separation MM hc1 (kappaIndep_holds MM hc1.2)

/-- `claim3`, with exactly its type, from `claim1` -/
theorem claim3_of_claim1 (h1 : Circle.claim1Statement) : Circle.claim3Statement := by
  intro m₁ m₂ m₃ hU _hstrip MM
  exact claim3Large_of_claim1 MM (h1 hU MM)

/-- `mass_le_two_sevenths`, with exactly its type, from `claim1` -/
theorem mass_le_two_sevenths_of_claim1' (h1 : Circle.claim1Statement) :
    Circle.mass_le_two_seventhsStatement := by
  intro m₁ m₂ m₃ hU _hstrip MM
  exact mass_le_two_sevenths_of_claim1 MM (h1 hU MM)

/-- `lineStructure_resp` (B2.10), with exactly its type, from
`claim1` -/
theorem lineStructure_resp_of_claim1 (h1 : Circle.claim1Statement) :
    Circle.lineStructure_respStatement := by
  intro m₁ m₂ m₃ hU MM
  exact lineStructure_of_claim1 MM (h1 hU MM)

end Circle.Grid
