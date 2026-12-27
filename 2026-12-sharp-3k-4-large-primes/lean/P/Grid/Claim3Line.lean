import P.Grid.UnitValue
import P.Kneser.Bridge
import P.Kneser.RectBridge
import P.Grid.LineSep

/-!
# Grid/Claim3Line — claim (3), large form, from the line property alone

The two named hypotheses `hstrip`, `hrect` of `claim3Large_of_line` are discharged by the proofs of
`P/Kneser/` (files copied unchanged from the kneser block):

* `Circle.stripTheorem_holds : StripTheorem` (`P/Kneser/Bridge.lean`, B1.5);
* `Circle.rectification_least_proof` (`P/Kneser/RectBridge.lean`, B1.4), which has exactly the type
  of `Circle.Grid.RectificationLeast` (checked below).

The remaining hypothesis is the line property `IsLineResponse MM.T Rsp` (B2.10).
-/

open Module

noncomputable section

namespace Circle.Grid

variable {m₁ m₂ m₃ : ℕ}

/-- the proved strip theorem has the type of the hypothesis `hstrip` -/
example : StripTheorem := stripTheorem_holds

/-- the proved rectification theorem has exactly the type of the hypothesis `hrect` -/
example : RectificationLeast := @rectification_least_proof

theorem rectificationLeast_holds : RectificationLeast := @rectification_least_proof

/-- **claim (3), large form**, from the line property (B2.10) only -/
theorem claim3Large_of_lineResponse (MM : MatchedMinimum m₁ m₂ m₃)
    (Rsp : SeparatedResponse m₁ m₂ m₃) (hR : IsLineResponse MM.T Rsp) : Claim3Large MM :=
  claim3Large_of_line stripTheorem_holds rectificationLeast_holds MM Rsp hR

/-- `a ≤ 2/7` from the line property (B2.10) only -/
theorem mass_le_two_sevenths_of_lineResponse (MM : MatchedMinimum m₁ m₂ m₃)
    (Rsp : SeparatedResponse m₁ m₂ m₃) (hR : IsLineResponse MM.T Rsp) : MM.T.A.mass ≤ 2 / 7 :=
  mass_le_two_sevenths_of MM (claim3Large_of_lineResponse MM Rsp hR)

/-- **input `upper` of claim (4)** (secondsections.md l.214–228), in the form the source proves it:
for every large band `L`, admissible `Q` and generic input, any count `n` of sections that injects
into `2N` copies of the multiplier space `P` up to `D` dimensions satisfies `n ≤ N Q a + (N C + D)`.
(The injection itself — "each auxiliary component supplies a common multiplier in `P`", with the
open-list cost `D` — concerns the section spaces of claim (4), which are not defined in outline
files; `Claim4Inputs.n` is free data.) Needs only the line property (B2.10). -/
theorem upper_of_lineResponse (MM : MatchedMinimum m₁ m₂ m₃)
    (Rsp : SeparatedResponse m₁ m₂ m₃) (hR : IsLineResponse MM.T Rsp) :
    ∃ L₀ : ℕ, ∀ L ≥ L₀, ∃ (q₀ : ℕ) (C : ℝ), 0 < q₀ ∧ ∀ Q, ∀ [NeZero Q], Admissible q₀ Q →
      Generically (fun c => ∀ (N : ℕ) (n D : ℝ),
        n ≤ 2 * N * (finrank ℂ (multipliers Q (⌊MM.T.A.mass * Q⌋₊ - L) (digits MM Q)
          (inputsOf Q (⌊MM.T.A.mass * Q⌋₊ - L) (digits MM Q) c)) : ℝ) + D →
        n ≤ N * Q * MM.T.A.mass + (N * C + D)) := by
  obtain ⟨L₀, h3⟩ := claim3Large_of_lineResponse MM Rsp hR
  refine ⟨L₀, fun L hL => ?_⟩
  obtain ⟨q₀, C, hq₀, h⟩ := h3 L hL
  refine ⟨q₀, C, hq₀, fun Q _ hQ => (h Q hQ).mono fun c hc N n D hn => ?_⟩
  have ha : 0 ≤ MM.T.A.mass * Q := by have := MM.quarter_lt; positivity
  have hRle : ((⌊MM.T.A.mass * Q⌋₊ - L : ℕ) : ℝ) ≤ MM.T.A.mass * Q :=
    (Nat.cast_le.2 (Nat.sub_le _ _)).trans (Nat.floor_le ha)
  have hc' : 2 * (finrank ℂ (multipliers Q (⌊MM.T.A.mass * Q⌋₊ - L) (digits MM Q)
      (inputsOf Q (⌊MM.T.A.mass * Q⌋₊ - L) (digits MM Q) c)) : ℝ) ≤
      ((⌊MM.T.A.mass * Q⌋₊ - L : ℕ) : ℝ) + C := hc
  have hN : (0 : ℝ) ≤ N := Nat.cast_nonneg _
  have := mul_le_mul_of_nonneg_left (hc'.trans (add_le_add_left hRle C)) hN
  nlinarith

/-- **claim (3), large form**, from the conclusion of claim (1) and the separation hypothesis -/
theorem claim3Large_of_residual (MM : MatchedMinimum m₁ m₂ m₃)
    (hc1 : twoR MM.T = twoK MM.T + 2 ∧ jOf MM.T (genE (m₁ := m₁) (m₂ := m₂) (m₃ := m₃)) = 0)
    (Rsp : SeparatedResponse m₁ m₂ m₃) (hres : ResidualResponse MM.T Rsp) : Claim3Large MM :=
  claim3Large_of_lineResponse MM Rsp (isLineResponse_of_residual MM hc1.2 Rsp hres)

/-- **input `upper` of claim (4)** from the conclusion of claim (1) and the separation hypothesis -/
theorem upper_of_residual (MM : MatchedMinimum m₁ m₂ m₃)
    (hc1 : twoR MM.T = twoK MM.T + 2 ∧ jOf MM.T (genE (m₁ := m₁) (m₂ := m₂) (m₃ := m₃)) = 0)
    (Rsp : SeparatedResponse m₁ m₂ m₃) (hres : ResidualResponse MM.T Rsp) :
    ∃ L₀ : ℕ, ∀ L ≥ L₀, ∃ (q₀ : ℕ) (C : ℝ), 0 < q₀ ∧ ∀ Q, ∀ [NeZero Q], Admissible q₀ Q →
      Generically (fun c => ∀ (N : ℕ) (n D : ℝ),
        n ≤ 2 * N * (finrank ℂ (multipliers Q (⌊MM.T.A.mass * Q⌋₊ - L) (digits MM Q)
          (inputsOf Q (⌊MM.T.A.mass * Q⌋₊ - L) (digits MM Q) c)) : ℝ) + D →
        n ≤ N * Q * MM.T.A.mass + (N * C + D)) :=
  upper_of_lineResponse MM Rsp (isLineResponse_of_residual MM hc1.2 Rsp hres)

/-- **claim (3), large form**, from the conclusion of claim (1) and the separation of the residual
vector (`KappaIndep`, gradientoverlap.md l.141–166) -/
theorem claim3Large_of_separation (MM : MatchedMinimum m₁ m₂ m₃)
    (hc1 : twoR MM.T = twoK MM.T + 2 ∧ jOf MM.T (genE (m₁ := m₁) (m₂ := m₂) (m₃ := m₃)) = 0)
    (hsep : KappaIndep MM.T) : Claim3Large MM := by
  obtain ⟨Rsp, hR⟩ := lineStructure_of_separation MM hc1 hsep
  exact claim3Large_of_lineResponse MM Rsp hR

/-- `a ≤ 2/7` from the conclusion of claim (1) and the separation of the residual vector -/
theorem mass_le_two_sevenths_of_separation (MM : MatchedMinimum m₁ m₂ m₃)
    (hc1 : twoR MM.T = twoK MM.T + 2 ∧ jOf MM.T (genE (m₁ := m₁) (m₂ := m₂) (m₃ := m₃)) = 0)
    (hsep : KappaIndep MM.T) : MM.T.A.mass ≤ 2 / 7 :=
  mass_le_two_sevenths_of MM (claim3Large_of_separation MM hc1 hsep)

/-- **input `upper` of claim (4)** from the conclusion of claim (1) and the separation of the
residual vector -/
theorem upper_of_separation (MM : MatchedMinimum m₁ m₂ m₃)
    (hc1 : twoR MM.T = twoK MM.T + 2 ∧ jOf MM.T (genE (m₁ := m₁) (m₂ := m₂) (m₃ := m₃)) = 0)
    (hsep : KappaIndep MM.T) :
    ∃ L₀ : ℕ, ∀ L ≥ L₀, ∃ (q₀ : ℕ) (C : ℝ), 0 < q₀ ∧ ∀ Q, ∀ [NeZero Q], Admissible q₀ Q →
      Generically (fun c => ∀ (N : ℕ) (n D : ℝ),
        n ≤ 2 * N * (finrank ℂ (multipliers Q (⌊MM.T.A.mass * Q⌋₊ - L) (digits MM Q)
          (inputsOf Q (⌊MM.T.A.mass * Q⌋₊ - L) (digits MM Q) c)) : ℝ) + D →
        n ≤ N * Q * MM.T.A.mass + (N * C + D)) := by
  obtain ⟨Rsp, hR⟩ := lineStructure_of_separation MM hc1 hsep
  exact upper_of_lineResponse MM Rsp hR

end Circle.Grid
