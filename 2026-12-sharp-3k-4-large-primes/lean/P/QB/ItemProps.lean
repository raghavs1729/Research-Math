import P.Circle.QStatements

/-!
# QB/ItemProps — three intermediate steps of the quarter as propositions

`quarter_S3` (Q17–Q20), `quarter_cover` (Q21–Q34) and `quarter_upper_width` (Q35–Q38),
word for word, as `Prop`s. They are proved from named inputs in `QB/ItemsOf.lean` and used, with Q39 and
Q40 proved, in `QB/ItemsMain.lean`.
-/

open MvPolynomial

noncomputable section

namespace Circle.QB

/-- `quarter_S3` -/
def S3Item : Prop :=
  QuarterUnitaryRankBound → ∀ {m₁ m₂ m₃ : ℕ} (QM : QuarterModel m₁ m₂ m₃), Nonempty (S3Data QM.T)

/-- `quarter_cover` -/
def CoverItem : Prop :=
  QuarterUnitaryRankBound → ∀ {m₁ m₂ m₃ : ℕ} (QM : QuarterModel m₁ m₂ m₃) (S3 : S3Data QM.T),
    ∃ d : ℕ, 0 < d ∧ ∀ l : Fin 3, ∃ F : MvPolynomial (ZX m₁ m₂ m₃) ℂ,
      OnlyList l F ∧ Irreducible F ∧ LaurentPrimitive F ∧ HomogX F ∧
      (∃ (c : ℂ) (r₁ r₂ : ℕ), c ≠ 0 ∧
        X none ^ r₁ * coverSubst d (S3.f l) =
          C c * X none ^ r₂ *
            ∏ j : Fin d, rot (Complex.exp (2 * Real.pi * Complex.I * j / d)) F) ∧
      width QM.T d F = width QM.T 1 (S3.f l) ∧
      Eq6With QM.T d l F (· ≤ 1 / 4)

/-- `quarter_upper_width` -/
def UpperWidthItem : Prop :=
  QuarterUnitaryRankBound → ∀ {m₁ m₂ m₃ : ℕ} (QM : QuarterModel m₁ m₂ m₃) (S3 : S3Data QM.T)
    (l : Fin 3), width QM.T 1 (S3.f l) ≤ 1 / 2

/-- **Q11** as a named input (`quarter_claim1`) -/
def Q11Claim : Prop :=
  QuarterUnitaryRankBound → ∀ {m₁ m₂ m₃ : ℕ} (QM : QuarterModel m₁ m₂ m₃),
    twoR QM.T = twoK QM.T + 2 ∧ jOf QM.T (genE (m₁ := m₁) (m₂ := m₂) (m₃ := m₃)) = 0

/-- **Q13–Q16** as a named input (`quarter_bD_eq_bE`) -/
def Q16Claim : Prop :=
  QuarterUnitaryRankBound → ∀ {m₁ m₂ m₃ : ℕ} (QM : QuarterModel m₁ m₂ m₃), bDs QM.T = bEs QM.T

end Circle.QB
