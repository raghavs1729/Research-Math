import P.S45.CoverSource
import P.QB.QCover
import P.Circle.NormStatements
import P.QA.UnitaryBound

/-!
# QD/Cover — the field `cover` of `QuarterOpenHyps` (Q27–Q33) from Q30 and the source-level scalar data

The assembler's field (`P/Circle/Assemble/QuarterHyps.lean` round 5):

    cover : ∀ {m₁ m₂ m₃ : ℕ} (QM : QuarterModel m₁ m₂ m₃) (S3 : S3Data QM.T) (ED : EigenData QM.T)
      (Δ : Finset (Fin ED.n)), IsQuarterActive QM S3 ED Δ → Nonempty (QB.QCoverData QM.T S3.f)

is `CoverField` here, word for word (checked by `rfl` against the assembler's structure in `QD/CheckField`).

Proof (source: `w3-norm.tex`, proof of Step B:cover and `prop:w3-sep`): the source-level data of the
distinguished scalar over `z = w^d` (section 4's `ScalarSource`: `prop:w3-cover`, `prop:w3-sep` (a), (c), (d),
"all factors multihomogeneous", the distinguished chart at `w = 1`) and a nonzero `𝒟` divisible by every
irreducible factor of `A'·B` (the reduced product of the other factors), whose norm `Λ(w^d, x) = ∏_s 𝒟(ζ^s w, x)`
is primitive, has `Λ(1, ·) ≢ 0` on `E` and divides `(∏_{λ∈Δ} λ(Z))^1` (`prop:w3-sep` (b): tangency of the factors
of `𝒟`, `𝒟 ∣ ℓ(Y)`, `lem:w2-tangdiv` (c)). Then Q30 (`quarter_normEstimate`, `b = 1`) gives
`w(Λ) ≤ 1/4`, and `w(Λ) = 𝒲(𝒟)` (section 4's `width_of_norm`), which is the non-strict width bound; section 4's
`quarterCover_of_source` gives the `CoverData` at `1/2` with `𝒲(∏ D_j) ≤ 1/4`.

* `CoverField` — the field.
* `NormEstimateInput` — Q30, the original statement (its type).
* `QuarterScalar`, `QuarterScalarInput` — the source-level scalar data at the quarter (named input).
* `cover_of` — `CoverField` from `NormEstimateInput` and `QuarterScalarInput`.
-/

open MvPolynomial

noncomputable section

namespace Circle.QD

open S45

variable {m₁ m₂ m₃ : ℕ}

/-- **the field `cover` of `QuarterOpenHyps`** (Q27–Q33), word for word -/
def CoverField : Prop :=
  ∀ {m₁ m₂ m₃ : ℕ} (QM : QuarterModel m₁ m₂ m₃) (S3 : S3Data QM.T) (ED : EigenData QM.T)
    (Δ : Finset (Fin ED.n)), IsQuarterActive QM S3 ED Δ → Nonempty (QB.QCoverData QM.T S3.f)

/-- **Q30**, `quarter_normEstimate` (its statement). It is false: it contradicts every active orbit (`QD.quarter_normEstimate_planner_false`); corrected form `QD.NormEstimateC`. -/
def NormEstimateInput : Prop := quarter_normEstimateStatement

/-- **the source-level scalar data at the quarter** (`w3-norm.tex` `prop:w3-cover`, `prop:w3-sep` (a)–(d) and
the proof of Step B:cover, read through `lem:w3-Zprops`): section 4's `ScalarSource` for the projected equations,
a reduced product `𝒟` of the other factors, and the descended norm `L` of `𝒟` (`L(w^d, x) = ∏_s 𝒟(ζ^s w, x)`),
primitive, with `L(1, ·) ≢ 0` on `E`, dividing `∏_{λ∈Δ} λ(Z)` for a polynomial spanning family of `𝒰`. -/
structure QuarterScalar (QM : QuarterModel m₁ m₂ m₃) (S3 : S3Data QM.T) (ED : EigenData QM.T)
    (Δ : Finset (Fin ED.n)) where
  ss : ScalarSource QM.T S3.f
  𝒟 : Pwx m₁ m₂ m₃
  𝒟_ne : 𝒟 ≠ 0
  /-- `𝒟` is divisible by every irreducible factor of `A'·B` -/
  𝒟_fac : ∀ p, Irreducible p → p ∣ ss.A' * ss.B → p ∣ 𝒟
  /-- the norm `Λ` of `𝒟` over `ℂ(z)`: primitive, `Λ(1, ·) ≢ 0` on `E`, `Λ ∣ ∏_{λ∈Δ} λ(Z)` -/
  Λ_prop : ∃ L : Pwx m₁ m₂ m₃, coverSubst ss.d L = ∏ j : Fin ss.d, rot (zetaPow ss.d j) 𝒟 ∧
    LaurentPrimitive L ∧ aeval genE (atOne L) ≠ 0 ∧
    ∃ (r : ℕ) (Y : Fin r → Idx m₁ m₂ m₃ → MvPolynomial (ZX m₁ m₂ m₃) ℂ),
      SpansWith (quarterU ED Δ) Y ∧ DividesPow ED Δ Y L 1

/-- **named input**: the source-level scalar data at the quarter, for every active orbit -/
def QuarterScalarInput : Prop :=
  ∀ {m₁ m₂ m₃ : ℕ} (QM : QuarterModel m₁ m₂ m₃) (S3 : S3Data QM.T) (ED : EigenData QM.T)
    (Δ : Finset (Fin ED.n)), IsQuarterActive QM S3 ED Δ → Nonempty (QuarterScalar QM S3 ED Δ)

theorem ne_zero_of_laurentPrimitive {L : Pwx m₁ m₂ m₃} (h : LaurentPrimitive L) : L ≠ 0 := by
  rintro rfl
  exact h.1 (dvd_zero _)

/-- the width bound `𝒲(𝒟) ≤ 1/4` from Q30 with `b = 1` -/
theorem width_le_quarter (hN : NormEstimateInput) {QM : QuarterModel m₁ m₂ m₃} {S3 : S3Data QM.T}
    {ED : EigenData QM.T} {Δ : Finset (Fin ED.n)} (hΔ : IsQuarterActive QM S3 ED Δ)
    (q : QuarterScalar QM S3 ED Δ) : width QM.T q.ss.d q.𝒟 ≤ 1 / 4 := by
  obtain ⟨L, hL, hLp, hLE, r, Y, hY, hdiv⟩ := q.Λ_prop
  have hw := hN QA.quarterUnitaryRankBound QM S3 ED Δ hΔ Y hY L hLp hLE 1 hdiv
  rw [QM.massA, Nat.cast_one, one_mul] at hw
  rw [width_of_norm QM.T q.ss.hd (ne_zero_of_laurentPrimitive hLp) q.𝒟_ne one_ne_zero
    (by rw [hL, C_1, one_mul])]
  exact hw

/-- **Warning: the hypothesis `NormEstimateInput` (Q30) contradicts every active orbit (`QD/Q30False`); use the corrected form (`QD/NormC`).** The field `cover` from Q30 and the source-level scalar data; see `cover_of_C`. -/
theorem cover_of (hN : NormEstimateInput) (hS : QuarterScalarInput) : CoverField := by
  intro m₁ m₂ m₃ QM S3 ED Δ hΔ
  obtain ⟨q⟩ := hS QM S3 ED Δ hΔ
  obtain ⟨cd, hcd⟩ := quarterCover_of_source S3 q.ss
    ⟨q.𝒟, q.𝒟_ne, q.𝒟_fac, width_le_quarter hN hΔ q⟩
  exact ⟨⟨cd, hcd⟩⟩

end Circle.QD
