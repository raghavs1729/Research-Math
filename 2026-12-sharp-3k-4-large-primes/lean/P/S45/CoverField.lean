import P.S45.CoverSource
import P.Circle.ActiveStatements

/-!
# S45/CoverField — the field `cover` of `CirclePlan.Assemble.CircleOpenHyps`, in the assembler's form

The assembler (`P/Circle/Assemble/CircleHyps.lean`) asks for

    cover : ∀ {m₁ m₂ m₃ : ℕ} (MM : MatchedMinimum m₁ m₂ m₃) (S3 : S3Data MM.T) (ED : EigenData MM.T)
      (Δ : Finset (Fin ED.n)), IsPositiveActive MM S3 ED Δ → Nonempty (S45.CoverData MM.T MM.T.A.mass S3.f)

`CoverSourceAt MM S3 ED Δ` is the source-level data of the distinguished scalar over the power cover for the
active orbit `Δ` (`ScalarSource`, fields = `prop:w2-cover`, `prop:w2-sep` (a), (d), "Proof of Step A:cover")
together with the norm count of `prop:w2-sep` (b) (`𝒲(𝒟) < a`). `cover_field` turns it into the field.
`CoverField2.lean`/`CoverWidth.lean` reduce `CoverSourceAt` further.
-/

open MvPolynomial

noncomputable section

namespace Circle

namespace S45

variable {m₁ m₂ m₃ : ℕ}

/-- the source-level cover data for the active orbit `Δ` (`prop:w2-cover`, `prop:w2-sep`) -/
def CoverSourceAt (MM : MatchedMinimum m₁ m₂ m₃) (S3 : S3Data MM.T) (ED : EigenData MM.T)
    (Δ : Finset (Fin ED.n)) : Prop :=
  ∃ ss : ScalarSource MM.T S3.f, (ss.toScalarData (s3_hf S3)).WidthBy (· < MM.T.A.mass)

/-- the type of the assembler's field `cover` -/
def CoverFieldStmt : Prop :=
  ∀ {m₁ m₂ m₃ : ℕ} (MM : MatchedMinimum m₁ m₂ m₃) (S3 : S3Data MM.T) (ED : EigenData MM.T)
    (Δ : Finset (Fin ED.n)), IsPositiveActive MM S3 ED Δ → Nonempty (S45.CoverData MM.T MM.T.A.mass S3.f)

/-- **the field `cover`** from the source-level data at every active orbit -/
theorem cover_field
    (h : ∀ {m₁ m₂ m₃ : ℕ} (MM : MatchedMinimum m₁ m₂ m₃) (S3 : S3Data MM.T) (ED : EigenData MM.T)
      (Δ : Finset (Fin ED.n)), IsPositiveActive MM S3 ED Δ → CoverSourceAt MM S3 ED Δ) :
    CoverFieldStmt := by
  intro m₁ m₂ m₃ MM S3 ED Δ hΔ
  obtain ⟨ss, hW⟩ := h MM S3 ED Δ hΔ
  exact (ss.toScalarData (s3_hf S3)).coverData_lt hW

end S45

end Circle
