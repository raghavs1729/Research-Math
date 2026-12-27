import P.S45.CoverWidth
import P.S45.TangentE

/-!
# S45/CoverAssemble — the field `cover` from named hypotheses

`cover_field_final`: the assembler's field `cover` (`CoverFieldStmt`) from
* `NormCountHyp` — B4.8 `normCount`, word for word (owner: grids / section 4 norm count; unowned per LEDGER);
* `TangentGraphInput`, `ActiveGraphInput` — B4.7 (a) and the graph evaluation of (b) (analytic, on the graph chart of
  section 3; Hartogs' theorem for (a));
* `PolarE` — the polar pair on `E` (section 3, corrected form of B3.14 `polarPair`);
* the source statements of this block still open: `ScalarSource` (prop:w2-cover, prop:w2-sep (a), (d), chart at
  `w = 1`) and `SepWidth` (prop:w2-sep (b)).
-/

noncomputable section

namespace Circle

namespace S45

/-- **the field `cover`** -/
theorem cover_field_final (hN : NormCountHyp)
    (hA : ∀ {m₁ m₂ m₃ : ℕ} (MM : MatchedMinimum m₁ m₂ m₃) (S3 : S3Data MM.T) (ED : EigenData MM.T)
      (Δ : Finset (Fin ED.n)), IsPositiveActive MM S3 ED Δ → TangentGraphInput MM S3 ED Δ)
    (hL : ∀ {m₁ m₂ m₃ : ℕ} (MM : MatchedMinimum m₁ m₂ m₃) (S3 : S3Data MM.T) (ED : EigenData MM.T)
      (Δ : Finset (Fin ED.n)), IsPositiveActive MM S3 ED Δ → ActiveGraphInput MM S3 ED Δ)
    (hP : ∀ {m₁ m₂ m₃ : ℕ} (MM : MatchedMinimum m₁ m₂ m₃) (S3 : S3Data MM.T) (ED : EigenData MM.T)
      (Δ : Finset (Fin ED.n)), IsPositiveActive MM S3 ED Δ → PolarE MM S3 ED Δ)
    (h : ∀ {m₁ m₂ m₃ : ℕ} (MM : MatchedMinimum m₁ m₂ m₃) (S3 : S3Data MM.T) (ED : EigenData MM.T)
      (Δ : Finset (Fin ED.n)), IsPositiveActive MM S3 ED Δ →
      ∃ ss : ScalarSource MM.T S3.f, Nonempty (SepWidth MM S3 ED Δ ss.d ss.A' ss.B)) :
    CoverFieldStmt :=
  cover_field_of_sep hN (fun MM S3 ED Δ hΔ =>
    tangentE_of MM S3 ED Δ hΔ (hA MM S3 ED Δ hΔ) (hL MM S3 ED Δ hΔ) (hP MM S3 ED Δ hΔ)) h

end S45

end Circle
