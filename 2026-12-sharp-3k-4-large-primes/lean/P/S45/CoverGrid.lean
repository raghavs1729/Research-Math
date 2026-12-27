import P.S45.CoverNorm
import P.S45.DistNormBridge

/-!
# S45/CoverGrid — the field `cover` with the corrected B4.8 (`normCount_corrected`, section 4 chart argument)

The section 4 chart argument found that `normCount`
assumes the divisibility at one order `Q`, while the proof needs every large `Q`; its corrected form
`normCount_corrected` (`S45/DistNorm.lean`, copied unchanged with `DistNormBridge`, `DistChart`, `DistLogEq`,
`DistOne`, `DistCanon`) takes the grid input `NormGrid` at every large admissible order, and
`normCount_of_fields` the per-field divisibility `L ∣ N(Y)^k` at every large order. Here:

* `NormGridHyp` — the grid input `NormGrid` (exact form) for every `L`, `k` (named; section 3 / grids);
* `SepBQ` — `prop:w2-sep` (b) with the source's quantifier: `Λ = normDown d 𝒟` divides `N(Y)` for every positive
  field `Y` of every positive plane at every large order (`FieldsDivAtQ`); factors of `Λ` tangent; `Λ` primitive;
* `cover_field_grid` — the assembler's field `cover` from `NormGridHyp`, `TangentGraphInput`, `ActiveGraphInput`,
  `PolarE`, `ScalarSource'`, `SepBQ`. (`NormCountHyp`, uncorrected form, is no longer used.)
-/

open MvPolynomial

noncomputable section

namespace Circle

namespace S45

/-- **grid input of the corrected B4.8** (`NormGrid`, exact form) at every active orbit, for every `L`, `k` -/
def NormGridHyp : Prop :=
  ∀ {m₁ m₂ m₃ : ℕ} (MM : MatchedMinimum m₁ m₂ m₃) (S3 : S3Data MM.T) (ED : EigenData MM.T)
    (Δ : Finset (Fin ED.n)), IsPositiveActive MM S3 ED Δ →
    ∀ (L : MvPolynomial (ZX m₁ m₂ m₃) ℂ) (k : ℕ), ∃ (q₀ : ℕ) (ε κ : ℝ) (Q₂ : ℕ), 0 < q₀ ∧ 0 < ε ∧
      ∀ Q ≥ Q₂, ∀ [NeZero Q], Admissible q₀ Q → NormGrid MM S3 ED Δ L k ε κ Q

variable {m₁ m₂ m₃ : ℕ}

/-- **`prop:w2-sep` (b), source statement with the source's quantifier** (open, this block): `Λ = normDown d 𝒟`
divides `N(Y)` for every positive field `Y` at every large order -/
structure SepBQ (MM : MatchedMinimum m₁ m₂ m₃) (S3 : S3Data MM.T) (ED : EigenData MM.T)
    (Δ : Finset (Fin ED.n)) (d : ℕ) (A' B : Pwx m₁ m₂ m₃) where
  𝒟 : Pwx m₁ m₂ m₃
  𝒟_ne : 𝒟 ≠ 0
  𝒟_fac : ∀ p, Irreducible p → p ∣ A' * B → p ∣ 𝒟
  prim : LaurentPrimitive (normDown d 𝒟)
  tangent : ∀ p, Irreducible p → p ∣ normDown d 𝒟 → Tangent ED Δ p
  div : ∃ Q₁ : ℕ, ∀ Q ≥ Q₁, ∀ [NeZero Q], FieldsDivAtQ MM S3 ED Δ (normDown d 𝒟) 1 Q

/-- **`𝒲(𝒟) < a`** from `SepBQ`, the corrected B4.8 and B4.7 (d) -/
theorem width_lt_of_sepBQ (hG : NormGridHyp) {MM : MatchedMinimum m₁ m₂ m₃} {S3 : S3Data MM.T}
    {ED : EigenData MM.T} {Δ : Finset (Fin ED.n)} (hΔ : IsPositiveActive MM S3 ED Δ)
    (hE : TangentEInput MM S3 ED Δ) {d : ℕ} (hd : 0 < d) {A' B : Pwx m₁ m₂ m₃}
    (sb : SepBQ MM S3 ED Δ d A' B) : width MM.T d sb.𝒟 < MM.T.A.mass := by
  have hN := isNormOf_normDown hd sb.𝒟
  have hΛ := hN.ne_zero hd sb.𝒟_ne
  have hLE : aeval genE (atOne (normDown d sb.𝒟)) ≠ 0 := aeval_genE_atOne_ne hΛ fun p hp hpd =>
    hE p hp (prim_of_dvd_prim sb.prim hpd) (involvesX_of_dvd_prim hp sb.prim hpd) (sb.tangent p hp hpd)
  have h := normCount_of_fields MM S3 ED Δ hΔ (normDown d sb.𝒟) sb.prim hLE 1 (Or.inl rfl) sb.div
    (hG MM S3 ED Δ hΔ _ 1)
  rw [width_of_isNormOf MM.T hd sb.𝒟_ne hN]
  simpa using h

/-- **the field `cover`**, with the corrected B4.8 -/
theorem cover_field_grid (hG : NormGridHyp)
    (hA : ∀ {m₁ m₂ m₃ : ℕ} (MM : MatchedMinimum m₁ m₂ m₃) (S3 : S3Data MM.T) (ED : EigenData MM.T)
      (Δ : Finset (Fin ED.n)), IsPositiveActive MM S3 ED Δ → TangentGraphInput MM S3 ED Δ)
    (hL : ∀ {m₁ m₂ m₃ : ℕ} (MM : MatchedMinimum m₁ m₂ m₃) (S3 : S3Data MM.T) (ED : EigenData MM.T)
      (Δ : Finset (Fin ED.n)), IsPositiveActive MM S3 ED Δ → ActiveGraphInput MM S3 ED Δ)
    (hP : ∀ {m₁ m₂ m₃ : ℕ} (MM : MatchedMinimum m₁ m₂ m₃) (S3 : S3Data MM.T) (ED : EigenData MM.T)
      (Δ : Finset (Fin ED.n)), IsPositiveActive MM S3 ED Δ → PolarE MM S3 ED Δ)
    (h : ∀ {m₁ m₂ m₃ : ℕ} (MM : MatchedMinimum m₁ m₂ m₃) (S3 : S3Data MM.T) (ED : EigenData MM.T)
      (Δ : Finset (Fin ED.n)), IsPositiveActive MM S3 ED Δ →
      ∃ ss : ScalarSource' MM.T S3.f, Nonempty (SepBQ MM S3 ED Δ ss.d ss.A' ss.B)) :
    CoverFieldStmt :=
  cover_field fun MM S3 ED Δ hΔ => by
    obtain ⟨ss, ⟨sb⟩⟩ := h MM S3 ED Δ hΔ
    have hE := tangentE_of MM S3 ED Δ hΔ (hA MM S3 ED Δ hΔ) (hL MM S3 ED Δ hΔ) (hP MM S3 ED Δ hΔ)
    exact ⟨ss.toSource fun l => (S3.hf l).2.2.1,
      ⟨sb.𝒟, sb.𝒟_ne, sb.𝒟_fac, width_lt_of_sepBQ hG hΔ hE ss.hd sb⟩⟩

end S45

end Circle
