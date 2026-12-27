import P.S45.NormGridDet

/-!
# S45/NormGridMain — `NormGrid` in the form the corrected B4.8 consumes

* `NG.NormGridHyp` — **verbatim** the body of `NormGridHyp` (`P/S45/CoverGrid.lean`
   = for this file): the grid input `NormGrid` (`DistNorm.lean`, unchanged) at every
  positive active orbit, for every `L`, `k`. Stated here under `NG` so that the two files can be merged without a
  name clash; the two propositions are syntactically identical, so a proof of one is a proof of the other.
* `normGrid_of_planeSection` — `NormGrid` at every large admissible order, for one positive active orbit, from the
  named inputs `PlaneSection` and `NormLine` (`NormGridDefs`); the `L̂`-facts (`LhatGood`) are proved
  (`lhatGood_of_large`).
* `normGridHypDL_of_inputs` — `NG.NormGridHypDL` (`NormGridHyp` restricted to eigen-data with all `d ≥ 1` and
  `IsPositiveActiveL` (band bound `L ≥ 2m₃+1`)) from `PlaneSection` and `NormLine` at every positive active orbit.
* `normCount_of_inputs` — the corrected B4.8 (`normCount_corrected`) with its grid input discharged.
-/

open MvPolynomial

noncomputable section

namespace Circle

namespace S45

namespace NG

/-- **grid input of the corrected B4.8** (`NormGridHyp`, verbatim) -/
def NormGridHyp : Prop :=
  ∀ {m₁ m₂ m₃ : ℕ} (MM : MatchedMinimum m₁ m₂ m₃) (S3 : S3Data MM.T) (ED : EigenData MM.T)
    (Δ : Finset (Fin ED.n)), IsPositiveActive MM S3 ED Δ →
    ∀ (L : MvPolynomial (ZX m₁ m₂ m₃) ℂ) (k : ℕ), ∃ (q₀ : ℕ) (ε κ : ℝ) (Q₂ : ℕ), 0 < q₀ ∧ 0 < ε ∧
      ∀ Q ≥ Q₂, ∀ [NeZero Q], Admissible q₀ Q → NormGrid MM S3 ED Δ L k ε κ Q

variable {m₁ m₂ m₃ : ℕ}

/-- **`NormGridHyp` over eigen-data with all `d ≥ 1` and with the band bound `L ≥ 2m₃+1`**
(`IsPositiveActiveL`; the corrected frame of the orbit field, and the frame of every gap statement) -/
def NormGridHypDL : Prop :=
  ∀ {m₁ m₂ m₃ : ℕ} (MM : MatchedMinimum m₁ m₂ m₃) (S3 : S3Data MM.T) (ED : EigenData MM.T)
    (Δ : Finset (Fin ED.n)), (∀ s, 1 ≤ ED.d s) → IsPositiveActiveL MM S3 ED Δ →
    ∀ (L : MvPolynomial (ZX m₁ m₂ m₃) ℂ) (k : ℕ), ∃ (q₀ : ℕ) (ε κ : ℝ) (Q₂ : ℕ), 0 < q₀ ∧ 0 < ε ∧
      ∀ Q ≥ Q₂, ∀ [NeZero Q], Admissible q₀ Q → NormGrid MM S3 ED Δ L k ε κ Q

/-- **`NormGrid` for one positive active orbit**, from `PlaneSection` and `NormLine` -/
theorem normGrid_of_planeSection {MM : MatchedMinimum m₁ m₂ m₃} {S3 : S3Data MM.T} {ED : EigenData MM.T}
    {Δ : Finset (Fin ED.n)} (hd1 : ∀ s, 1 ≤ ED.d s) (hPA : IsPositiveActiveL MM S3 ED Δ) (hS : PlaneSection MM S3 ED Δ)
    (hN : NormLine MM S3 ED Δ) (L : MvPolynomial (ZX m₁ m₂ m₃) ℂ) (k : ℕ) :
    ∃ (q₀ : ℕ) (ε κ : ℝ) (Q₂ : ℕ), 0 < q₀ ∧ 0 < ε ∧
      ∀ Q ≥ Q₂, ∀ [NeZero Q], Admissible q₀ Q → NormGrid MM S3 ED Δ L k ε κ Q :=
  normGrid_of_inputs hd1 hPA hS hN (lhatGood_of_large MM.T) L k

/-- **`NormGridHypDL` from the two named inputs** -/
theorem normGridHypDL_of_inputs
    (hS : ∀ {m₁ m₂ m₃ : ℕ} (MM : MatchedMinimum m₁ m₂ m₃) (S3 : S3Data MM.T) (ED : EigenData MM.T)
      (Δ : Finset (Fin ED.n)), IsPositiveActiveL MM S3 ED Δ → PlaneSection MM S3 ED Δ)
    (hN : ∀ {m₁ m₂ m₃ : ℕ} (MM : MatchedMinimum m₁ m₂ m₃) (S3 : S3Data MM.T) (ED : EigenData MM.T)
      (Δ : Finset (Fin ED.n)), IsPositiveActiveL MM S3 ED Δ → NormLine MM S3 ED Δ) :
    NormGridHypDL := fun MM S3 ED Δ hd1 hPA L k =>
  normGrid_of_planeSection hd1 hPA (hS MM S3 ED Δ hPA) (hN MM S3 ED Δ hPA) L k

/-- **the corrected B4.8 with its grid input discharged** (from `PlaneSection`, `NormLine`) -/
theorem normCount_of_inputs (MM : MatchedMinimum m₁ m₂ m₃) (S3 : S3Data MM.T) (ED : EigenData MM.T)
    (Δ : Finset (Fin ED.n)) (hd1 : ∀ s, 1 ≤ ED.d s) (hPA : IsPositiveActiveL MM S3 ED Δ)
    (hS : PlaneSection MM S3 ED Δ)
    (hN : NormLine MM S3 ED Δ) (L : MvPolynomial (ZX m₁ m₂ m₃) ℂ) (hL : LaurentPrimitive L)
    (hLE : MvPolynomial.aeval genE (atOne L) ≠ 0) (k : ℕ) (hk : k = 1 ∨ k = 2)
    (hdiv : ∃ Q₁ : ℕ, ∀ Q ≥ Q₁, ∀ [NeZero Q], DividesAtQ MM S3 ED Δ L k Q) :
    width MM.T 1 L < k * MM.T.A.mass :=
  normCount_corrected MM S3 ED Δ L hL hLE k hk hdiv (normGrid_of_planeSection hd1 hPA hS hN L k)

end NG

end S45

end Circle
