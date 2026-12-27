import P.S3.DegreeC4
import P.S3.Degree4S

/-!
# S3/Orbit15DegreeAll — `DegreeInput` from the corrected steps (`secVanish_of_steps'`)

Statement finding (vithe argument; checked against w2-a6.tex l.666–670): the tree's `G` is the paper's
`G(qT)`, so `T = 1 = ζ^Q` (an `Ω'` point) is a polar point; `Step4OAt` (regularity at `u = 1`) is most likely false.
the corrected steps (`P/S3/DegreeC4.lean`): `Step4O'` (regular off `𝒮 ∪ band ∪ {1}`),
`Step4One` (pole order `≤ j` at `T = 1`), `secVanish_of_steps'` (polar set `band ∪ {1}`, pole count proved there).
Note : steps 2, 3, 4B hold only for eigen-data with all `d ≥ 1` (false for a padded `d = 0` form); every
input below is quantified over such `ED` only.

Proved here (compiles, standard axioms): `degreeInput_of_steps'`, `degreeInput_of_inputs` (with `Step4S` from
`ChartIdent` and `Step4O'` from `DgRoots`).
-/

open MvPolynomial Circle S3

noncomputable section

namespace S3.O15

/-- the corrected steps 3, 4S, 4O′, 4One, 4B, 5 -/
def StepsInput' : Prop :=
  ∀ {m₁ m₂ m₃ : ℕ} (MM : MatchedMinimum m₁ m₂ m₃) (S3 : S3Data MM.T) (ED : EigenData MM.T),
    (∀ s, 1 ≤ ED.d s) → Step3 MM S3 ED ∧ Step4S MM S3 ED ∧ Step4O' MM S3 ED ∧ Step4One MM S3 ED ∧
      Step4B MM S3 ED ∧ OrdBound MM S3 ED

/-- **`DegreeInput` from step 1 and the corrected steps** -/
theorem degreeInput_of_steps' (h1 : CoeffPolyInput) (h : StepsInput') : DegreeInput :=
  degreeInput_of_sec h1 fun MM S3 ED hd =>
    let ⟨a, b, c, d, e, f⟩ := h MM S3 ED hd
    secVanish_of_steps' a b c d e f

/-- **`DegreeInput` from the block inputs**: step 1, steps 3, 4One, 4B, 5 (eigen-data side), and the chart
identification at `𝒮` with the root set of `det G` (trio side) -/
theorem degreeInput_of_inputs (h1 : CoeffPolyInput)
    (hE : ∀ {m₁ m₂ m₃ : ℕ} (MM : MatchedMinimum m₁ m₂ m₃) (S3 : S3Data MM.T) (ED : EigenData MM.T),
      (∀ s, 1 ≤ ED.d s) → Step3 MM S3 ED ∧ Step4One MM S3 ED ∧ Step4B MM S3 ED ∧ OrdBound MM S3 ED)
    (hT : ∀ {m₁ m₂ m₃ : ℕ} (MM : MatchedMinimum m₁ m₂ m₃) (S3 : S3Data MM.T), ChartIdent MM S3 ∧ DgRoots MM S3) :
    DegreeInput :=
  degreeInput_of_steps' h1 fun MM S3 ED hd =>
    let ⟨a, b, c, d⟩ := hE MM S3 ED hd
    ⟨a, step4S_of_chart a (hT MM S3).1, step4O'_of_roots a (hT MM S3).2, b, c, d⟩

end S3.O15
