import P.S3.Mult17Point
import P.S3.SpecField

/-!
# S3/Mult17SpecField — the field `specialization` (B3.18) in the corrected frame, from the multiplicity-one route

`specialization_fieldD`: the assembler's field `specialization` (`¬ uPoly l ^ 2 ∣ atOne (S3.f l)`, statement verbatim)
from `ordOne_of_inputs` / `specialization_of_ordOne` with the orbit input asked only for eigen data with all
`d ≥ 1` (`specialization_field` asks it for every `ED`, which is false as encoded by the padding finding;
its proof only uses `pruneED ED`).
`specialization_of_pointwise`: the same from the B3.15 inputs, B3.11/B3.10, and the local
`GraphPointwise` (B3.17(b)).
-/

open Circle

noncomputable section

namespace S3.M17

/-- **the field `specialization`**, orbit input only for `ED` with all `d ≥ 1` -/
theorem specialization_fieldD
    (hED : ∀ {m₁ m₂ m₃ : ℕ} (MM : MatchedMinimum m₁ m₂ m₃), Nonempty (EigenData MM.T))
    (hP : ∀ {m₁ m₂ m₃ : ℕ} (MM : MatchedMinimum m₁ m₂ m₃) (S3 : S3Data MM.T), PolarGap MM S3.Rsp)
    (hOrb : ∀ {m₁ m₂ m₃ : ℕ} (MM : MatchedMinimum m₁ m₂ m₃) (S3 : S3Data MM.T) (ED : EigenData MM.T),
      (∀ s, 1 ≤ ED.d s) → ∃ Δ, PosActiveCore MM S3 ED Δ ∧ MultOne MM S3 ED Δ) :
    ∀ {m₁ m₂ m₃ : ℕ} (MM : MatchedMinimum m₁ m₂ m₃) (S3 : S3Data MM.T) (l : Fin 3),
      ¬ uPoly l ^ 2 ∣ atOne (S3.f l) := by
  intro m₁ m₂ m₃ MM S3 l
  obtain ⟨ED⟩ := hED MM
  obtain ⟨Δ, hc, hm⟩ := hOrb MM S3 (pruneED ED) (pruneED_d ED)
  exact specialization_of_ordOne MM S3 l (ordOne_of_inputs MM S3 (pruneED ED) (pruneED_d ED) Δ (hP MM S3) hc hm l)

/-- **the field `specialization`** from the B3.11/B3.10/B3.15 inputs and `GraphPointwise` (B3.17(b)) -/
theorem specialization_of_pointwise
    (hED : ∀ {m₁ m₂ m₃ : ℕ} (MM : MatchedMinimum m₁ m₂ m₃), Nonempty (EigenData MM.T))
    (hS : Orb.SectionsInput) (h10 : Orb.ProjEqInput) (hPol : O15.PolarInput) (hGr : O15.GraphInput)
    (hDeg : O15.DegreeInput) (hGP : GraphPointwise) :
    ∀ {m₁ m₂ m₃ : ℕ} (MM : MatchedMinimum m₁ m₂ m₃) (S3 : S3Data MM.T) (l : Fin 3),
      ¬ uPoly l ^ 2 ∣ atOne (S3.f l) :=
  specialization_fieldD hED (fun MM S3 => (hPol MM S3).1)
    (O15.posActiveCore_multOneD hS h10 (O15.activeOrbitInputD_of hS hPol hGr hDeg (multOneDelta_of_pointwise hGP)))

end S3.M17
