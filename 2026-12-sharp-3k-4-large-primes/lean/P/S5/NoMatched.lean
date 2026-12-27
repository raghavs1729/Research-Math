import P.S5.UpperGlue

/-!
# S5/NoMatched — `no_matchedMinimum` from the section 3 inputs, `lower_width` and `upper_width`

PROOF.md l.380–384; w2-a89.tex (end of the proof of the upper step). The section 3 and 4 inputs are
taken with exact statements (as hypotheses on the given matched minimum):
`lineStructure_resp` (B2.9–B2.10), `focalGraph_exists` (B3.1), `projectedEquations` (B3.8),
`lower_width` (B5.2). `upper_width` is `upper_width_of` (UpperGlue).
-/

open Polynomial Matrix

noncomputable section

namespace Circle.S5c

open Circle

variable {m₁ m₂ m₃ : ℕ}

/-- a nonzero polynomial over `ℂ` has a point where it does not vanish -/
theorem exists_of_generically {σ : Type*} {P : (σ → ℂ) → Prop}
    (h : Generically (σ := σ) (K := ℂ) P) : ∃ x, P x := by
  obtain ⟨p, hp, hP⟩ := h
  by_contra hne
  push Not at hne
  refine hp (MvPolynomial.funext fun x => ?_)
  by_contra hx
  exact hne x (hP x (by simpa using hx))

/-- the §3 data exist (from outline statements of B2.9–B2.10, B3.1, B3.8) -/
theorem exists_S3Data (MM : MatchedMinimum m₁ m₂ m₃)
    (hL : ∃ Rsp : SeparatedResponse m₁ m₂ m₃, IsLineResponse MM.T Rsp)
    (hF : ∀ Rsp : SeparatedResponse m₁ m₂ m₃, IsLineResponse MM.T Rsp →
      Generically (σ := Idx m₁ m₂ m₃) (K := ℂ) fun x =>
        ∃ G : FocalChart m₁ m₂ m₃, G.v₀ = projE' x ∧ IsFocalChart MM.T Rsp G)
    (hP : ∀ (Rsp : SeparatedResponse m₁ m₂ m₃), IsLineResponse MM.T Rsp →
      ∀ G : FocalChart m₁ m₂ m₃, IsFocalChart MM.T Rsp G →
        ∃ f : Fin 3 → MvPolynomial (ZX m₁ m₂ m₃) ℂ, ∀ l,
          IsProjEq (G.graphPoints MM.T) l (f l) ∧ Irreducible (f l) ∧ LaurentPrimitive (f l) ∧
            HomogX (f l)) :
    Nonempty (S3Data MM.T) := by
  obtain ⟨Rsp, hR⟩ := hL
  obtain ⟨x, G, -, hG⟩ := exists_of_generically (hF Rsp hR)
  obtain ⟨f, hf⟩ := hP Rsp hR G hG
  exact ⟨⟨Rsp, hR, G, hG, f, hf⟩⟩

/-- **`no_matchedMinimum`** from `lower_width`, `upper_width` and the existence of the §3 data -/
theorem no_matchedMinimum_of_widths (MM : MatchedMinimum m₁ m₂ m₃) (S3 : S3Data MM.T)
    (hlow : ∃ l l' : Fin 3, l ≠ l' ∧ 1 - 2 * MM.T.A.mass < width MM.T 1 (S3.f l) ∧
      1 - 2 * MM.T.A.mass < width MM.T 1 (S3.f l'))
    (hup : ∀ l, width MM.T 1 (S3.f l) ≤ 1 - 2 * MM.T.A.mass) : False := by
  obtain ⟨l, -, -, h, -⟩ := hlow
  exact absurd (hup l) (not_le.mpr h)

/-- **`no_matchedMinimum`** (outline conclusion), from the named hypotheses: the section 3 inputs
(`hL`, `hF`, `hP`), `lower_width` (`hlow`), and for `upper_width` the B5.7 statement (`hmk`), the
corrected B5.8 (`htg`) and the first half of B5.9 (`hks`), for a trio with nonnegative lifted starts. -/
theorem no_matchedMinimum_of (MM : MatchedMinimum m₁ m₂ m₃)
    (hpos : ∀ a, 0 ≤ MM.T.startOf a)
    (hL : ∃ Rsp : SeparatedResponse m₁ m₂ m₃, IsLineResponse MM.T Rsp)
    (hF : ∀ Rsp : SeparatedResponse m₁ m₂ m₃, IsLineResponse MM.T Rsp →
      Generically (σ := Idx m₁ m₂ m₃) (K := ℂ) fun x =>
        ∃ G : FocalChart m₁ m₂ m₃, G.v₀ = projE' x ∧ IsFocalChart MM.T Rsp G)
    (hP : ∀ (Rsp : SeparatedResponse m₁ m₂ m₃), IsLineResponse MM.T Rsp →
      ∀ G : FocalChart m₁ m₂ m₃, IsFocalChart MM.T Rsp G →
        ∃ f : Fin 3 → MvPolynomial (ZX m₁ m₂ m₃) ℂ, ∀ l,
          IsProjEq (G.graphPoints MM.T) l (f l) ∧ Irreducible (f l) ∧ LaurentPrimitive (f l) ∧
            HomogX (f l))
    (hlow : ∀ S3 : S3Data MM.T, ∃ l l' : Fin 3, l ≠ l' ∧
      1 - 2 * MM.T.A.mass < width MM.T 1 (S3.f l) ∧ 1 - 2 * MM.T.A.mass < width MM.T 1 (S3.f l'))
    (hmk : ∀ S3 : S3Data MM.T, MarkedPointsHyp MM S3) (htg : ∀ S3 : S3Data MM.T, TangencyHyp MM S3)
    (hks : KernelSectionHyp MM) : False := by
  obtain ⟨S3⟩ := exists_S3Data MM hL hF hP
  exact no_matchedMinimum_of_widths MM S3 (hlow S3)
    (fun l => upper_width_of MM S3 l hpos (hmk S3) (htg S3) hks)

end Circle.S5c
