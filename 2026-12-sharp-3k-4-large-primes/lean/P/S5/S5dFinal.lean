import P.S5.TangFinal
import P.S5.S5cFinal
import P.S5.KerSec2

/-!
# S5/S5dFinal — `no_matchedMinimum` with B5.7 and B5.8 discharged

B5.7 with its initial tuple (`markedPoints_full`) and the corrected B5.8 (`tangencyHyp'_of`) give
`MarkedGood`, hence `upper_width` (`upper_width_of_good`) from the first half of B5.9
(`KernelSectionHyp`); with `lower_width` and the section 3 data this excludes a matched minimum.
-/

open Polynomial Matrix

noncomputable section

namespace Circle.S5c

open Circle Circle.S5

variable {m₁ m₂ m₃ : ℕ}

/-- **B5.7 + B5.8** from the named inputs -/
theorem markedGood_of' (MM : MatchedMinimum m₁ m₂ m₃) (S3 : S3Data MM.T)
    (hpos : ∀ a, 0 ≤ MM.T.startOf a) (h1 : twoR MM.T = twoK MM.T + 2)
    (h5 : ∀ l, ∃ B, atOne (S3.f l) = uPoly l * B ∧ ¬ uPoly l ∣ B)
    (hcharts : ChartsHyp MM S3) (htang : TangencyB39 MM S3) (hcyl : ∀ i, CylinderRank' MM S3 i)
    (hmono : ∀ i (Q : ℕ), Q.Prime → ∀ lo hi, WindowNear MM.T Q i 1 lo hi →
      MonodromyTransfer Q (S3.f i) lo hi) : MarkedGood MM S3 := by
  intro i D' hD
  obtain ⟨Q₁, hQ₁⟩ := markedPoints_full MM S3 hpos h1 h5 hcharts i D' hD
  obtain ⟨Q₂, hQ₂⟩ := tangencyHyp'_of MM S3 hpos h5 hcyl hmono htang i D' hD
  refine ⟨Q₁ + Q₂, fun Q hQp hQ ξs hinj hroot => ?_⟩
  obtain ⟨ξ0, ε, hnb, hinit⟩ := hQ₁ Q hQp (by omega) ξs hinj hroot
  obtain ⟨t, ξ, hg⟩ := hQ₂ Q hQp (by omega) ξs hinj hroot ξ0 hinit ε hnb.1
  exact ⟨ξ0, ε, t, ξ, hnb, hg⟩

/-- **B5.7 + B5.8** from the named inputs (monodromy at large primes) -/
theorem markedGood_of_large (MM : MatchedMinimum m₁ m₂ m₃) (S3 : S3Data MM.T)
    (hpos : ∀ a, 0 ≤ MM.T.startOf a) (h1 : twoR MM.T = twoK MM.T + 2)
    (h5 : ∀ l, ∃ B, atOne (S3.f l) = uPoly l * B ∧ ¬ uPoly l ∣ B)
    (hcharts : ChartsHyp MM S3) (htang : TangencyB39 MM S3) (hcyl : ∀ i, CylinderRank' MM S3 i)
    (hmono : ∀ i, ∃ Q₀ : ℕ, ∀ (Q : ℕ), Q.Prime → Q₀ ≤ Q → ∀ lo hi, WindowNear MM.T Q i 1 lo hi →
      MonodromyTransfer Q (S3.f i) lo hi) : MarkedGood MM S3 := by
  intro i D' hD
  obtain ⟨Q₁, hQ₁⟩ := markedPoints_full MM S3 hpos h1 h5 hcharts i D' hD
  obtain ⟨Q₂, hQ₂⟩ := tangencyHyp'_of_large MM S3 hpos h5 hcyl hmono htang i D' hD
  refine ⟨Q₁ + Q₂, fun Q hQp hQ ξs hinj hroot => ?_⟩
  obtain ⟨ξ0, ε, hnb, hinit⟩ := hQ₁ Q hQp (by omega) ξs hinj hroot
  obtain ⟨t, ξ, hg⟩ := hQ₂ Q hQp (by omega) ξs hinj hroot ξ0 hinit ε hnb.1
  exact ⟨ξ0, ε, t, ξ, hnb, hg⟩

/-- **`no_matchedMinimum`** (outline conclusion) from the named inputs: section 2/3 (`hL` B2.9–10,
`hF` B3.1, `hP` B3.8, `h1` claim (1), `h5` B3.18, `hcharts` charts at generic points, `htang` B3.9(b),
`hcyl` B3.9(a) maximal rank on the cylinder), section 4 (`hlow` B5.2), library (`hmono` monodromy,
`hks` B5.9 first half — vector bundles on `P¹`), and `hpos` (normalization of the lifts). -/
theorem no_matchedMinimum_s5d (MM : MatchedMinimum m₁ m₂ m₃)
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
    (h1 : twoR MM.T = twoK MM.T + 2)
    (h5 : ∀ S3 : S3Data MM.T, ∀ l, ∃ B, atOne (S3.f l) = uPoly l * B ∧ ¬ uPoly l ∣ B)
    (hcharts : ∀ S3 : S3Data MM.T, ChartsHyp MM S3)
    (htang : ∀ S3 : S3Data MM.T, TangencyB39 MM S3)
    (hcyl : ∀ S3 : S3Data MM.T, ∀ i, CylinderRank' MM S3 i)
    (hmono : ∀ S3 : S3Data MM.T, ∀ i (Q : ℕ), Q.Prime → ∀ lo hi, WindowNear MM.T Q i 1 lo hi →
      MonodromyTransfer Q (S3.f i) lo hi)
    (hks : KernelSectionHyp MM) : False := by
  obtain ⟨S3⟩ := exists_S3Data MM hL hF hP
  exact no_matchedMinimum_of_widths MM S3 (hlow S3) (fun l => upper_width_of_good MM S3 l hpos
    (markedGood_of' MM S3 hpos h1 (h5 S3) (hcharts S3) (htang S3) (hcyl S3) (hmono S3)) hks)

/-- **`no_matchedMinimum`** with B5.9 reduced to the library fact `SaturatedSection'` (vector bundles
on `P¹`). Named inputs: section 2/3 `hL`, `hF`, `hP`, `h1`, `h5`, `hcharts`, `htang`, `hcyl`;
section 4 `hlow`; library `hmono` (monodromy), `hsat` (saturated subbundles on `P¹`); `hpos`. -/
theorem no_matchedMinimum_s5d' (MM : MatchedMinimum m₁ m₂ m₃)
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
    (h1 : twoR MM.T = twoK MM.T + 2)
    (h5 : ∀ S3 : S3Data MM.T, ∀ l, ∃ B, atOne (S3.f l) = uPoly l * B ∧ ¬ uPoly l ∣ B)
    (hcharts : ∀ S3 : S3Data MM.T, ChartsHyp MM S3)
    (htang : ∀ S3 : S3Data MM.T, TangencyB39 MM S3)
    (hcyl : ∀ S3 : S3Data MM.T, ∀ i, CylinderRank' MM S3 i)
    (hmono : ∀ S3 : S3Data MM.T, ∀ i (Q : ℕ), Q.Prime → ∀ lo hi, WindowNear MM.T Q i 1 lo hi →
      MonodromyTransfer Q (S3.f i) lo hi)
    (hsat : SaturatedSection') : False :=
  no_matchedMinimum_s5d MM hpos hL hF hP hlow h1 h5 hcharts htang hcyl hmono
    (kernelSectionHyp_of MM hpos (by omega) hsat)

end Circle.S5c
