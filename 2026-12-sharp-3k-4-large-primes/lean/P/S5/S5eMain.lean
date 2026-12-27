import P.S5.S5eFinal
import P.S5.CylPoint

/-!
# S5/S5eMain — section 5 with `cylinder` discharged

`no_matchedMinimum_s5e'`: `no_matchedMinimum_s5e` without the input `hcyl` (`CylinderRank'`, now
`cylinderRank'_of` from claim (1), CylPoint.lean).
-/

noncomputable section

namespace Circle.S5c

open Circle Circle.S5

variable {m₁ m₂ m₃ : ℕ}

/-- **`no_matchedMinimum`**, inputs: section 2/3 `hL`, `hF`, `hP`, `h1`, `h5`, `hcharts`, `htang`;
section 4 `hlow`; Galois `hswap` (a transposition), `h2` (double transitivity); library `hsat`; `hpos`. -/
theorem no_matchedMinimum_s5e' (MM : MatchedMinimum m₁ m₂ m₃)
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
    (hswap : ∀ S3 : S3Data MM.T, ∀ i, ∃ Q₀ : ℕ, ∀ (Q : ℕ), Q.Prime → Q₀ ≤ Q →
      ∀ lo hi, WindowNear MM.T Q i 1 lo hi → GaloisSwapInput Q lo hi (S3.f i))
    (h2 : ∀ S3 : S3Data MM.T, ∀ i, ∃ Q₀ : ℕ, ∀ (Q : ℕ), Q.Prime → Q₀ ≤ Q →
      ∀ lo hi, WindowNear MM.T Q i 1 lo hi → GaloisTwoTransInput Q lo hi (S3.f i))
    (hsat : SaturatedSection') : False :=
  no_matchedMinimum_s5e MM hpos hL hF hP hlow h1 h5 hcharts htang
    (fun S3 i => cylinderRank'_of MM S3 i h1) hswap h2 hsat

end Circle.S5c
