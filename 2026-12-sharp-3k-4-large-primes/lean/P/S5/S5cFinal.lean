import P.S5.RankBridge
import P.S5.NoMatched

/-!
# S5/S5cFinal — `no_matchedMinimum` from the remaining named inputs (B5.7 now proved)

Named inputs left: section 2/3 statements (`hL` B2.9–10, `hF` B3.1, `hP` B3.8, `h1` claim (1),
`h5` B3.18, `htang` B3.9(b)), section 4 (`hlow` B5.2), `ChartsHyp` (findings 4–5), the core of B5.8
(`TangencyCore`), the first half of B5.9 (`KernelSectionHyp`), and `hpos` (finding 3).
-/

namespace Circle.S5c

open Circle

variable {m₁ m₂ m₃ : ℕ}

theorem no_matchedMinimum_of' (MM : MatchedMinimum m₁ m₂ m₃)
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
    (hcore : ∀ S3 : S3Data MM.T, TangencyCore MM S3)
    (hks : KernelSectionHyp MM) : False :=
  no_matchedMinimum_of MM hpos hL hF hP hlow
    (fun S3 => markedPointsHyp_of MM S3 hpos h1 (h5 S3) (hcharts S3))
    (fun S3 => tangencyHyp_of_core MM S3 hpos (htang S3) (hcore S3)) hks

end Circle.S5c
