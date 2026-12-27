import P.Kneser.RectLeast

/-!
# B1.4 in the exact form of `P/Circle/B1Statements.lean`

The two theorems below have the statements of `Circle.rectification_prescribed` and
`Circle.rectification_least` (corrected form, nonempty lists), copied verbatim. The hypothesis
`StripTheorem` is not used, since the strip theorem is proved in `P/Kneser/Strip.lean`. The
`example`s check that the statements agree with ones.
-/

open Set Pointwise

noncomputable section

namespace Circle

theorem rectification_prescribed_proof (_hstrip : StripTheorem) {m₁ m₂ m₃ : ℕ} (T : Trio m₁ m₂ m₃)
    (hm₁ : 0 < m₁) (hm₂ : 0 < m₂) (pts : Finset 𝕋)
    (havoid : (0 : 𝕋) ∉ T.A.interiorSet + T.B.interiorSet + (T.C.toSet ∪ pts))
    (hstrict : T.deficit < T.A.mass ∧ T.deficit < T.B.mass ∧ T.deficit < T.C.mass)
    (h : ℕ) (hh : 0 < h) (cA cB u v : ℝ) (huv : u + v < 1)
    (hwA : dil h T.A.toSet ⊆ ((↑) : ℝ → 𝕋) '' Icc (h * cA) (h * cA + u))
    (hwB : dil h T.B.toSet ⊆ ((↑) : ℝ → 𝕋) '' Icc (h * cB) (h * cB + v))
    (hgen : AddSubgroup.closure
      ({x | ∃ j ∈ labels h cA u T.A.toSet, ∃ j' ∈ labels h cA u T.A.toSet, x = j - j'} ∪
       {x | ∃ j ∈ labels h cB v T.B.toSet, ∃ j' ∈ labels h cB v T.B.toSet, x = j - j'}) = ⊤) :
    InArc (dil h T.A.toSet) (T.A.mass + T.deficit) ∧
    InArc (dil h T.B.toSet) (T.B.mass + T.deficit) ∧
    InArc (dil h (T.C.toSet ∪ pts)) (T.C.mass + T.deficit) :=
  rectification_prescribed' T hm₁ hm₂ pts havoid hstrict h hh cA cB u v huv hwA hwB hgen

theorem rectification_least_proof (_hstrip : StripTheorem) {m₁ m₂ m₃ : ℕ} (T : Trio m₁ m₂ m₃)
    (hm₁ : 0 < m₁) (hm₂ : 0 < m₂) (hT : T.Strict) (h : ℕ) (hh : 0 < h) (u v : ℝ) (huv : u + v < 1)
    (hA : InArc (dil h T.A.toSet) u) (hB : InArc (dil h T.B.toSet) v) : T.Good :=
  rectification_least' T hm₁ hm₂ hT h hh u v huv hA hB

end Circle
