import P.Reduction.Connect
import P.Reduction.PolyBad

/-!
# The reduction §1 complete: B1.6 proved, hence the circle theorem from the absence of matched minima

`polytopeBad_holds`: the linalg hypothesis `Circle.PolytopeBad` (= `polytope_bad`).
`exists_matchedMinimum_holds`: `exists_matchedMinimum` (B1.7–B1.11, linalg argument),
with M1, B1.4 and B1.6 proved.
`circleTheorem_of_no_matchedMinimum_holds`: `circleTheorem_of_no_matchedMinimum`
(B1.12).
-/

noncomputable section

namespace Reduction

open Circle

theorem rectPrescribed_holds : RectPrescribedH :=
  fun T hm₁ hm₂ pts havoid hstrict h hh cA cB u v huv hwA hwB hgen =>
    rectification_prescribed' T hm₁ hm₂ pts havoid hstrict h hh cA cB u v huv hwA hwB hgen

theorem rectLeastH_holds : RectLeastH :=
  fun T hm₁ hm₂ hT h hh u v huv hA hB => rectification_least' T hm₁ hm₂ hT h hh u v huv hA hB

/-- **B1.6** in the shape of the linalg hypothesis -/
theorem polytopeBad_holds : PolytopeBad :=
  fun T₀ h₀ bA eA bB eB bC eC hord htriple hF =>
    polytope_bad_proof rectLeastH_holds rectPrescribed_holds T₀ h₀ bA eA bB eB bC eC hord htriple hF

/-- **B1.6**, the original statement -/
theorem polytope_bad_holds {m₁ m₂ m₃ : ℕ} (_hstrip : StripTheorem) (T₀ : Trio m₁ m₂ m₃)
    (h₀ : MinimalBad T₀) (bA eA : Fin m₁ → ℝ) (bB eB : Fin m₂ → ℝ) (bC eC : Fin m₃ → ℝ)
    (hord : (∀ i, bA i ≤ eA i) ∧ (∀ j, bB j ≤ eB j) ∧ (∀ k, bC k ≤ eC k) ∧
      (∀ i i', i < i' → eA i ≤ bA i') ∧ (∀ j j', j < j' → eB j ≤ bB j') ∧
      (∀ k k', k < k' → eC k ≤ bC k') ∧
      (∀ i i', eA i' ≤ bA i + 1) ∧ (∀ j j', eB j' ≤ bB j + 1) ∧ (∀ k k', eC k' ≤ bC k + 1))
    (htriple : ∀ i j k, (T₀.K i j k : ℝ) ≤ bA i + bB j + bC k ∧ eA i + eB j + eC k ≤ T₀.K i j k + 1)
    (hF : 1 < (∑ i, (eA i - bA i)) + (∑ j, (eB j - bB j)) + (∑ k, (eC k - bC k)) +
      min (∑ i, (eA i - bA i)) (min (∑ j, (eB j - bB j)) (∑ k, (eC k - bC k)))) :
    ∃ T : Trio m₁ m₂ m₃, T.A.b = bA ∧ T.A.e = eA ∧ T.B.b = bB ∧ T.B.e = eB ∧ T.C.b = bC ∧
      T.C.e = eC ∧ T.Strict ∧ ¬ T.Good :=
  polytope_bad_proof rectLeastH_holds rectPrescribed_holds T₀ h₀ bA eA bB eB bC eC hord htriple hF

/-- **B1.7–B1.11**, the original statement -/
theorem exists_matchedMinimum_holds (hM1 : CircleSumsetIneq) (hstrip : StripTheorem)
    {m₁ m₂ m₃ : ℕ} (T : Trio m₁ m₂ m₃) (hm₁ : 0 < m₁) (hm₂ : 0 < m₂) (hm₃ : 0 < m₃)
    (hT : T.Strict) (hbad : ¬ T.Good) :
    ∃ (n₁ n₂ n₃ : ℕ), n₁ + n₂ + n₃ ≤ m₁ + m₂ + m₃ ∧ Nonempty (MatchedMinimum n₁ n₂ n₃) :=
  exists_matchedMinimum_of hM1 polytopeBad_holds rectLeast_holds T hm₁ hm₂ hm₃ hT hbad

/-- **B1.12**, the original statement -/
theorem circleTheorem_of_no_matchedMinimum_holds (_hM1 : CircleSumsetIneq) (_hstrip : StripTheorem)
    (h : ∀ m₁ m₂ m₃, IsEmpty (MatchedMinimum m₁ m₂ m₃)) : CirclePlan.CircleTheorem :=
  circleTheorem_of_polytopeBad polytopeBad_holds h

end Reduction
