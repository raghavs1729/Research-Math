import P.Bridge.Interfaces

/-!
# Circle models at circumference four

For `α = 1/4`, the contradiction uses `QuarterTheoremSmall` in `Contact.at_four_of`.
-/

open Finset Filter Topology MeasureTheory
open scoped Pointwise

namespace BridgePlan

open LowDensity CirclePlan

variable {F : FailSeq}

/-- No semicircle multiplier for the three cores (output of §4 transported to the circle). -/
def NoSemicircles (M : CircleModel F) : Prop :=
  ∀ d : ℕ, 0 < d → ¬ ∀ i : Fin 3, InArc M.N (dil d (M.A i)) (M.N / 2)

/-- **9.1** (l.1516–1543): rational approximation. A trio of arc lists on `ℝ/4ℤ` with the hypotheses of
`QuarterTheoremSmall` except rationality, and without a semicircle multiplier, has a rational
perturbation with all the hypotheses and still no multiplier. -/
abbrev rational_approxStatement : Prop :=
  ∀ (m n l : ℕ) (cA ℓA : Fin m → ℝ) (cB ℓB : Fin n → ℝ) (cC ℓC : Fin l → ℝ)
    (hyp : let A := ⋃ i, arc (4:ℝ) (cA i) (ℓA i)
           let B := ⋃ i, arc (4:ℝ) (cB i) (ℓB i)
           let C := ⋃ i, arc (4:ℝ) (cC i) (ℓC i)
           IsArcUnion (4:ℝ) A m true ∧ IsArcUnion (4:ℝ) B n true ∧ IsArcUnion (4:ℝ) C l true ∧
           (∀ i, 0 < ℓA i) ∧ (∀ i, 0 < ℓB i) ∧ (∀ i, 0 < ℓC i) ∧
           (∑ i, ℓA i = 1) ∧ (∑ i, ℓB i = 1) ∧ (∑ i, ℓC i = 1) ∧
           (0 : AddCircle (4:ℝ)) ∉ openArcs (4:ℝ) cA ℓA + openArcs (4:ℝ) cB ℓB + openArcs (4:ℝ) cC ℓC ∧
           (∀ t : AddCircle (4:ℝ), t +ᵥ A = A → t = 0) ∧ (∀ t : AddCircle (4:ℝ), t +ᵥ B = B → t = 0) ∧
           (∀ t : AddCircle (4:ℝ), t +ᵥ C = C → t = 0) ∧ 3 ≤ m ∧ 3 ≤ n ∧ 3 ≤ l ∧
           (m = 3 → n = 3 → l = 3 →
             ¬ ((∃ t : AddCircle (4:ℝ), B = t +ᵥ A) ∧ ∃ t : AddCircle (4:ℝ), C = t +ᵥ A)) ∧
           ∀ d : ℕ, 0 < d → ¬ (InArc (4:ℝ) (dil d A) 2 ∧ InArc (4:ℝ) (dil d B) 2 ∧ InArc (4:ℝ) (dil d C) 2)),
    ∃ (cA' ℓA' : Fin m → ℚ) (cB' ℓB' : Fin n → ℚ) (cC' ℓC' : Fin l → ℚ),
      let A := ⋃ i, arc (4:ℝ) (cA' i) (ℓA' i)
      let B := ⋃ i, arc (4:ℝ) (cB' i) (ℓB' i)
      let C := ⋃ i, arc (4:ℝ) (cC' i) (ℓC' i)
      IsArcUnion (4:ℝ) A m true ∧ IsArcUnion (4:ℝ) B n true ∧ IsArcUnion (4:ℝ) C l true ∧
      (∀ i, 0 < ℓA' i) ∧ (∀ i, 0 < ℓB' i) ∧ (∀ i, 0 < ℓC' i) ∧
      (∑ i, ℓA' i = 1) ∧ (∑ i, ℓB' i = 1) ∧ (∑ i, ℓC' i = 1) ∧
      (0 : AddCircle (4:ℝ)) ∉ openArcs (4:ℝ) (fun i => (cA' i : ℝ)) (fun i => (ℓA' i : ℝ)) +
        openArcs (4:ℝ) (fun i => (cB' i : ℝ)) (fun i => (ℓB' i : ℝ)) +
        openArcs (4:ℝ) (fun i => (cC' i : ℝ)) (fun i => (ℓC' i : ℝ)) ∧
      (∀ t : AddCircle (4:ℝ), t +ᵥ A = A → t = 0) ∧ (∀ t : AddCircle (4:ℝ), t +ᵥ B = B → t = 0) ∧
      (∀ t : AddCircle (4:ℝ), t +ᵥ C = C → t = 0) ∧
      (m = 3 → n = 3 → l = 3 →
        ¬ ((∃ t : AddCircle (4:ℝ), B = t +ᵥ A) ∧ ∃ t : AddCircle (4:ℝ), C = t +ᵥ A)) ∧
      ∀ d : ℕ, 0 < d → ¬ (InArc (4:ℝ) (dil d A) 2 ∧ InArc (4:ℝ) (dil d B) 2 ∧ InArc (4:ℝ) (dil d C) 2)

/-! ### Sanity pass -/

/-- Smallest case: the counts `3,3,3` are allowed by `rational_approx` only without three translates;
check the clause is a genuine restriction (it is false for `m = n = l = 3` and equal lists). -/
example (A : Set (AddCircle (4:ℝ))) :
    ((∃ t : AddCircle (4:ℝ), A = t +ᵥ A) ∧ ∃ t : AddCircle (4:ℝ), A = t +ᵥ A) :=
  ⟨⟨0, by simp⟩, ⟨0, by simp⟩⟩

end BridgePlan
