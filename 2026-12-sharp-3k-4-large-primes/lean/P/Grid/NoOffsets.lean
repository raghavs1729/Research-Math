import P.Grid.StripApply

/-!
# Grid/NoOffsets — B2.12, the contradiction (minimuminputs.md l.159–162)

`not_pairOffsets`: a matched minimum does not satisfy `PairOffsets`. From `strip_windows`,
`h·A` and `h·B` lie in arcs of length `1 − 2a` each, and `2(1 − 2a) < 1`; rectification (B1.4, the
named hypothesis `RectificationLeast`, the exact statement of `Circle.rectification_least`) makes
the trio good, against `MatchedMinimum.minimal`.
-/

open Finset

noncomputable section

namespace Circle.Grid

variable {m₁ m₂ m₃ : ℕ}

/-- the statement of `Circle.rectification_least` (B1.4, least form), as a named hypothesis -/
def RectificationLeast : Prop :=
  ∀ (_ : StripTheorem) {m₁ m₂ m₃ : ℕ} (T : Trio m₁ m₂ m₃), 0 < m₁ → 0 < m₂ → T.Strict →
    ∀ (h : ℕ), 0 < h → ∀ (u v : ℝ), u + v < 1 →
      InArc (dil h T.A.toSet) u → InArc (dil h T.B.toSet) v → T.Good

/-- a list whose starts are congruent after `×h` and whose widths are `≤ ℓ/h` -/
theorem inArc_of_windows {m : ℕ} (X : ArcList m) (h : ℕ) (i0 : Fin m) (ℓ : ℝ)
    (hint : ∀ i i', ∃ n : ℤ, (h : ℝ) * (X.b i - X.b i') = n)
    (hw : ∀ i, (h : ℝ) * X.width i ≤ ℓ) : InArc (dil h X.toSet) ℓ := by
  refine ⟨h * X.b i0, ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  simp only [ArcList.toSet, Set.mem_iUnion] at hx
  obtain ⟨i, r, hr, rfl⟩ := hx
  obtain ⟨n, hn⟩ := hint i i0
  refine ⟨h * X.b i0 + h * (r - X.b i), ⟨?_, ?_⟩, ?_⟩
  · have : 0 ≤ (h : ℝ) * (r - X.b i) := mul_nonneg (Nat.cast_nonneg _) (by linarith [hr.1])
    linarith
  · have h1 : (h : ℝ) * (r - X.b i) ≤ h * X.width i := by
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
      simp only [ArcList.width]; linarith [hr.2]
    linarith [hw i]
  · have hz : ((n : ℝ) : UnitAddCircle) = 0 := by
      rw [AddCircle.coe_eq_zero_iff]; exact ⟨n, by simp⟩
    show _ = h • ((r : ℝ) : UnitAddCircle)
    rw [← AddCircle.coe_nsmul, nsmul_eq_mul]
    have : (h : ℝ) * r = h * X.b i0 + h * (r - X.b i) + n := by rw [← hn]; ring
    have e : (((h : ℝ) * X.b i0 + h * (r - X.b i) + n : ℝ) : UnitAddCircle) =
        (((h : ℝ) * X.b i0 + h * (r - X.b i) : ℝ) : UnitAddCircle) := by
      rw [AddCircle.coe_add, hz, add_zero]
    rw [this, e]

/-- **B2.12, the contradiction**: a matched minimum does not satisfy `PairOffsets` -/
theorem not_pairOffsets (hstrip : StripTheorem) (hrect : RectificationLeast)
    (MM : MatchedMinimum m₁ m₂ m₃) : ¬ PairOffsets MM.T := by
  intro hoff
  obtain ⟨h, hh, hiA, hiB, hwA, hwB⟩ := strip_windows MM hoff hstrip
  have hm1 : 0 < m₁ := by have := MM.counts; omega
  have hm2 : 0 < m₂ := by have := MM.counts; omega
  have hA := inArc_of_windows MM.T.A h ⟨0, hm1⟩ _ hiA hwA
  have hB := inArc_of_windows MM.T.B h ⟨0, hm2⟩ _ hiB hwB
  have hq := MM.quarter_lt
  exact MM.minimal.2.2.2.2.1 (hrect hstrip MM.T hm1 hm2 MM.minimal.2.2.2.1 h hh _ _
    (by linarith) hA hB)

end Circle.Grid
