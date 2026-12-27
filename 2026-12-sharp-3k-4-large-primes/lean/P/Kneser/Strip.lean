import P.Kneser.StripNormal

/-!
# The strip theorem (BLUEPRINT B1.5, finite/strip.md l.3–154)

`F` a finite abelian group, `ℝ × F` with Lebesgue measure times normalized counting measure.
`A, B ⊆ ℝ × F` are finite unions of positive-length closed intervals on sheets, with masses
`a, b > 0`; the differences of occupied sheet labels of `A`, together with those of `B`, generate
`F`; `s = μ(A + B)`, `d = s − a − b < min(a, b)`. Then the horizontal spans of `A, B` are at most
`a + d, b + d`, and `A + B ⊇ I × F` for an interval `I` of length `a + b`.

Proof (following the text, with the details of UNCLEAR U6, U7 filled in): normalize by horizontal
translations (`strip_core`, `P/Kneser/StripNormal.lean`); larger span (`larger_span`), smaller span
(`smaller_span`), interval on all sheets (`interval_all_sheets`). Here the case `span B ≤ span A`
is reduced to by symmetry.
-/

open MeasureTheory Set Pointwise

noncomputable section

namespace CirclePlan

variable {F : Type*} [AddCommGroup F] [Fintype F] [DecidableEq F]

/-- **Strip theorem** (finite/strip.md). -/
theorem strip_theorem {A B : Set (ℝ × F)} (hA : IsStripArcUnion A) (hB : IsStripArcUnion B)
    (hAne : A.Nonempty) (hBne : B.Nonempty)
    (hgen : AddSubgroup.closure ((stripSheets A - stripSheets A) ∪ (stripSheets B - stripSheets B))
      = ⊤)
    (hd : stripMass (A + B) - stripMass A - stripMass B < min (stripMass A) (stripMass B)) :
    hspan A ≤ stripMass (A + B) - stripMass B ∧ hspan B ≤ stripMass (A + B) - stripMass A ∧
      ∃ x : ℝ, Icc x (x + stripMass A + stripMass B) ×ˢ (univ : Set F) ⊆ A + B := by
  have hn : (0 : ℝ) < Fintype.card F := by exact_mod_cast Fintype.card_pos
  unfold stripMass at hd ⊢
  rw [← sub_div, ← sub_div, min_div_div_right hn.le, div_lt_div_iff_of_pos_right hn] at hd
  have key : ∀ {X Y : Set (ℝ × F)}, IsStripArcUnion X → IsStripArcUnion Y → X.Nonempty →
      Y.Nonempty →
      AddSubgroup.closure ((stripSheets X - stripSheets X) ∪ (stripSheets Y - stripSheets Y)) = ⊤ →
      rawMass (X + Y) - rawMass X - rawMass Y < min (rawMass X) (rawMass Y) →
      hspan Y ≤ hspan X →
      hspan X ≤ rawMass (X + Y) / Fintype.card F - rawMass Y / Fintype.card F ∧
        hspan Y ≤ rawMass (X + Y) / Fintype.card F - rawMass X / Fintype.card F ∧
        ∃ x : ℝ, Icc x (x + rawMass X / Fintype.card F + rawMass Y / Fintype.card F) ×ˢ
          (univ : Set F) ⊆ X + Y := by
    intro X Y hX hY hXne hYne hg hd' hle
    obtain ⟨h1, h2, x, hx⟩ := strip_core hX hY hXne hYne hg hd' hle
    refine ⟨?_, ?_, x, ?_⟩
    · rw [← sub_div, le_div_iff₀ hn, mul_comm]; exact h1
    · rw [← sub_div, le_div_iff₀ hn, mul_comm]; exact h2
    · rwa [add_assoc, ← add_div]
  rcases le_total (hspan B) (hspan A) with hle | hle
  · exact key hA hB hAne hBne hgen hd hle
  · have hgen' : AddSubgroup.closure ((stripSheets B - stripSheets B) ∪
        (stripSheets A - stripSheets A)) = ⊤ := by rw [union_comm]; exact hgen
    have hd' : rawMass (B + A) - rawMass B - rawMass A < min (rawMass B) (rawMass A) := by
      rw [add_comm B A, min_comm]; linarith
    obtain ⟨h1, h2, x, hx⟩ := key hB hA hBne hAne hgen' hd' hle
    rw [add_comm B A] at h1 h2 hx
    refine ⟨h2, h1, x, ?_⟩
    rwa [add_right_comm x]

end CirclePlan
