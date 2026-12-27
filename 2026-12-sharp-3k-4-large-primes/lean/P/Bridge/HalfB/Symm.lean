import P.Bridge.Defs

/-!
# Block `HalfB`: permutation invariance of extremal failures

`Extremal A B C` is invariant under every permutation of the three sides. Used to apply statements
written for one pair of sides (e.g. `diam_pair` for `(B, C)`) to any pair, and to sort sides.
All proved; no hypotheses.
-/

open Finset
open scoped Pointwise

namespace BridgePlan.HalfB

open LowDensity

variable {p : ℕ} [Fact p.Prime]

set_option linter.unusedSectionVars false

theorem isTranslate_symm {X Y : Finset (ZMod p)} (h : IsTranslate X Y) : IsTranslate Y X := by
  obtain ⟨t, rfl⟩ := h
  refine ⟨-t, ?_⟩
  rw [Finset.image_image]
  have : ((fun y => y + -t) ∘ fun y => y + t) = id := by funext y; simp
  rw [this, Finset.image_id]

theorem isTranslate_comm {X Y : Finset (ZMod p)} : IsTranslate X Y ↔ IsTranslate Y X :=
  ⟨isTranslate_symm, isTranslate_symm⟩

theorem delta_swap (r : ℤ) (X Y Z : Finset (ZMod p)) : delta r X Y Z = delta r X Z Y := by
  unfold delta
  congr 1
  apply propext
  constructor
  · rintro (⟨h0, h1 | h1⟩ | ⟨h2, h3, h4, h5⟩)
    · exact Or.inl ⟨h0, Or.inr h1⟩
    · exact Or.inl ⟨h0, Or.inl h1⟩
    · exact Or.inr ⟨h2, isTranslate_symm h3, h5, h4⟩
  · rintro (⟨h0, h1 | h1⟩ | ⟨h2, h3, h4, h5⟩)
    · exact Or.inl ⟨h0, Or.inr h1⟩
    · exact Or.inl ⟨h0, Or.inl h1⟩
    · exact Or.inr ⟨h2, isTranslate_symm h3, h5, h4⟩

theorem trioR_swap (A B C : Finset (ZMod p)) : trioR B A C = trioR A B C := by
  unfold trioR; ring

theorem trioR_rot (A B C : Finset (ZMod p)) : trioR B C A = trioR A B C := by
  unfold trioR; ring

theorem squares_swap (A B C : Finset (ZMod p)) : squares B A C = squares A B C := by
  unfold squares; ring

theorem squares_rot (A B C : Finset (ZMod p)) : squares B C A = squares A B C := by
  unfold squares; ring

theorem avoids_swap {A B C : Finset (ZMod p)} (h : Avoids A B C) : Avoids B A C := by
  intro b hb a ha c hc
  have := h a ha b hb c hc
  rwa [add_comm b a]

theorem avoids_rot {A B C : Finset (ZMod p)} (h : Avoids A B C) : Avoids B C A := by
  intro b hb c hc a ha
  have := h a ha b hb c hc
  intro h'; apply this; rw [← h']; ring

theorem admissible_swap {A B C : Finset (ZMod p)} (h : Admissible A B C) : Admissible B A C := by
  obtain ⟨hA, hB, hC, hav, h1, h2, h3⟩ := h
  refine ⟨hB, hA, hC, avoids_swap hav, ?_, ?_, ?_⟩ <;> rw [trioR_swap]
  · exact h2
  · exact h1
  · rw [delta_swap]; exact h3

theorem admissible_rot {A B C : Finset (ZMod p)} (h : Admissible A B C) : Admissible B C A := by
  obtain ⟨hA, hB, hC, hav, h1, h2, h3⟩ := h
  refine ⟨hB, hC, hA, avoids_rot hav, ?_, ?_, ?_⟩ <;> rw [trioR_rot]
  · rw [delta_swap]; exact h2
  · rw [delta_swap]; exact h3
  · exact h1

theorem solved_swap {r : ℤ} {A B C : Finset (ZMod p)} (h : Solved r A B C) : Solved r B A C := by
  obtain ⟨d, hd, h1, h2, h3⟩ := h
  exact ⟨d, hd, h2, h1, h3⟩

theorem solved_rot {r : ℤ} {A B C : Finset (ZMod p)} (h : Solved r A B C) : Solved r B C A := by
  obtain ⟨d, hd, h1, h2, h3⟩ := h
  exact ⟨d, hd, h2, h3, h1⟩

theorem bad_swap {A B C : Finset (ZMod p)} (h : Bad A B C) : Bad B A C := by
  refine ⟨admissible_swap h.1, fun hs => h.2 ?_⟩
  rw [trioR_swap] at hs
  exact solved_swap hs

theorem bad_rot {A B C : Finset (ZMod p)} (h : Bad A B C) : Bad B C A := by
  refine ⟨admissible_rot h.1, fun hs => h.2 ?_⟩
  rw [trioR_rot] at hs
  exact solved_rot (solved_rot hs)

theorem extremal_swap {A B C : Finset (ZMod p)} (h : Extremal A B C) : Extremal B A C where
  bad := bad_swap h.bad
  least S U V hb := by rw [trioR_swap A B C]; exact h.least S U V hb
  greatest S U V hb he := by
    rw [squares_swap A B C]; rw [trioR_swap A B C] at he; exact h.greatest S U V hb he

theorem extremal_rot {A B C : Finset (ZMod p)} (h : Extremal A B C) : Extremal B C A where
  bad := bad_rot h.bad
  least S U V hb := by rw [trioR_rot A B C]; exact h.least S U V hb
  greatest S U V hb he := by
    rw [squares_rot A B C]; rw [trioR_rot A B C] at he; exact h.greatest S U V hb he

/-- The remaining swap, as a composite. -/
theorem extremal_swap23 {A B C : Finset (ZMod p)} (h : Extremal A B C) : Extremal A C B :=
  extremal_swap (extremal_rot (extremal_rot h))

theorem extremal_swap13 {A B C : Finset (ZMod p)} (h : Extremal A B C) : Extremal C B A :=
  extremal_swap (extremal_rot h)

/-- Every pair of distinct sides can be put in positions `(2, 3)` with a third side in front. -/
theorem extremal_pair (A B C : Finset (ZMod p)) (h : Extremal A B C) (i j : Fin 3) (hij : i ≠ j) :
    Extremal (side A B C (3 - i - j)) (side A B C i) (side A B C j) := by
  fin_cases i <;> fin_cases j <;> simp at hij <;> simp [side]
  · exact extremal_rot (extremal_rot h)
  · exact extremal_swap h
  · exact extremal_swap13 h
  · exact h
  · exact extremal_rot h
  · exact extremal_swap23 h

end BridgePlan.HalfB
