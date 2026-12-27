import P.Bridge.Finite.W4bDefs

/-!
# Permutations of an extremal failure

`Extremal A B C` is invariant under exchanging any two sides (δ is symmetric in its last two
arguments; `r`, the sum of squares, avoidance and `Solved` are symmetric).
-/

open Finset
open scoped Pointwise

namespace BridgePlan.Finite

open LowDensity

set_option linter.unusedSectionVars false

variable {p : ℕ} [Fact p.Prime]

theorem isTranslate_symm {X Y : Finset (ZMod p)} (h : IsTranslate X Y) : IsTranslate Y X := by
  obtain ⟨t, rfl⟩ := h
  refine ⟨-t, ?_⟩
  rw [image_image]; ext y; simp

theorem delta_swap (r : ℤ) (X Y Z : Finset (ZMod p)) : delta r X Y Z = delta r X Z Y := by
  unfold delta
  have e1 : ((0 ≤ r ∧ (IsTranslate X Y ∨ IsTranslate X Z)) ∨
      (2 ≤ r ∧ IsTranslate Y Z ∧ (Y.card : ℤ) = r + 4 ∧ (Z.card : ℤ) = r + 4)) ↔
      ((0 ≤ r ∧ (IsTranslate X Z ∨ IsTranslate X Y)) ∨
      (2 ≤ r ∧ IsTranslate Z Y ∧ (Z.card : ℤ) = r + 4 ∧ (Y.card : ℤ) = r + 4)) := by
    constructor
    · rintro (⟨h0, h1 | h1⟩ | ⟨h2, h3, h4, h5⟩)
      · exact Or.inl ⟨h0, Or.inr h1⟩
      · exact Or.inl ⟨h0, Or.inl h1⟩
      · exact Or.inr ⟨h2, isTranslate_symm h3, h5, h4⟩
    · rintro (⟨h0, h1 | h1⟩ | ⟨h2, h3, h4, h5⟩)
      · exact Or.inl ⟨h0, Or.inr h1⟩
      · exact Or.inl ⟨h0, Or.inl h1⟩
      · exact Or.inr ⟨h2, isTranslate_symm h3, h5, h4⟩
  by_cases hc : ((0 ≤ r ∧ (IsTranslate X Y ∨ IsTranslate X Z)) ∨
      (2 ≤ r ∧ IsTranslate Y Z ∧ (Y.card : ℤ) = r + 4 ∧ (Z.card : ℤ) = r + 4))
  · rw [if_pos hc, if_pos (e1.1 hc)]
  · rw [if_neg hc, if_neg (fun h => hc (e1.2 h))]

theorem trioR_swap12 (A B C : Finset (ZMod p)) : trioR B A C = trioR A B C := by
  unfold trioR; ring

theorem trioR_swap23 (A B C : Finset (ZMod p)) : trioR A C B = trioR A B C := by
  unfold trioR; ring

theorem bad_swap12 {A B C : Finset (ZMod p)} (h : Bad A B C) : Bad B A C := by
  obtain ⟨⟨hA, hB, hC, hav, h1, h2, h3⟩, hs⟩ := h
  refine ⟨⟨hB, hA, hC, ?_, ?_, ?_, ?_⟩, ?_⟩
  · intro b hb a ha c hc; rw [add_comm b a]; exact hav a ha b hb c hc
  · rw [trioR_swap12]; exact h2
  · rw [trioR_swap12]; exact h1
  · rw [trioR_swap12, delta_swap]; exact h3
  · rintro ⟨d, hd, cB, cA, cC⟩
    rw [trioR_swap12] at cB cA cC
    exact hs ⟨d, hd, cA, cB, cC⟩

theorem bad_swap23 {A B C : Finset (ZMod p)} (h : Bad A B C) : Bad A C B := by
  obtain ⟨⟨hA, hB, hC, hav, h1, h2, h3⟩, hs⟩ := h
  refine ⟨⟨hA, hC, hB, ?_, ?_, ?_, ?_⟩, ?_⟩
  · intro a ha c hc b hb; rw [add_assoc, add_comm c b, ← add_assoc]; exact hav a ha b hb c hc
  · rw [trioR_swap23, delta_swap]; exact h1
  · rw [trioR_swap23]; exact h3
  · rw [trioR_swap23]; exact h2
  · rintro ⟨d, hd, cA, cC, cB⟩
    rw [trioR_swap23] at cB cA cC
    exact hs ⟨d, hd, cA, cB, cC⟩

theorem squares_swap12 (A B C : Finset (ZMod p)) : squares B A C = squares A B C := by
  unfold squares; ring

theorem squares_swap23 (A B C : Finset (ZMod p)) : squares A C B = squares A B C := by
  unfold squares; ring

theorem _root_.LowDensity.Extremal.swap12 {A B C : Finset (ZMod p)} (h : Extremal A B C) : Extremal B A C :=
  ⟨bad_swap12 h.bad, fun S U V hb => by rw [trioR_swap12]; exact h.least S U V hb,
    fun S U V hb he => by
      rw [squares_swap12 A B]; exact h.greatest S U V hb (by rw [he, trioR_swap12])⟩

theorem _root_.LowDensity.Extremal.swap23 {A B C : Finset (ZMod p)} (h : Extremal A B C) : Extremal A C B :=
  ⟨bad_swap23 h.bad, fun S U V hb => by rw [trioR_swap23]; exact h.least S U V hb,
    fun S U V hb he => by
      rw [squares_swap23 A B]; exact h.greatest S U V hb (by rw [he, trioR_swap23])⟩

end BridgePlan.Finite
