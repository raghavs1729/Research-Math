import P.Bridge.HalfB.Symm
import P.Bridge.HalfB.Facts

/-!
# Block `HalfB`: two equal sides contradict admissibility (input (I9), both corrections)

Every identification ending of Stages 4–5 (paper w8b-s4.tex, w8b-s5.tex: seam Step 3, tips, NOSHORT,
CONTAINED, HALFTURN) ends with two sides equal as sets of integers, `S i = S j`, of size `R = r + 3`, or of
size `R + 1` with the third side of size `R`. In a lift the corresponding sides of the extremal failure are
translates of each other, so the first correction (`δ = 1` for a side translate of another, `r ≥ 0`) resp.
the second correction (`δ = 1` for the third side when the other two are translates of size `r + 4`,
`r ≥ 2`) of admissibility is violated.
-/

open Finset

namespace BridgePlan.HalfB

open LowDensity

variable {p : ℕ} [Fact p.Prime]

/-- Admissibility of each side, with the other two in cyclic order. -/
theorem adm_side {A B C : Finset (ZMod p)} (h : Admissible A B C) (l : Fin 3) :
    ((side A B C l).card : ℤ) ≥ trioR A B C + 3 +
      delta (trioR A B C) (side A B C l) (side A B C (j3 l)) (side A B C (k3 l)) := by
  obtain ⟨-, -, -, -, h1, h2, h3⟩ := h
  fin_cases l
  · exact h1
  · simp only [side, j3, k3, Fin.isValue, Fin.mk_one, Fin.reduceAdd]
    rw [delta_swap]; exact h2
  · exact h3

/-- The sides of a lift have the sizes of the integer sets. -/
theorem card_side {A B C : Finset (ZMod p)} (c : HalfAI.LiftCfg p) (hl : c.IsLiftOf (side A B C))
    (i : Fin 3) : (side A B C i).card = (c.S i).card := by
  obtain ⟨d, hd, t, hX, -⟩ := hl
  rw [hX i]
  apply Finset.card_image_of_injOn
  intro a ha b hb he
  have ha' := c.sub i a ha
  have hb' := c.sub i b hb
  have : (a : ZMod p) = b := mul_left_cancel₀ hd (add_right_cancel he)
  exact eq_of_cast_eq ha'.1 (lt_of_le_of_lt ha'.2 (c.L_lt i)) hb'.1
    (lt_of_le_of_lt hb'.2 (c.L_lt i)) this

theorem trioR_lift {A B C : Finset (ZMod p)} (c : HalfAI.LiftCfg p) (hl : c.IsLiftOf (side A B C)) :
    trioR A B C = c.toConfig.r := by
  have h0 := card_side c hl 0
  have h1 := card_side c hl 1
  have h2 := card_side c hl 2
  simp only [side] at h0 h1 h2
  simp only [trioR, Config.r, Config.x, HalfAI.LiftCfg.toConfig, h0, h1, h2]
  ring

/-- Equal integer sides give translate sides. -/
theorem translate_of_eq {A B C : Finset (ZMod p)} (c : HalfAI.LiftCfg p)
    (hl : c.IsLiftOf (side A B C)) {i j : Fin 3} (heq : c.S i = c.S j) :
    IsTranslate (side A B C i) (side A B C j) := by
  obtain ⟨d, hd, t, hX, -⟩ := hl
  refine ⟨t i - t j, ?_⟩
  rw [hX i, hX j, heq, Finset.image_image]
  apply Finset.image_congr
  intro z _
  simp only [Function.comp]
  ring

/-- **Identification is impossible.** Two equal sides (as integer sets) of a lifted extremal failure,
of size `r + 3`, or of size `r + 4` with the third side of size `r + 3`, contradict (I9). -/
theorem ident_false {A B C : Finset (ZMod p)} (h : Extremal A B C) (hr : 2 ≤ trioR A B C)
    (c : HalfAI.LiftCfg p) (hl : c.IsLiftOf (side A B C)) {i j : Fin 3} (hij : i ≠ j)
    (heq : c.S i = c.S j)
    (hsz : ((c.S i).card : ℤ) = trioR A B C + 3 ∨
      (((c.S i).card : ℤ) = trioR A B C + 4 ∧
        ∀ l, l ≠ i → l ≠ j → ((c.S l).card : ℤ) = trioR A B C + 3)) : False := by
  have hT := translate_of_eq c hl heq
  have hT' := isTranslate_symm hT
  have hadm := h.bad.1
  have hc : ∀ l, ((side A B C l).card : ℤ) = (c.S l).card := fun l => by
    rw [card_side c hl l]
  have hj : ((c.S j).card : ℤ) = (c.S i).card := by rw [heq]
  rcases hsz with hs | ⟨hs, hl3⟩
  · -- first correction for side `i`
    have ha := adm_side hadm i
    have hd : delta (trioR A B C) (side A B C i) (side A B C (j3 i)) (side A B C (k3 i)) = 1 := by
      unfold delta
      split_ifs with H
      · rfl
      exfalso; apply H
      left
      refine ⟨by omega, ?_⟩
      fin_cases i <;> fin_cases j <;> simp_all [j3, k3]
    rw [hd, hc i] at ha
    omega
  · -- second correction for the third side
    obtain ⟨l, hli, hlj⟩ : ∃ l, l ≠ i ∧ l ≠ j := by
      fin_cases i <;> fin_cases j <;> simp at hij
      all_goals first
        | exact ⟨0, by decide, by decide⟩
        | exact ⟨1, by decide, by decide⟩
        | exact ⟨2, by decide, by decide⟩
    have ha := adm_side hadm l
    have hl' := hl3 l hli hlj
    have hd : delta (trioR A B C) (side A B C l) (side A B C (j3 l)) (side A B C (k3 l)) = 1 := by
      unfold delta
      split_ifs with H
      · rfl
      exfalso; apply H
      right
      refine ⟨hr, ?_⟩
      fin_cases i <;> fin_cases j <;> fin_cases l <;>
        simp_all [j3, k3]
    rw [hd, hc l] at ha
    omega

end BridgePlan.HalfB
