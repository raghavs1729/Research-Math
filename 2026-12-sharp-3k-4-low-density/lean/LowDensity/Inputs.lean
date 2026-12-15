/-
The two published inputs, in the exact form the literature gives them, and the reduction of the
working hypothesis `Prop211` (used throughout the development) to them.

`Prop211` is stated for every admissible trio, including excess r = -1, where our `Admissible`
uses the conjecture's δ (which vanishes for r < 0) while Proposition 2.11 of arXiv:2402.15028v1
uses its own δ ("δ_X = 1 if X is a translate of one of the other two sets", no condition on r).
For r ≥ 0 `Admissible` assumes at least as much as the proposition; for r = -1 it may assume
less.  So the published statement is `Prop211Published` below (r ≥ 0 only), and the r = -1
instances of `Prop211` are supplied by `KnownSmallExcess` (Vosper's theorem), not by the proposition.
(Pointed out by an independent audit on 15 Dec 2026.)
-/
import LowDensity.Density

open Finset
open scoped Pointwise

namespace LowDensity

variable {p : ℕ} [Fact p.Prime]

/-- PUBLISHED INPUT 1.  D. J. Grynkiewicz, arXiv:2402.15028v1, Proposition 2.11, implication
(3) ⇒ (1), for trios of excess `r ≥ 0` satisfying the conjecture's size conditions (which for
`r ≥ 0` imply the proposition's). -/
def Prop211Published (p : ℕ) [Fact p.Prime] : Prop :=
  ∀ A B C : Finset (ZMod p), Admissible A B C → 0 ≤ trioR A B C →
    (∃ d : ZMod p, d ≠ 0 ∧ PairCover d B C) → Solved (trioR A B C) A B C

theorem solved_of_trioR_neg_aux (K : KnownSmallExcess p) {A B C : Finset (ZMod p)}
    (h : Admissible A B C) (hr : trioR A B C < 0) (hle : B.card ≤ A.card) :
    Solved (trioR A B C) A B C := by
  classical
  obtain ⟨hA, hB, hCne, hav, cA, cB, cC⟩ := h
  have hge := trioR_ge_neg_one hA hB hCne hav
  have hp := (Fact.out : p.Prime)
  have cd := ZMod.cauchy_davenport hp hA hB
  have hsub : C ⊆ negCompl A B := by
    intro c hc
    unfold negCompl
    rw [Finset.mem_image]
    refine ⟨-c, ?_, neg_neg c⟩
    rw [Finset.mem_compl]
    intro hx
    obtain ⟨a, ha, b, hb, e⟩ := Finset.mem_add.mp hx
    exact hav a ha b hb c hc (by linear_combination e)
  have hcn0 := card_negCompl A B
  have hApos := hA.card_pos
  have hCpos := hCne.card_pos
  have hC : C = negCompl A B := by
    apply Finset.eq_of_subset_of_card_le hsub
    unfold trioR at hr hge
    rcases min_le_iff.mp cd with h1 | h1 <;> omega
  have hcn := hcn0
  rw [← hC] at hcn
  have hcard : ((A + B).card : ℤ) = A.card + B.card + trioR A B C := by
    unfold trioR; linarith
  have hex : excess A B = trioR A B C := by unfold excess; rw [hcard]; ring
  have hyp : Hyp A B := by
    refine ⟨hA, hB, ?_, hle, ?_, ?_⟩
    · intro hu
      rw [hC] at hCne; unfold negCompl at hCne; rw [hu] at hCne; simp at hCne
    · rw [hex, ← hC, hcard]; linarith
    · rw [hex, ← hC]
      linarith
  have := K A B hyp (by rw [hex]; linarith)
  unfold Concl at this
  rw [hex, ← hC] at this
  exact this

/-- An admissible trio of negative excess is solved, by the known case `r = -1`. -/
theorem solved_of_trioR_neg (K : KnownSmallExcess p) {A B C : Finset (ZMod p)}
    (h : Admissible A B C) (hr : trioR A B C < 0) : Solved (trioR A B C) A B C := by
  by_cases hle : B.card ≤ A.card
  · exact solved_of_trioR_neg_aux K h hr hle
  · have hr' : trioR B A C = trioR A B C := by unfold trioR; ring
    obtain ⟨d, hd, hB, hA, hC⟩ := solved_of_trioR_neg_aux K h.swap (by rw [hr']; exact hr)
      (by omega)
    rw [hr'] at hB hA hC
    exact ⟨d, hd, hA, hB, hC⟩

/-- The working hypothesis follows from the two published inputs. -/
theorem prop211_of_published (P : Prop211Published p) (K : KnownSmallExcess p) : Prop211 p := by
  intro A B C hadm hcover
  by_cases h0 : 0 ≤ trioR A B C
  · exact P A B C hadm h0 hcover
  · exact solved_of_trioR_neg K hadm (not_le.mp h0)

end LowDensity

#print axioms LowDensity.prop211_of_published
