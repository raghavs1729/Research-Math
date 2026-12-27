/-
Unconditional statements for negative excess: by Cauchy–Davenport the excess is at least `-1`,
and the case `r = -1` of Conjecture 1.2 is Vosper's theorem.
-/
import LowDensity.Vosper

open Finset
open scoped Pointwise

namespace LowDensityLib

variable {p : ℕ} [Fact p.Prime]

/-- Conjecture 1.2 for excess r = -1 (Vosper's theorem). -/
theorem concl_of_excess_neg (A B : Finset (ZMod p)) (h : Hyp A B) (hr : excess A B < 0) :
    Concl A B := by
  classical
  obtain ⟨hA, hB, hne, hle, h1, h2⟩ := h
  have hp := (Fact.out : p.Prime)
  have cd := ZMod.cauchy_davenport hp hA hB
  have hltp : (A + B).card < p := by
    have h1 := card_le_prime (A + B)
    have h2 : (A + B).card ≠ p := fun h =>
      hne ((Finset.card_eq_iff_eq_univ _).mp (by rw [h, ZMod.card]))
    omega
  have hApos := hA.card_pos
  have hBpos := hB.card_pos
  have hge : (A + B).card + 1 ≥ A.card + B.card := by
    rcases min_le_iff.mp cd with h | h <;> omega
  have hdB := delta_nonneg (excess A B) B A (negCompl A B)
  have hdC := delta_nonneg (excess A B) (negCompl A B) A B
  have hex : excess A B = ((A + B).card : ℤ) - A.card - B.card := rfl
  have hr1 : excess A B = -1 := by omega
  rw [hr1] at h1 h2 hdB hdC
  have hcard : (A + B).card + 1 = A.card + B.card := by omega
  obtain ⟨d, hd, ⟨a0, ha0⟩, ⟨b0, hb0⟩⟩ := vosper A B (by omega) (by omega) hcard (by omega)
  have hAeq : A = apSet a0 d A.card := ha0
  have hBeq : B = apSet b0 d B.card := hb0
  have hsum : A + B = apSet (a0 + b0) d (A.card + B.card - 1) := by
    rw [← apSet_add_apSet a0 b0 d (by omega) (by omega), ← hAeq, ← hBeq]
  have hC : negCompl A B = -(apSet (a0 + b0 + ((A.card + B.card - 1 : ℕ) : ZMod p) * d) d
      (p - (A.card + B.card - 1))) := by
    unfold negCompl
    rw [hsum, apSet_compl hd (by omega), Finset.image_neg_eq_neg]
  rw [neg_apSet _ _ (by omega)] at hC
  have hCcard := card_negCompl A B
  unfold Concl
  rw [hr1]
  refine ⟨d, hd, ⟨a0, A.card, by omega, hAeq.subset⟩, ⟨b0, B.card, by omega, hBeq.subset⟩,
    ⟨_, p - (A.card + B.card - 1), by omega, hC.subset⟩⟩

/-- Auxiliary form of `solved_of_trioR_neg'`, assuming `|B| ≤ |A|`. -/
theorem solved_of_trioR_neg_aux' {A B C : Finset (ZMod p)}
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
  have := concl_of_excess_neg A B hyp (by rw [hex]; exact hr)
  unfold Concl at this
  rw [hex, ← hC] at this
  exact this

/-- An admissible trio of negative excess is solved, by Vosper's theorem. -/
theorem solved_of_trioR_neg' {A B C : Finset (ZMod p)}
    (h : Admissible A B C) (hr : trioR A B C < 0) : Solved (trioR A B C) A B C := by
  by_cases hle : B.card ≤ A.card
  · exact solved_of_trioR_neg_aux' h hr hle
  · have hr' : trioR B A C = trioR A B C := by unfold trioR; ring
    obtain ⟨d, hd, hB, hA, hC⟩ := solved_of_trioR_neg_aux' h.swap (by rw [hr']; exact hr)
      (by omega)
    rw [hr'] at hB hA hC
    exact ⟨d, hd, hA, hB, hC⟩

/-- An admissible trio that is not solved has excess at least 0. -/
theorem Bad.zero_le_trioR {A B C : Finset (ZMod p)} (h : Bad A B C) : 0 ≤ trioR A B C := by
  by_contra hc
  exact h.2 (solved_of_trioR_neg' h.1 (not_le.mp hc))

/-- The working hypothesis `Prop211` (all excesses) follows from its published form (r ≥ 0)
alone. -/
theorem prop211_of_published' (P : Prop211Published p) : Prop211 p := by
  intro A B C hadm hcover
  by_cases h0 : 0 ≤ trioR A B C
  · exact P A B C hadm h0 hcover
  · exact solved_of_trioR_neg' hadm (not_le.mp h0)

end LowDensityLib

#print axioms LowDensityLib.concl_of_excess_neg
#print axioms LowDensityLib.solved_of_trioR_neg'
#print axioms LowDensityLib.Bad.zero_le_trioR
#print axioms LowDensityLib.prop211_of_published'
