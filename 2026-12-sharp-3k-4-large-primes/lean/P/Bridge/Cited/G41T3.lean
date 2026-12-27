import P.Bridge.Cited.G41Dual

/-!
# Grynkiewicz's Theorem 4.1: step T3 of the plan

`ns_of_e16`: if (16) holds for a non-extendible pair `(A, B)` with `|A + B| = |A| + |B|`, `A` generating and
not quasi-periodic and `d⊆(A + B, P) ≥ 3`, then `NS A`: the extended pair is critical with sum
`(A + B) ∪ {γ}` (non-extendibility), aperiodic (`DP3`), so Kemperman's theorem (`pair_structure`) applies;
a proper quasi-period makes `A ∪ {α}` quasi-periodic (or puts `A` in a coset), otherwise `A ∪ {α}` is a
progression with a generating difference.
-/

open Finset
open scoped Pointwise

namespace BridgePlan.Cited.G41

open Trio

set_option linter.unusedSectionVars false

variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]

theorem not_ape_univ (h2 : 2 ≤ Fintype.card G) : ¬ Ape (univ : Finset G) := by
  intro h
  obtain ⟨x, -, y, -, hxy⟩ := one_lt_card.1 (show 1 < (univ : Finset G).card by
    rw [card_univ]; omega)
  have hx := h x ((mem_addStab' univ_nonempty).2 fun _ _ => mem_univ _)
  have hy := h y ((mem_addStab' univ_nonempty).2 fun _ _ => mem_univ _)
  exact hxy (hx.trans hy.symm)

/-- `d⊆(S, P) ≥ 3` leaves at least three points outside `S`. -/
theorem card_compl_of_dp3 {S : Finset G} (h : DP3 S) (h2 : 2 ≤ Fintype.card G) : 3 ≤ Sᶜ.card := by
  by_contra hc
  apply not_ape_univ h2
  apply h univ (subset_univ _)
  rw [← compl_eq_univ_sdiff]; omega

/-- **Step T3**. -/
theorem ns_of_e16 {A B : Finset G} (hc : (A + B).card = A.card + B.card) (hnA : NonExt A B)
    (hnB : NonExt B A) (hgA : Gen A) (hqA : ¬ QP A) (hdp : DP3 (A + B)) (hA2 : 2 ≤ A.card)
    (hB2 : 2 ≤ B.card) (h16 : E16 A B) : NS A := by
  obtain ⟨α, β, e⟩ := h16
  have hS : A + B ⊆ insert α A + insert β B := add_subset_add (subset_insert _ _) (subset_insert _ _)
  have hG2 : 2 ≤ Fintype.card G := le_trans hA2 (card_le_univ A)
  have hC3 := card_compl_of_dp3 hdp hG2
  have hCc : (A + B)ᶜ.card = Fintype.card G - (A + B).card := card_compl _
  have hSle : (A + B).card ≤ Fintype.card G := card_le_univ _
  -- `α ∉ A`, `β ∉ B`
  have hαA : α ∉ A := by
    intro hα
    rw [insert_eq_of_mem hα] at e hS
    by_cases hβ : β ∈ B
    · rw [insert_eq_of_mem hβ] at e; omega
    · rw [card_insert_of_notMem hβ] at e
      have heq : A + insert β B = A + B := (eq_of_subset_of_card_le hS (by omega)).symm
      obtain ⟨a, ha, hab⟩ := hnB β hβ
      apply hab; rw [add_comm B A, ← heq, add_comm β a]
      exact add_mem_add ha (mem_insert_self _ _)
  have hβB : β ∉ B := by
    intro hβ
    rw [insert_eq_of_mem hβ] at e hS
    rw [card_insert_of_notMem hαA] at e
    have heq : insert α A + B = A + B := (eq_of_subset_of_card_le hS (by omega)).symm
    obtain ⟨b, hb, hab⟩ := hnA α hαA
    apply hab; rw [← heq]
    exact add_mem_add (mem_insert_self _ _) hb
  rw [card_insert_of_notMem hαA, card_insert_of_notMem hβB] at e
  set A' := insert α A; set B' := insert β B
  have hT : Ape (A' + B') := hdp _ hS (by rw [card_sdiff_of_subset hS]; omega)
  have hA'2 : 2 ≤ A'.card := le_trans hA2 (card_le_card (subset_insert _ _))
  have hB'2 : 2 ≤ B'.card := le_trans hB2 (card_le_card (subset_insert _ _))
  rcases pair_structure hA'2 hB'2 (by rw [card_insert_of_notMem hαA, card_insert_of_notMem hβB]; omega)
      (by omega) hT with ⟨H, hH0, hHt, hqA', -⟩ | ⟨N, i, φ, x, -, hφ, hI, -⟩
  · obtain ⟨w, hw⟩ := id hqA'
    by_cases hex : ∃ a ∈ A', a - w ∉ H
    · obtain ⟨a, ha, haw⟩ := hex
      exact ⟨α, Or.inl ⟨H, hH0, w, hw, a, ha, haw⟩⟩
    · push Not at hex
      exfalso; apply hHt
      rw [eq_top_iff, ← hgA]
      apply clo_le; intro a ha a' ha'
      have := H.sub_mem (hex a' (mem_insert_of_mem ha')) (hex a (mem_insert_of_mem ha))
      rwa [show a' - w - (a - w) = a' - a by abel] at this
  · exact ⟨α, Or.inr ⟨N, i, φ, x, hφ, hI⟩⟩

end BridgePlan.Cited.G41
