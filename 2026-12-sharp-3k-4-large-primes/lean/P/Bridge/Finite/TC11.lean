import P.Bridge.Finite.TC10

/-!
# THRESHOLD, `lem:th2u`, case (c): the reduction (w4.tex l.1581–1585)

If eq. (16) holds for `α, β` and `P` is not extendible, then `α, β ∉ P` and, with `A' = P ∪ {α}`,
`B' = P ∪ {β}`, `S = A' + B'`: `|S| = 2u + 1` and `A' + P = P + B' = S` (`TC.red16`).
-/

open Finset
open scoped Pointwise

namespace BridgePlan.Finite

set_option linter.unusedSectionVars false

namespace TC

variable {m a : ℤ} {A : Finset ℤ} (h : TC m a A)
include h

theorem D_sub_ins {x : ℤ} : resid (A + A) m ⊆ resid (insert x (resid A m) + resid A m) m := by
  rw [← h.sumD]
  exact image_subset_image (add_subset_add_right (subset_insert _ _))

theorem D_sub_ins' {x : ℤ} : resid (A + A) m ⊆ resid (resid A m + insert x (resid A m)) m := by
  rw [← h.sumD]
  exact image_subset_image (add_subset_add_left (subset_insert _ _))

set_option maxHeartbeats 800000 in
/-- The reduction of case (c). -/
theorem red16 (hD : ((resid (A + A) m).card : ℤ) = 2 * a - 2) {α β : ℤ}
    (h16 : ((resid (insert α (resid A m) + insert β (resid A m)) m).card : ℤ) + 1 =
      (insert α (resid A m)).card + (insert β (resid A m)).card)
    (hNE : ∀ x, 0 ≤ x → x < m → x ∉ resid A m →
      resid (insert x (resid A m) + resid A m) m ≠ resid (A + A) m) (hαb : 0 ≤ α ∧ α < m)
    (hβb : 0 ≤ β ∧ β < m) :
    α ∉ resid A m ∧ β ∉ resid A m ∧
      ((resid (insert α (resid A m) + insert β (resid A m)) m).card : ℤ) = 2 * a - 1 ∧
      resid (insert α (resid A m) + resid A m) m =
        resid (insert α (resid A m) + insert β (resid A m)) m ∧
      resid (resid A m + insert β (resid A m)) m =
        resid (insert α (resid A m) + insert β (resid A m)) m := by
  have hPc := h.Pcard
  set P := resid A m with hP
  have hcomm : ∀ X Y : Finset ℤ, resid (X + Y) m = resid (Y + X) m := fun X Y => by rw [add_comm]
  have hext : ∀ x, 0 ≤ x → x < m → x ∉ P →
      ((resid (insert x P + P) m).card : ℤ) ≤ 2 * a - 2 → False := by
    intro x h0 h1 hx hc
    apply hNE x h0 h1 hx
    symm; exact eq_of_subset_of_card_le h.D_sub_ins (by have := hD; omega)
  by_cases hαP : α ∈ P
  · exfalso
    rw [insert_eq_of_mem hαP] at h16
    by_cases hβP : β ∈ P
    · rw [insert_eq_of_mem hβP, h.sumD] at h16; omega
    · rw [card_insert_of_notMem hβP, hcomm P (insert β P)] at h16
      exact hext β hβb.1 hβb.2 hβP (by push_cast at h16; omega)
  by_cases hβP : β ∈ P
  · exfalso
    rw [insert_eq_of_mem hβP, card_insert_of_notMem hαP] at h16
    exact hext α hαb.1 hαb.2 hαP (by push_cast at h16; omega)
  rw [card_insert_of_notMem hαP, card_insert_of_notMem hβP] at h16
  have hS : ((resid (insert α P + insert β P) m).card : ℤ) = 2 * a - 1 := by push_cast at h16; omega
  refine ⟨hαP, hβP, hS, ?_, ?_⟩
  · have hsub : resid (insert α P + P) m ⊆ resid (insert α P + insert β P) m :=
      image_subset_image (add_subset_add_left (subset_insert _ _))
    apply eq_of_subset_of_card_le hsub
    have hne := hNE α hαb.1 hαb.2 hαP
    have hlt : (resid (A + A) m).card < (resid (insert α P + P) m).card :=
      card_lt_card (ssubset_of_subset_of_ne h.D_sub_ins (Ne.symm hne))
    have hlt' : ((resid (A + A) m).card : ℤ) < (resid (insert α P + P) m).card := by exact_mod_cast hlt
    have : ((resid (insert α P + P) m).card : ℤ) ≥ 2 * a - 1 := by omega
    have : ((resid (insert α P + insert β P) m).card : ℤ) ≤ (resid (insert α P + P) m).card := by
      omega
    exact_mod_cast this
  · have hsub : resid (P + insert β P) m ⊆ resid (insert α P + insert β P) m :=
      image_subset_image (add_subset_add_right (subset_insert _ _))
    apply eq_of_subset_of_card_le hsub
    have hne := hNE β hβb.1 hβb.2 hβP
    have hlt : (resid (A + A) m).card < (resid (P + insert β P) m).card := by
      rw [hcomm P (insert β P)]
      exact card_lt_card (ssubset_of_subset_of_ne h.D_sub_ins (Ne.symm hne))
    have hlt' : ((resid (A + A) m).card : ℤ) < (resid (P + insert β P) m).card := by exact_mod_cast hlt
    have : ((resid (P + insert β P) m).card : ℤ) ≥ 2 * a - 1 := by omega
    have : ((resid (insert α P + insert β P) m).card : ℤ) ≤ (resid (P + insert β P) m).card := by
      omega
    exact_mod_cast this

end TC

end BridgePlan.Finite
