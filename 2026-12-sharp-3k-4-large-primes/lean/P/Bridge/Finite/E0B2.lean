import P.Bridge.Finite.E0B1

/-!
# Prop E0 (b): assembly from the odd case (w4b l.826–846)

`E0OddHyp`: the case `m = 2a + 1` of part (b) (few runs). `propE0b_of`: the integer consequence gives
`m ≤ 2w = 2a + 2`; at `m = 2w` few runs of `W` give few runs of `A` or `B` (`fromW`); `m ≤ 2a` is the
conclusion; `m = 2a + 1` is `E0OddHyp`.
-/

open Finset
open scoped Pointwise

namespace BridgePlan.Finite

set_option linter.unusedSectionVars false

/-- The odd case `m = 2a + 1` of Prop E0 (b). -/
def E0OddHyp : Prop :=
  ∀ (m a b c : ℤ) (A B : Finset ℤ), 13 ≤ a → InIcc A m → InIcc B m →
    0 ∈ A → 0 ∈ B → m ∈ A → m ∈ B →
    (A.card : ℤ) = a → (B.card : ℤ) = b → a ≤ b → b ≤ a + 1 → b ≤ c →
    ((A + B).card : ℤ) = 2 * a + b - 1 → 2 * a + b + c - 2 ≤ 2 * m →
    (A ∪ B).gcd id = 1 → A ≠ B → Rigid A B →
    ((resid (A + B) m).card : ℤ) = a + b - 2 → ((A ∪ B).card : ℤ) = a + 1 →
    (∀ s, 1 ≤ s → s ≤ m - 1 → s ∉ A ∪ B → ¬ (s ∈ A + B ∧ s + m ∈ A + B)) →
    m = 2 * a + 1 → FewRuns A B m

/-- Runs in a step beyond the diameter: every point starts a run. -/
theorem zruns_big {W : Finset ℤ} {m d : ℤ} (hW : InIcc W m) (hd : m < d) : zruns W d = W.card := by
  unfold zruns
  congr 1
  apply filter_true_of_mem
  intro x hx hx'
  have := hW x hx; have := hW _ hx'; omega

theorem propE0b_of (hIC : IntConsHyp) (h3k4 : Int3k4Hyp) (hodd : E0OddHyp) : PropE0b := by
  intro m a b c A B ha hA hB h0A h0B hmA hmB hcA hcB hab hb1 hbc hT hm2 hgcd hAB hR hD hWc hnd
  have hAW : A ⊆ (A ∪ B) := subset_union_left
  have hBW : B ⊆ (A ∪ B) := subset_union_right
  have hWA : (((A ∪ B) \ A).card : ℤ) = 1 := by
    have := card_sdiff_add_card_eq_card hAW; push_cast at *; omega
  have hWB : (((A ∪ B) \ B).card : ℤ) = a + 1 - b := by
    have := card_sdiff_add_card_eq_card hBW; push_cast at *; omega
  have h2W := twoW_card (A := A) (B := B) (by omega) (by omega)
  have hWb : InIcc (A ∪ B) m := fun x hx => by
    rcases mem_union.1 hx with hx | hx; exact hA x hx; exact hB x hx
  obtain ⟨hm2w, heq⟩ := hIC (A ∪ B) m (by omega) hWb (mem_union_left _ h0A) (mem_union_left _ hmA) hgcd
    (by omega) (fun f hf => freiman_W h0A h0B hR f hf)
  rcases (show m ≤ 2 * a ∨ m = 2 * a + 1 ∨ m = 2 * a + 2 by omega) with h' | h' | h'
  · exact Or.inr h'
  · exact Or.inl ⟨hodd m a b c A B ha hA hB h0A h0B hmA hmB hcA hcB hab hb1 hbc hT hm2 hgcd hAB hR
      hD hWc hnd h', by omega⟩
  · obtain ⟨d, hd1, hdr⟩ := heq (by omega)
    have hdm : d ≤ m := by
      by_contra hc'; push Not at hc'
      rw [zruns_big hWb hc'] at hdr; omega
    exact Or.inl ⟨fromW h3k4 hA hB h0A h0B hmA hcA hcB hab hb1 hT (by omega) hgcd hWc hd1 hdm hdr,
      by omega⟩

end BridgePlan.Finite
