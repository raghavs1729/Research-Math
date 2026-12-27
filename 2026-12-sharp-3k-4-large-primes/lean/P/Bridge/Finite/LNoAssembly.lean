import P.Bridge.Finite.LNo1
import P.Bridge.Finite.LNo3r

/-!
# Lemma L, no neighbour: assembly of `NoNbHyp`

`l = m − 1`: step (i) (`NB.big`), then either `D'` misses one class `w` with no interior
duplication (step (iii), `N3.conclude`), or not (step (iv), `NoNbIVHyp`). `l = m − 2`: `NoNbLm2Hyp`.
-/

open Finset
open scoped Pointwise

namespace BridgePlan.Finite

/-- Step (iv) of the source (w4b l.1152–1229): `D'` full, or missing one class with an interior
duplication. -/
def NoNbIVHyp : Prop :=
  ∀ (l m a b p q : ℤ) (A B : Finset ℤ), NB l m a b p q A B →
    l - 1 ≤ ((resid (A + B) l).card : ℤ) →
    (((resid (A + B) l).card : ℤ) = l ∨
      ∃ w, 0 ≤ w ∧ w < l ∧ w ∉ resid (A + B) l ∧ betaR (A + B) l (resid B l) ≠ 0) →
    FewRuns A B m

/-- The case `l = m − 2` of the source (w4b l.1231–1270). -/
def NoNbLm2Hyp : Prop :=
  ∀ (l m a b p : ℤ) (A B : Finset ℤ), LD l m a b p A B → 1 ∉ B → m - 1 ∉ B → l = m - 2 →
    FewRuns A B m

/-- **`NoNbHyp`** from Kneser, the quotient lemma, `CritSplitHyp`, step (iv) and `l = m − 2`. -/
theorem noNb_of (hK : KneserRes) (hQL : QuotLemmaHyp) (hCS : CritSplitHyp) (hIV : NoNbIVHyp)
    (hL2 : NoNbLm2Hyp) : NoNbHyp := by
  intro l m a b p A B h h1B hm1B hnf
  rcases (show l = m - 1 ∨ l = m - 2 by have := h.hl1; have := h.hl2; omega) with hl | hl
  · obtain ⟨q, hq⟩ := h.toLQ
    have nb : NB l m a b p q A B := ⟨hq, h1B, hm1B, hl⟩
    have hbig := nb.big hK hQL
    have hlpos := nb.lpos
    have hDle : ((resid (A + B) l).card : ℤ) ≤ l := by
      have := card_le_card (show resid (A + B) l ⊆ Ico 0 l from fun z hz =>
        mem_Ico.2 (resid_bd (by omega) hz))
      rw [Int.card_Ico] at this; omega
    by_cases hfull : ((resid (A + B) l).card : ℤ) = l
    · exact absurd (hIV l m a b p q A B nb hbig (Or.inl hfull)) hnf
    · obtain ⟨w, hw⟩ : ((Ico 0 l) \ resid (A + B) l).Nonempty := by
        rw [nonempty_iff_ne_empty]
        intro he
        have := card_sdiff_add_card_inter (Ico 0 l) (resid (A + B) l)
        rw [he, card_empty, zero_add] at this
        have h2 := card_le_card (inter_subset_right (s₁ := Ico 0 l) (s₂ := resid (A + B) l))
        rw [Int.card_Ico] at this
        omega
      obtain ⟨hw1, hw2⟩ := mem_sdiff.1 hw
      obtain ⟨hw0, hwl⟩ := mem_Ico.1 hw1
      by_cases hβ : betaR (A + B) l (resid B l) = 0
      · exact (N3.conclude ⟨nb, hbig, hw0, hwl, hw2, hβ⟩ hCS hnf)
      · exact absurd (hIV l m a b p q A B nb hbig (Or.inr ⟨w, hw0, hwl, hw2, hβ⟩)) hnf
  · exact absurd (hL2 l m a b p A B h h1B hm1B hl) hnf

end BridgePlan.Finite
