import P.Bridge.Cited.G41Case3
import P.Bridge.Cited.G41Blocks

/-!
# Case 3 of the e-transform step in the form `Case3Stmt`

`case3s : Case3Stmt`, from `case3` (`G41Case3.lean`): the hypotheses translate
(`|(e + B) ∩ A| = |{b ∈ B : e + b ∈ A}|`; `|N₁ᵃ(B, A)| ≤ 1` gives `|A + B| ≤ |(A ∖ a) + B| + 1`).
-/

open Finset
open scoped Pointwise

namespace BridgePlan.Cited.G41

set_option linter.unusedSectionVars false

variable {G : Type} [AddCommGroup G] [Fintype G] [DecidableEq G]

theorem card_eB (e : G) (A B : Finset G) : (eB e A B).card = (B.filter (fun b => e + b ∈ A)).card := by
  unfold eB
  refine (card_bij (fun b _ => e + b) (fun b hb => ?_) (fun b _ b' _ h => add_left_cancel h) ?_).symm
  · obtain ⟨hb, hbA⟩ := mem_filter.1 hb
    exact mem_inter.2 ⟨mem_vadd_finset.2 ⟨b, hb, rfl⟩, hbA⟩
  · intro z hz
    obtain ⟨h1, h2⟩ := mem_inter.1 hz
    obtain ⟨b, hb, rfl⟩ := mem_vadd_finset.1 h1
    exact ⟨b, mem_filter.2 ⟨hb, h2⟩, rfl⟩

theorem rem_of_nu {A B : Finset G} {a : G} (ha : a ∈ A) (h : NU A B a ≤ 1) :
    (A + B).card ≤ ((A.erase a) + B).card + 1 := by
  set U := B.filter (fun b => ∀ a' ∈ A, ∀ b' ∈ B, a' + b' = a + b → a' = a)
  have hsub : A + B ⊆ ((A.erase a) + B) ∪ U.image (a + ·) := by
    intro z hz
    obtain ⟨x, hx, b, hb, rfl⟩ := mem_add.1 hz
    by_cases hxa : x = a
    · subst hxa
      by_cases hbU : b ∈ U
      · exact mem_union_right _ (mem_image.2 ⟨b, hbU, rfl⟩)
      · have : ¬ ∀ a' ∈ A, ∀ b' ∈ B, a' + b' = x + b → a' = x := fun h' => hbU (mem_filter.2 ⟨hb, h'⟩)
        push Not at this
        obtain ⟨a', ha', b', hb', e, hne⟩ := this
        exact mem_union_left _ (mem_add.2 ⟨a', mem_erase.2 ⟨hne, ha'⟩, b', hb', e⟩)
    · exact mem_union_left _ (add_mem_add (mem_erase.2 ⟨hxa, hx⟩) hb)
  have := card_le_card hsub
  have h2 := card_union_le ((A.erase a) + B) (U.image (a + ·))
  have h3 : (U.image (a + ·)).card ≤ 1 := le_trans card_image_le h
  omega

/-- **Case 3** in the form of `Case3Stmt`. -/
theorem case3s : Case3Stmt := by
  intro G _ _ _ A B hcore hB4 hBA hC4 hqA' hqS hNU hmax
  obtain ⟨hc, hap, -, -, -, hqA, -⟩ := hcore
  exact (case3 hB4 hc (fun e he => by
      rw [← card_eB]
      apply hmax
      rw [card_eB]
      by_contra hle; push Not at hle
      apply he; intro b hb
      have : B.filter (fun b => e + b ∈ A) = B :=
        eq_of_subset_of_card_le (filter_subset _ _) hle
      rw [← this] at hb; exact (mem_filter.1 hb).2)
    hap hqA hqA' hqS (fun α hα => rem_of_nu hα (hNU α hα))).elim

end BridgePlan.Cited.G41
