import P.Bridge.Cited.G41Tools

/-!
# Lemma 4.11 of the source, part 1: coset bookkeeping

For a subgroup `H` and `B`: `sng H B` (elements alone in their `H`-coset in `B`), `|sng + H| = |sng| |H|`,
`|B + H| = |sng| |H| + |(B ∖ sng) + H|`; for `x` and the punctured coset `A₁ = (x + H) ∖ {x}`:
`A₁ + B = (x + (B + H)) ∖ (x + sng)` when `|H| ≥ 3`… (in fact for `|H| ≥ 2`).
-/

open Finset
open scoped Pointwise

namespace BridgePlan.Cited.G41

open Trio
open scoped Classical

set_option linter.unusedSectionVars false

variable {G : Type} [AddCommGroup G] [Fintype G] [DecidableEq G]

/-- Elements of `B` alone in their `H`-coset. -/
noncomputable def sng (H : AddSubgroup G) (B : Finset G) : Finset G :=
  B.filter (fun b => ∀ b' ∈ B, b' - b ∈ H → b' = b)

theorem mem_sng {H : AddSubgroup G} {B : Finset G} {b : G} :
    b ∈ sng H B ↔ b ∈ B ∧ ∀ b' ∈ B, b' - b ∈ H → b' = b := mem_filter

theorem card_sng_add (H : AddSubgroup G) (B : Finset G) :
    (sng H B + fs H).card = (sng H B).card * (fs H).card := by
  rw [← card_product]
  have e : sng H B + fs H = (sng H B ×ˢ fs H).image (fun p => p.1 + p.2) := by
    ext z; simp only [mem_add, mem_image, mem_product, Prod.exists]; constructor
    · rintro ⟨b, hb, h, hh, rfl⟩; exact ⟨b, h, ⟨hb, hh⟩, rfl⟩
    · rintro ⟨b, h, ⟨hb, hh⟩, rfl⟩; exact ⟨b, hb, h, hh, rfl⟩
  rw [e]
  apply card_image_of_injOn
  rintro ⟨b, h⟩ hp ⟨b', h'⟩ hp' e
  simp only [coe_product, Set.mem_prod, mem_coe] at hp hp'
  simp only at e
  have hbb : b' = b := (mem_sng.1 hp.1).2 b' (mem_sng.1 hp'.1).1 (by
    have : b' - b = h - h' := by rw [sub_eq_sub_iff_add_eq_add, ← e]; abel
    rw [this]; exact H.sub_mem (mem_fs.1 hp.2) (mem_fs.1 hp'.2))
  subst hbb
  simp only [Prod.mk.injEq, true_and]; exact add_left_cancel e

theorem card_add_split (H : AddSubgroup G) (B : Finset G) :
    (B + fs H).card = (sng H B).card * (fs H).card + ((B \ sng H B) + fs H).card := by
  rw [← card_sng_add]
  have e : B + fs H = (sng H B + fs H) ∪ ((B \ sng H B) + fs H) := by
    rw [← union_add, union_sdiff_of_subset (show sng H B ⊆ B from filter_subset _ _)]
  have hd : Disjoint (sng H B + fs H) ((B \ sng H B) + fs H) := by
    rw [disjoint_left]; intro z hz hz'
    obtain ⟨b, hb, h, hh, rfl⟩ := mem_add.1 hz
    obtain ⟨b', hb', h', hh', e⟩ := mem_add.1 hz'
    obtain ⟨hb'B, hb'n⟩ := mem_sdiff.1 hb'
    have := (mem_sng.1 hb).2 b' hb'B (by
      have : b' - b = h - h' := by rw [sub_eq_sub_iff_add_eq_add, e]; abel
      rw [this]; exact H.sub_mem (mem_fs.1 hh) (mem_fs.1 hh'))
    exact hb'n (this ▸ hb)
  rw [e, card_union_of_disjoint hd]

theorem card_B_split (H : AddSubgroup G) (B : Finset G) :
    B.card = (sng H B).card + (B \ sng H B).card := by
  have := card_sdiff_add_card_eq_card (show sng H B ⊆ B from filter_subset _ _); omega

/-- The punctured coset `A₁ = (x + H) ∖ {x}`: `A₁ + B = (x + (B + H)) ∖ (x + sng)`. -/
theorem punct_add {H : AddSubgroup G} {x : G} {A1 B : Finset G}
    (hA1 : ∀ z, z ∈ A1 ↔ z - x ∈ H ∧ z ≠ x) :
    A1 + B = (x +ᵥ (B + fs H)) \ (x +ᵥ sng H B) := by
  ext z; simp only [mem_sdiff, mem_vadd_finset, vadd_eq_add]; constructor
  · intro hz
    obtain ⟨a, ha, b, hb, rfl⟩ := mem_add.1 hz
    obtain ⟨hax, hane⟩ := (hA1 a).1 ha
    refine ⟨⟨b + (a - x), mem_add.2 ⟨b, hb, a - x, mem_fs.2 hax, rfl⟩, by abel⟩, ?_⟩
    rintro ⟨b', hb', e⟩
    have hbb : b = b' := (mem_sng.1 hb').2 b hb (by
      have : b - b' = x - a := by rw [sub_eq_sub_iff_add_eq_add, add_comm b, ← e]
      rw [this]; have := H.neg_mem hax; rwa [neg_sub] at this)
    subst hbb
    exact hane (add_right_cancel e).symm
  · rintro ⟨⟨w, hw, rfl⟩, hn⟩
    obtain ⟨b, hb, h, hh, rfl⟩ := mem_add.1 hw
    by_cases hh0 : h = 0
    · subst hh0
      have hbs : b ∉ sng H B := fun hbs => hn ⟨b, hbs, by abel⟩
      have : ¬ ∀ b' ∈ B, b' - b ∈ H → b' = b := fun h' => hbs (mem_sng.2 ⟨hb, h'⟩)
      push Not at this
      obtain ⟨b', hb', hbb', hne⟩ := this
      refine mem_add.2 ⟨x + b - b', (hA1 _).2 ⟨?_, ?_⟩, b', hb', by abel⟩
      · rw [show x + b - b' - x = -(b' - b) by abel]; exact H.neg_mem hbb'
      · intro e; apply hne
        have : x + b - b' - x = 0 := by rw [e, sub_self]
        rw [show x + b - b' - x = b - b' by abel, sub_eq_zero] at this; exact this.symm
    · exact mem_add.2 ⟨x + h, (hA1 _).2 ⟨by simpa using mem_fs.1 hh, by simpa using hh0⟩, b, hb,
        by abel⟩

theorem card_punct_add {H : AddSubgroup G} {x : G} {A1 B : Finset G}
    (hA1 : ∀ z, z ∈ A1 ↔ z - x ∈ H ∧ z ≠ x) :
    (A1 + B).card + (sng H B).card = (B + fs H).card := by
  rw [punct_add hA1, card_sdiff_of_subset, card_vadd_finset, card_vadd_finset]
  · have : (sng H B).card ≤ (B + fs H).card :=
      card_le_card (fun b hb => subset_add_fs H B (mem_sng.1 hb).1)
    omega
  · intro z hz
    obtain ⟨b, hb, rfl⟩ := mem_vadd_finset.1 hz
    exact vadd_mem_vadd_finset (subset_add_fs H B (mem_sng.1 hb).1)

end BridgePlan.Cited.G41
