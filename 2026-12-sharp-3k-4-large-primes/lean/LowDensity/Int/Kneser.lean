/-
Copyright (c) 2023 Mantas Bakšys, Yaël Dillies. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mantas Bakšys, Yaël Dillies

Vendored copy of Kneser's addition theorem.

Source: the public repository `MiscYD` (YaelDillies/MiscYD, Apache-2.0), files
`MiscYD/AddCombi/Kneser/MulStabLib.lean` and `MiscYD/AddCombi/Kneser/Kneser.lean`, concatenated
verbatim into one file.  The only changes are: the `module` / `public import` / `public section`
header lines are replaced by ordinary imports, and the second file's import of the first is dropped.
No statement or proof has been modified.

Main declarations (all in the namespace `Finset`):
* `Finset.addStabLib s`: the stabilizer of a nonempty finset, as a finset;
* `Finset.add_kneserLib`: `#(s + (s + t).addStabLib) + #(t + (s + t).addStabLib) ≤ #(s + t) + #(s + t).addStabLib`.
-/
import Mathlib.Algebra.Pointwise.Stabilizer
import Mathlib.GroupTheory.Coset.Card
import Mathlib.GroupTheory.GroupAction.Blocks
import Mathlib.GroupTheory.GroupAction.Quotient
import Mathlib.Algebra.Ring.Divisibility.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith

/-!
# Stabilizer of a finset

This file defines the stabilizer of a finset of a group as a finset.

## Main declarations

* `Finset.mulStabLib`: The stabilizer of a **nonempty** finset as a finset.
-/


open Function MulAction
open scoped Pointwise

namespace Finset
variable {ι α : Type*}

local notation s " +ₛ " N => Finset.image ((↑) : α → α ⧸ N) s
local notation s " +ˢ " N => Set.image ((↑) : α → α ⧸ N) s

section Group
variable [Group α] [DecidableEq α] {s t : Finset α} {a : α}

@[to_additive]
instance (s : Finset α) : DecidablePred (· ∈ stabilizer α (s : Set α)) :=
  fun a ↦ decidable_of_iff (a ∈ stabilizer α s) (by simp)

/-- The stabilizer of `s` as a finset. As an exception, this sends `∅` to `∅`. -/
@[to_additive /-- The stabilizer of `s` as a finset. As an exception, this sends `∅` to `∅`. -/]
def mulStabLib (s : Finset α) : Finset α := {a ∈ s / s | a • s = s}

@[to_additive (attr := simp)]
lemma mem_mulStabLib (hs : s.Nonempty) : a ∈ s.mulStabLib ↔ a • s = s := by
  rw [mulStabLib, mem_filter, mem_div, and_iff_right_of_imp]
  obtain ⟨b, hb⟩ := hs
  exact fun h ↦ ⟨_, by rw [← h]; exact smul_mem_smul_finset hb, _, hb, mul_div_cancel_right _ _⟩

@[to_additive]
lemma mulStabLib_subset_div : s.mulStabLib ⊆ s / s := filter_subset _ _

@[to_additive]
lemma mulStabLib_subset_div_right (ha : a ∈ s) : s.mulStabLib ⊆ s / {a} := by
  refine fun b hb ↦ mem_div.2 ⟨_, ?_, _, mem_singleton_self _, mul_div_cancel_right _ _⟩
  rw [mem_mulStabLib ⟨a, ha⟩] at hb
  rw [← hb]
  exact smul_mem_smul_finset ha

@[to_additive (attr := simp)]
lemma coe_mulStabLib (hs : s.Nonempty) : (s.mulStabLib : Set α) = stabilizer α (s : Set α) := by
  ext; simp [mem_mulStabLib hs]

@[to_additive]
lemma mem_mulStabLib_iff_subset_smul_finset (hs : s.Nonempty) : a ∈ s.mulStabLib ↔ s ⊆ a • s := by
  rw [← mem_coe, coe_mulStabLib hs, SetLike.mem_coe, stabilizer_coe_finset,
    mem_stabilizer_finset_iff_subset_smul_finset]

@[to_additive]
lemma mem_mulStabLib_iff_smul_finset_subset (hs : s.Nonempty) : a ∈ s.mulStabLib ↔ a • s ⊆ s := by
  rw [← mem_coe, coe_mulStabLib hs, SetLike.mem_coe, stabilizer_coe_finset,
    mem_stabilizer_finset_iff_smul_finset_subset]

@[to_additive]
lemma mem_mulStabLib' (hs : s.Nonempty) : a ∈ s.mulStabLib ↔ ∀ ⦃b⦄, b ∈ s → a • b ∈ s := by
  rw [← mem_coe, coe_mulStabLib hs, SetLike.mem_coe, stabilizer_coe_finset, mem_stabilizer_finset']

@[to_additive (attr := simp)]
lemma mulStabLib_empty : mulStabLib (∅ : Finset α) = ∅ := by simp [mulStabLib]

@[to_additive (attr := simp)]
lemma mulStabLib_singleton (a : α) : mulStabLib ({a} : Finset α) = 1 := by
  simp [mulStabLib, singleton_one, filter_true_of_mem]

@[to_additive]
lemma Nonempty.of_mulStabLib : s.mulStabLib.Nonempty → s.Nonempty := by
  simp_rw [nonempty_iff_ne_empty, not_imp_not]; rintro rfl; exact mulStabLib_empty

@[to_additive (attr := simp)]
lemma one_mem_mulStabLib : (1 : α) ∈ s.mulStabLib ↔ s.Nonempty :=
  ⟨fun h ↦ Nonempty.of_mulStabLib ⟨_, h⟩, fun h ↦ (mem_mulStabLib h).2 <| one_smul _ _⟩

@[to_additive] protected alias ⟨_, Nonempty.one_mem_mulStabLib⟩ := one_mem_mulStabLib

@[to_additive]
lemma Nonempty.mulStabLib (h : s.Nonempty) : s.mulStabLib.Nonempty := ⟨_, h.one_mem_mulStabLib⟩

@[to_additive (attr := simp)]
lemma mulStabLib_nonempty : s.mulStabLib.Nonempty ↔ s.Nonempty := ⟨Nonempty.of_mulStabLib, Nonempty.mulStabLib⟩

@[to_additive (attr := simp)]
lemma card_mulStabLib_eq_one : #s.mulStabLib = 1 ↔ s.mulStabLib = 1 := by
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [h, card_one]⟩
  obtain ⟨a, ha⟩ := card_eq_one.1 h
  rw [ha]
  rw [eq_singleton_iff_nonempty_unique_mem, mulStabLib_nonempty, ← one_mem_mulStabLib] at ha
  rw [← ha.2 _ ha.1, singleton_one]

@[to_additive]
lemma Nonempty.mulStabLib_nontrivial (h : s.Nonempty) : s.mulStabLib.Nontrivial ↔ s.mulStabLib ≠ 1 :=
  nontrivial_iff_ne_singleton h.one_mem_mulStabLib

@[to_additive]
lemma subset_mulStabLib_mul_left (ht : t.Nonempty) : s.mulStabLib ⊆ (s * t).mulStabLib := by
  obtain rfl | hs := s.eq_empty_or_nonempty
  · simp
  simp_rw [subset_iff, mem_mulStabLib hs, mem_mulStabLib (hs.mul ht)]
  rintro a h
  rw [← smul_mul_assoc, h]

@[to_additive (attr := simp)]
lemma mulStabLib_mul (s : Finset α) : s.mulStabLib * s = s := by
  obtain rfl | hs := s.eq_empty_or_nonempty
  · exact mul_empty _
  · simp only [← coe_inj, hs, coe_mul, coe_mulStabLib, stabilizer_mul_self]

@[to_additive]
lemma mul_subset_right_iff (ht : t.Nonempty) : s * t ⊆ t ↔ s ⊆ t.mulStabLib := by
  simp_rw [← smul_eq_mul, ← biUnion_smul_finset, biUnion_subset,
    ← mem_mulStabLib_iff_smul_finset_subset ht, subset_iff]

@[to_additive]
lemma mul_subset_right : s ⊆ t.mulStabLib → s * t ⊆ t := by
  obtain rfl | ht := t.eq_empty_or_nonempty
  · simp
  · exact (mul_subset_right_iff ht).2

@[to_additive]
lemma smul_mulStabLib (ha : a ∈ s.mulStabLib) : a • s.mulStabLib = s.mulStabLib := by
  obtain rfl | hs := s.eq_empty_or_nonempty
  · simp
  rw [← mem_coe, coe_mulStabLib hs, SetLike.mem_coe] at ha
  rw [← coe_inj, coe_smul_finset, coe_mulStabLib hs, smul_coe_set ha]

@[to_additive (attr := simp)]
lemma mulStabLib_mul_mulStabLib (s : Finset α) : s.mulStabLib * s.mulStabLib = s.mulStabLib := by
  obtain rfl | hs := s.eq_empty_or_nonempty
  · simp
  · simp_rw [← smul_eq_mul, ← biUnion_smul_finset, biUnion_congr rfl fun _ ↦ smul_mulStabLib,
      ← sup_eq_biUnion, sup_const hs.mulStabLib]

@[to_additive]
lemma inter_mulStabLib_subset_mulStabLib_union : s.mulStabLib ∩ t.mulStabLib ⊆ (s ∪ t).mulStabLib := by
  obtain rfl | hs := s.eq_empty_or_nonempty
  · simp
  obtain rfl | ht := t.eq_empty_or_nonempty
  · simp
  intro x hx
  rw [mem_mulStabLib (hs.mono subset_union_left), smul_finset_union,
    (mem_mulStabLib hs).mp (mem_of_mem_inter_left hx),
    (mem_mulStabLib ht).mp (mem_of_mem_inter_right hx)]

end Group

variable [CommGroup α] [DecidableEq α] {s t : Finset α} {a : α}

@[to_additive]
lemma mulStabLib_subset_div_left (ha : a ∈ s) : s.mulStabLib ⊆ {a} / s := by
  refine fun b hb ↦ mem_div.2 ⟨_, mem_singleton_self _, _, ?_, div_div_cancel _ _⟩
  rw [mem_mulStabLib ⟨a, ha⟩] at hb
  rwa [← hb, ← inv_smul_mem_iff, smul_eq_mul, inv_mul_eq_div] at ha

@[to_additive]
lemma subset_mulStabLib_mul_right (hs : s.Nonempty) : t.mulStabLib ⊆ (s * t).mulStabLib := by
  rw [mul_comm]; exact subset_mulStabLib_mul_left hs

@[to_additive (attr := simp)]
lemma mul_mulStabLib (s : Finset α) : s * s.mulStabLib = s := by rw [mul_comm]; exact mulStabLib_mul _

@[to_additive (attr := simp)]
lemma mul_mulStabLib_mul_mul_mul_mulStabLib_mul :
    s * (s * t).mulStabLib * (t * (s * t).mulStabLib) = s * t := by
  rw [mul_mul_mul_comm, mulStabLib_mul_mulStabLib, mul_mulStabLib]

@[to_additive]
lemma smul_finset_mulStabLib_subset (ha : a ∈ s) : a • s.mulStabLib ⊆ s :=
  (smul_finset_subset_smul ha).trans s.mul_mulStabLib.subset

@[to_additive]
lemma mul_subset_left_iff (hs : s.Nonempty) : s * t ⊆ s ↔ t ⊆ s.mulStabLib := by
  rw [mul_comm, mul_subset_right_iff hs]

@[to_additive]
lemma mul_subset_left : t ⊆ s.mulStabLib → s * t ⊆ s := by rw [mul_comm]; exact mul_subset_right

@[to_additive (attr := simp)]
lemma mulStabLib_idem (s : Finset α) : s.mulStabLib.mulStabLib = s.mulStabLib := by
  obtain rfl | hs := s.eq_empty_or_nonempty
  · simp
  rw [← coe_inj, coe_mulStabLib hs, coe_mulStabLib hs.mulStabLib, coe_mulStabLib hs]
  simp

@[to_additive (attr := simp)]
lemma mulStabLib_smul (a : α) (s : Finset α) : (a • s).mulStabLib = s.mulStabLib := by
  obtain rfl | hs := s.eq_empty_or_nonempty
  · simp
  · rw [← coe_inj, coe_mulStabLib hs, coe_mulStabLib hs.smul_finset, stabilizer_coe_finset,
    stabilizer_coe_finset, stabilizer_smul_eq_right]

@[to_additive]
lemma mulStabLib_image_coe_quotient (hs : s.Nonempty) :
    (s.image (↑) : Finset (α ⧸ stabilizer α (s : Set α))).mulStabLib = 1 := by
  simp_rw [← coe_inj, coe_mulStabLib (hs.image _), coe_image, coe_one]
  rw [stabilizer_image_coe_quotient, Subgroup.coe_bot, Set.singleton_one]

@[to_additive]
lemma preimage_image_quotientMk_stabilizer_eq_mul_mulStabLib (ht : t.Nonempty) (s : Finset α) :
    QuotientGroup.mk ⁻¹' (s +ˢ stabilizer α (t : Set α)) = s * t.mulStabLib := by
  rw [QuotientGroup.preimage_image_mk_eq_mul, coe_mulStabLib ht, stabilizer_coe_finset]

omit [DecidableEq α] in
@[to_additive]
lemma preimage_image_quotientMk_mulStabLibilizer (s : Finset α) :
    QuotientGroup.mk ⁻¹' (s +ˢ stabilizer α (s : Set α)) = s := by
  classical
  obtain rfl | hs := s.eq_empty_or_nonempty
  · simp
  · rw [preimage_image_quotientMk_stabilizer_eq_mul_mulStabLib hs s, ← coe_mul, mul_mulStabLib]

@[to_additive]
lemma pairwiseDisjoint_smul_finset_mulStabLib (s : Finset α) :
    (Set.range fun a : α ↦ a • s.mulStabLib).PairwiseDisjoint id := by
  obtain rfl | hs := s.eq_empty_or_nonempty
  · simp
  rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩
  simp only [onFun, id_eq]
  simp_rw [← disjoint_coe, ← coe_injective.ne_iff, coe_smul_finset, coe_mulStabLib hs]
  exact fun h ↦ isBlock_subgroup h

@[to_additive]
lemma disjoint_smul_finset_mulStabLib_mul_mulStabLib :
    ¬a • s.mulStabLib ⊆ t * s.mulStabLib → Disjoint (a • s.mulStabLib) (t * s.mulStabLib) := by
  simp_rw [@not_imp_comm (_ ≤ _), ← smul_eq_mul, ← biUnion_smul_finset, disjoint_biUnion_right,
    Classical.not_forall]
  rintro ⟨b, hb, h⟩
  rw [s.pairwiseDisjoint_smul_finset_mulStabLib.eq (Set.mem_range_self _) (Set.mem_range_self _) h]
  exact subset_biUnion_of_mem (· • mulStabLib s) hb

@[to_additive]
lemma card_mulStabLib_dvd_card_mul_mulStabLib (s t : Finset α) : #t.mulStabLib ∣ #(s * t.mulStabLib) :=
  card_dvd_card_smul_right <|
    t.pairwiseDisjoint_smul_finset_mulStabLib.subset <| Set.image_subset_range _ _

@[to_additive]
lemma card_mulStabLib_dvd_card (s : Finset α) : #s.mulStabLib ∣ #s := by
  simpa only [mul_mulStabLib] using s.card_mulStabLib_dvd_card_mul_mulStabLib s

@[to_additive]
lemma card_mulStabLib_le_card : #s.mulStabLib ≤ #s := by
  obtain rfl | hs := s.eq_empty_or_nonempty
  · rfl
  · exact Nat.le_of_dvd hs.card_pos s.card_mulStabLib_dvd_card

/-- A fintype instance for the stabilizer of a nonempty finset `s` in terms of `s.mulStabLib`. -/
@[to_additive (attr := implicit_reducible)
/-- A fintype instance for the stabilizer of a nonempty finset `s` in terms of `s.addStabLib`. -/]
private def fintypeStabilizerOfMulStabLib (hs : s.Nonempty) : Fintype (stabilizer α s) where
  elems := s.mulStabLib.attach.map
    ⟨Subtype.map id fun _ ↦ (mem_mulStabLib hs).1, Subtype.map_injective _ injective_id⟩
  complete a := mem_map.2
    ⟨⟨_, (mem_mulStabLib hs).2 a.2⟩, mem_attach _ ⟨_, (mem_mulStabLib hs).2 a.2⟩, Subtype.ext rfl⟩

@[to_additive]
lemma card_mulStabLib_dvd_card_mulStabLib (hs : s.Nonempty) (h : s.mulStabLib ⊆ t.mulStabLib) :
    #s.mulStabLib ∣ #t.mulStabLib := by
  obtain rfl | ht := t.eq_empty_or_nonempty
  · simp
  rw [← coe_subset, coe_mulStabLib hs, coe_mulStabLib ht, SetLike.coe_subset_coe] at h
  let : Fintype (stabilizer α s) := fintypeStabilizerOfMulStabLib hs
  let : Fintype (stabilizer α t) := fintypeStabilizerOfMulStabLib ht
  convert Subgroup.card_dvd_of_le h using 1
  · simp only [stabilizer_coe_finset, Nat.card_eq_fintype_card]
    change _ = #(s.mulStabLib.attach.map
    ⟨Subtype.map id fun _ ↦ (mem_mulStabLib hs).1, Subtype.map_injective _ injective_id⟩)
    simp
  · simp only [stabilizer_coe_finset, Nat.card_eq_fintype_card]
    change _ = #(t.mulStabLib.attach.map
      ⟨Subtype.map id fun _ ↦ (mem_mulStabLib ht).1, Subtype.map_injective _ injective_id⟩)
    simp

/-- A version of Lagrange's theorem. -/
@[to_additive /-- A version of Lagrange's theorem. -/]
lemma card_mulStabLib_mul_card_image_coe' (s t : Finset α)
    [DecidableEq (α ⧸ stabilizer α (t : Set α))] :
    #t.mulStabLib * #(s +ₛ stabilizer α (t : Set α)) = #(s * t.mulStabLib) := by
  obtain rfl | ht := t.eq_empty_or_nonempty
  · simp
  have := QuotientGroup.preimageMkEquivSubgroupProdSet _ (s +ˢ stabilizer α (t : Set α))
  have that : ↥(stabilizer α (t : Set α)) = ↥t.mulStabLib := by
    rw [← SetLike.coe_sort_coe, ← coe_mulStabLib ht, Finset.coe_sort_coe]
  have temp := this.trans ((Equiv.cast that).prodCongr (Equiv.refl _))
  rw [preimage_image_quotientMk_stabilizer_eq_mul_mulStabLib ht] at temp
  simpa only [coe_sort_coe, ← coe_mul, Fintype.card_prod, Fintype.card_coe, Fintype.card_ofFinset,
    toFinset_coe, mem_image, Set.mem_image, mem_coe, forall_const, eq_comm]
    using Fintype.card_congr temp

@[to_additive]
lemma card_mul_card_eq_mulStabLib_card_mul_coe (s t : Finset α) :
    #(s * t) = #(s * t).mulStabLib * #((s * t) +ₛ stabilizer α (↑(s * t) : Set α)) := by
  obtain rfl | hs := s.eq_empty_or_nonempty
  · simp
  obtain rfl | ht := t.eq_empty_or_nonempty
  · simp
  have := QuotientGroup.preimageMkEquivSubgroupProdSet _ <|
    ↑(s * t) +ˢ stabilizer α (↑(s * t) : Set α)
  have that : ↥(stabilizer α (↑(s * t) : Set α)) = ↥(s * t).mulStabLib := by
    rw [← SetLike.coe_sort_coe, ← coe_mulStabLib (hs.mul ht), Finset.coe_sort_coe]
  have temp := this.trans <| (Equiv.cast that).prodCongr (Equiv.refl _)
  rw [preimage_image_quotientMk_mulStabLibilizer] at temp
  simpa [-coe_mul] using Fintype.card_congr temp

/-- A version of Lagrange's theorem. -/
@[to_additive /-- A version of Lagrange's theorem. -/]
lemma card_mulStabLib_mul_card_image_coe (s t : Finset α) :
    #(s * t).mulStabLib *
      #((s +ₛ stabilizer α (↑(s * t) : Set α)) * (t +ₛ stabilizer α (↑(s * t) : Set α))) =
        #(s * t) := by
  obtain rfl | hs := s.eq_empty_or_nonempty
  · simp
  obtain rfl | ht := t.eq_empty_or_nonempty
  · simp
  let this := QuotientGroup.preimageMkEquivSubgroupProdSet (stabilizer α (↑(s * t) : Set α))
    ((s +ˢ stabilizer α (↑(s * t) : Set α)) * (t +ˢ stabilizer α (↑(s * t) : Set α)))
  have image_coe_mul :
    ((↑(s * t) : Set α) +ˢ stabilizer α (↑(s * t) : Set α)) =
      (s +ˢ stabilizer α (↑(s * t) : Set α)) * (t +ˢ stabilizer α (↑(s * t) : Set α)) := by
    simpa [coe_mul] using Set.image_mul (QuotientGroup.mk' (stabilizer α (↑(s * t) : Set α)))
  rw [← image_coe_mul, preimage_image_quotientMk_mulStabLibilizer, image_coe_mul] at this
  have that :
    (stabilizer α (↑(s * t) : Set α) ×
      ↥((s +ˢ stabilizer α (↑(s * t) : Set α)) * (t +ˢ stabilizer α (↑(s * t) : Set α)))) =
      ((s * t).mulStabLib ×
        ↥((s +ˢ stabilizer α (↑(s * t) : Set α)) * (t +ˢ stabilizer α (↑(s * t) : Set α)))) := by
    rw [← SetLike.coe_sort_coe, ← coe_mulStabLib (hs.mul ht), Finset.coe_sort_coe]
  let temp := this.trans (Equiv.cast that)
  replace temp := Fintype.card_congr temp
  simp only [Fintype.card_prod, Fintype.card_coe] at temp
  have h1 : Fintype.card ((s * t : Finset α) : Set α) = Fintype.card (s * t) := by congr
  have h2 : (s +ˢ stabilizer α (↑(s * t) : Set α)) * (t +ˢ stabilizer α (↑(s * t) : Set α)) =
    ↑((s +ₛ stabilizer α (↑(s * t) : Set α)) * (t +ₛ stabilizer α (↑(s * t) : Set α))) := by simp
  have h3 :
    Fintype.card ((s +ˢ stabilizer α (↑(s * t) : Set α)) * (t +ˢ stabilizer α (↑(s * t) : Set α))) =
      Fintype.card ((s +ₛ stabilizer α (↑(s * t) : Set α)) *
        (t +ₛ stabilizer α (↑(s * t) : Set α))) := by
    simp_rw [h2]
    congr
  simp only [h1, h3, Fintype.card_coe] at temp
  rw [temp]

@[to_additive]
lemma subgroup_mul_card_eq_mul_of_mul_stab_subset (s : Subgroup α) [DecidablePred (· ∈ s)]
    (t : Finset α) (hst : (s : Set α) ⊆ t.mulStabLib) : Nat.card s * #(t +ₛ s) = #t := by
  suffices h : (t : Set α) * s = t by
    simpa [h, eq_comm] using s.card_mul_eq_card_subgroup_mul_card_quotient  t
  apply Set.Subset.antisymm (Set.Subset.trans (Set.mul_subset_mul_left hst) _)
  · intro x
    rw [Set.mem_mul]
    aesop
  · rw [← coe_mul, mul_mulStabLib]

@[to_additive]
lemma mulStabLib_quotient_commute_subgroup (s : Subgroup α) [DecidablePred (· ∈ s)] (t : Finset α)
    (hst : (s : Set α) ⊆ t.mulStabLib) : (t.mulStabLib +ₛ s) = (t +ₛ s).mulStabLib := by
  obtain rfl | ht := t.eq_empty_or_nonempty
  · simp
  have hti : (image (QuotientGroup.mk (s := s)) t).Nonempty := by aesop
  ext x;
  simp only [mem_image, mem_mulStabLib hti]
  constructor
  · rintro ⟨a, hax⟩
    rw [← hax.2]
    ext z
    simp only [mem_smul_finset, mem_image, smul_eq_mul, exists_exists_and_eq_and]
    constructor
    · rintro ⟨b, hbt, hbaz⟩
      use (b * a)
      rw [← mul_mulStabLib t]
      refine ⟨mul_mem_mul hbt hax.1, ?_⟩
      rw [← hbaz, QuotientGroup.mk_mul, mul_comm]
    · rintro ⟨b, hbt, hbz⟩
      rw [← hbz, ← mul_mulStabLib t, mul_comm]
      use a⁻¹ * b
      refine ⟨mul_mem_mul ?_ hbt, by simp⟩
      rw [← mem_coe, coe_mulStabLib ht]
      aesop
  · intro hx
    have : s ≤ stabilizer α t := by aesop
    obtain ⟨y, hyx⟩ := Quotient.exists_rep x
    refine ⟨y, (mem_mulStabLib_iff_subset_smul_finset ht).mpr ?_, by simpa⟩
    intros z hzt
    replace hx : image QuotientGroup.mk (y • t) = image (QuotientGroup.mk (s := s)) t := by
      rw [← hx, ← hyx]
      exact image_smul_comm QuotientGroup.mk y t (congrFun rfl)
    have hyz : QuotientGroup.mk z ∈ image (QuotientGroup.mk (s := s)) (y • t) := by aesop
    simp only [mem_image] at hyz
    obtain ⟨a, ha, hayz⟩ := hyz
    obtain ⟨b, hbt, haby⟩ := mem_smul_finset.mp ha
    subst a
    rw [QuotientGroup.eq, smul_eq_mul] at hayz
    replace : ∃ c ∈ mulStabLib t, (y • b)⁻¹ * z = c := by aesop
    obtain ⟨c, hct, hcbyz⟩ := this
    rw [inv_mul_eq_iff_eq_mul] at hcbyz
    rw [hcbyz, smul_mul_assoc, mul_comm, ← smul_eq_mul]
    exact smul_mem_smul_finset ((mem_mulStabLib' ht).mp hct hbt)

end Finset


/-!
# Kneser's addition theorem

This file proves Kneser's theorem. This states that `|s + H| + |t + H| - |H| ≤ |s + t|` where `s`,
`t` are finite nonempty sets in a commutative group and `H` is the stabilizer of `s + t`. Further,
if the inequality is strict, then we in fact have `|s + H| + |t + H| ≤ |s + t|`.

## Main declarations

* `Finset.mul_kneserLib`: Kneser's theorem.
* `Finset.mul_strict_kneser`: Strict Kneser theorem.

## References

* [Imre Ruzsa, *Sumsets and structure*][ruzsa2009]
* Matt DeVos, *A short proof of Kneser's addition theorem*
-/


open Function MulAction
open scoped Pointwise

variable {α : Type*} [CommGroup α] [DecidableEq α] {s s' t t' C : Finset α} {a b : α}

namespace Finset

/-! ### Auxiliary results -/

@[to_additive]
lemma mulStabLib_mul_ssubset_mulStabLib (hs₁ : (s ∩ a • C.mulStabLib).Nonempty)
    (ht₁ : (t ∩ b • C.mulStabLib).Nonempty) (hab : ¬(a * b) • C.mulStabLib ⊆ s * t) :
    (s ∩ a • C.mulStabLib * (t ∩ b • C.mulStabLib)).mulStabLib ⊂ C.mulStabLib := by
  have hCne : C.Nonempty := by
    contrapose! hab
    simp only [hab, mulStabLib_empty, smul_finset_empty, empty_subset]
  obtain ⟨x, hx⟩ := hs₁
  obtain ⟨y, hy⟩ := ht₁
  obtain ⟨c, hc, hac⟩ := mem_smul_finset.mp (mem_of_mem_inter_right hx)
  obtain ⟨d, hd, had⟩ := mem_smul_finset.mp (mem_of_mem_inter_right hy)
  have hsubset : (s ∩ a • C.mulStabLib * (t ∩ b • C.mulStabLib)).mulStabLib ⊆ C.mulStabLib := by
    have hxymem : x * y ∈ s ∩ a • C.mulStabLib * (t ∩ b • C.mulStabLib) := mul_mem_mul hx hy
    apply subset_trans (mulStabLib_subset_div_right hxymem)
    have : s ∩ a • C.mulStabLib * (t ∩ b • C.mulStabLib) ⊆ (x * y) • C.mulStabLib := by
      apply subset_trans (mul_subset_mul inter_subset_right inter_subset_right)
      rw [smul_mul_smul_comm]
      rw [← hac, ← had, smul_mul_smul_comm, smul_assoc]
      apply smul_finset_subset_smul_finset
      rw [← smul_smul]
      rw [mul_subset_iff]
      intro x hx y hy
      rw [smul_mulStabLib hd, smul_mulStabLib hc, mem_mulStabLib hCne, ← smul_smul,
        (mem_mulStabLib hCne).mp hy, (mem_mulStabLib hCne).mp hx]
    apply subset_trans (div_subset_div_right this) _
    simp [singleton_mul, div_eq_inv_mul, smul_smul, mul_assoc]
  have : (a * b) • C.mulStabLib = (a * c * (b * d)) • C.mulStabLib := by
    rw [smul_eq_iff_eq_inv_smul, ← smul_assoc, smul_eq_mul, mul_assoc, mul_comm c _, ← mul_assoc, ←
      mul_assoc, ← mul_assoc, mul_assoc _ a b, inv_mul_cancel (a * b), one_mul, ← smul_eq_mul,
      smul_assoc, smul_mulStabLib hc, smul_mulStabLib hd]
  have hsub : s ∩ a • C.mulStabLib * (t ∩ b • C.mulStabLib) ⊆ (a * b) • C.mulStabLib := by
    apply subset_trans (mul_subset_mul inter_subset_right inter_subset_right)
    simp only [smul_mul_smul_comm, mulStabLib_mul_mulStabLib, subset_refl]
  have hxy : x * y ∈ s ∩ a • C.mulStabLib * (t ∩ b • C.mulStabLib) := mul_mem_mul hx hy
  rw [this] at hsub
  rw [this] at hab
  obtain ⟨z, hz, hzst⟩ := not_subset.1 hab
  obtain ⟨w, hw, hwz⟩ := mem_smul_finset.mp hz
  refine (Finset.ssubset_iff_of_subset hsubset).mpr ⟨w, hw, ?_⟩
  rw [mem_mulStabLib' ⟨x * y, hxy⟩]
  push Not
  refine ⟨a * c * (b * d), by simp_all, ?_⟩
  rw [smul_eq_mul, mul_comm w, ← smul_eq_mul (b := w), hwz]
  exact notMem_mono (mul_subset_mul inter_subset_left inter_subset_left) hzst

@[to_additive]
lemma mulStabLib_union (hs₁ : (s ∩ a • C.mulStabLib).Nonempty) (ht₁ : (t ∩ b • C.mulStabLib).Nonempty)
    (hab : ¬(a * b) • C.mulStabLib ⊆ s * t)
    (hC : Disjoint C (s ∩ a • C.mulStabLib * (t ∩ b • C.mulStabLib))) :
    (C ∪ s ∩ a • C.mulStabLib * (t ∩ b • C.mulStabLib)).mulStabLib =
      (s ∩ a • C.mulStabLib * (t ∩ b • C.mulStabLib)).mulStabLib := by
  obtain rfl | hCne := C.eq_empty_or_nonempty
  · simp
  refine
    ((subset_inter (mulStabLib_mul_ssubset_mulStabLib hs₁ ht₁ hab).subset Subset.rfl).trans
          inter_mulStabLib_subset_mulStabLib_union).antisymm'
      fun x hx => ?_
  replace hx := (mem_mulStabLib <| (hs₁.mul ht₁).mono subset_union_right).mp hx
  rw [smul_finset_union] at hx
  suffices hxC : x ∈ C.mulStabLib by
    rw [(mem_mulStabLib hCne).mp hxC] at hx
    rw [mem_mulStabLib_iff_subset_smul_finset (hs₁.mul ht₁)]
    exact hC.symm.left_le_of_le_sup_left (le_sup_right.trans hx.ge)
  rw [mem_mulStabLib_iff_smul_finset_subset hCne]
  obtain h | h := disjoint_or_nonempty_inter (x • C) (s ∩ a • C.mulStabLib * (t ∩ b • C.mulStabLib))
  · exact h.left_le_of_le_sup_right (le_sup_left.trans_eq hx)
  have hUn :
    ((C.biUnion fun y => x • y • C.mulStabLib) ∩
        (s ∩ a • C.mulStabLib * (t ∩ b • C.mulStabLib))).Nonempty := by
    have : (x • C.biUnion fun y => y • C.mulStabLib) = C.biUnion fun y => x • y • C.mulStabLib :=
      biUnion_image
    simpa [← this]
  simp_rw [biUnion_inter, biUnion_nonempty, ← smul_assoc, smul_eq_mul] at hUn
  obtain ⟨y, hy, hyne⟩ := hUn
  have hxyCsubC : (x * y) • C.mulStabLib ⊆ x • C := by
    rw [← smul_eq_mul, smul_assoc, smul_finset_subset_smul_finset_iff]
    exact smul_finset_mulStabLib_subset hy
  have hxyC : Disjoint ((x * y) • C.mulStabLib) C := by
    convert disjoint_smul_finset_mulStabLib_mul_mulStabLib fun hxyC => _
    · exact C.mul_mulStabLib.symm
    rw [mul_mulStabLib] at hxyC
    exact hyne.not_disjoint (hC.mono_left hxyC)
  have hxysub : (x * y) • C.mulStabLib ⊆ s ∩ a • C.mulStabLib * (t ∩ b • C.mulStabLib) :=
    hxyC.left_le_of_le_sup_left (hxyCsubC.trans <| subset_union_left.trans hx.subset)
  suffices s ∩ a • C.mulStabLib * (t ∩ b • C.mulStabLib) ⊂ (a * b) • C.mulStabLib by
    have := (card_le_card hxysub).not_gt ((card_lt_card this).trans_eq ?_)
    cases this
    simp_rw [card_smul_finset]
  apply ssubset_of_subset_not_subset
  · refine (mul_subset_mul inter_subset_right inter_subset_right).trans ?_
    simp only [smul_mul_smul_comm, mulStabLib_mul_mulStabLib, subset_refl]
  · contrapose hab
    exact hab.trans (mul_subset_mul inter_subset_left inter_subset_left)

@[to_additive]
lemma mul_aux1
    (ih : #(s' * (s' * t').mulStabLib) + #(t' * (s' * t').mulStabLib) ≤ #(s' * t') + #(s' * t').mulStabLib)
    (hconv : #(s ∩ t) + #((s ∪ t) * C.mulStabLib) ≤ #C + #C.mulStabLib)
    (hnotconv :
      #(C ∪ s' * t') + #(C ∪ s' * t').mulStabLib < #(s ∩ t) + #((s ∪ t) * (C ∪ s' * t').mulStabLib))
    (hCun : (C ∪ s' * t').mulStabLib = (s' * t').mulStabLib) (hdisj : Disjoint C (s' * t')) :
    (#((s ∪ t) * C.mulStabLib) - #((s ∪ t) * (s' * t').mulStabLib) : ℤ) <
      #C.mulStabLib - #(s' * (s' * t').mulStabLib) - #(t' * (s' * t').mulStabLib) := by
  set H := C.mulStabLib
  set H' := (s' * t').mulStabLib
  set C' := C ∪ s' * t'
  zify at hconv hnotconv ih
  calc
    (#((s ∪ t) * H) - #((s ∪ t) * H') : ℤ) < #C + #H - #(s ∩ t) - (#C' + #H' - #(s ∩ t)) := by
      rw [← hCun]
      linarith [hconv, hnotconv]
    _ = #H - #(s' * t') - #H' := by
      rw [card_union_of_disjoint hdisj, Int.natCast_add]
      abel
    _ ≤ #H - #(s' * H') - #(t' * H') := by linarith [ih]

@[to_additive]
lemma disjoint_smul_mulStabLib (hst : s ⊆ t) (has : ¬a • s.mulStabLib ⊆ t) :
    Disjoint s (a • s.mulStabLib) := by
  suffices Disjoint (a • s.mulStabLib) (s * s.mulStabLib) by
    simpa [mul_comm, disjoint_comm, mulStabLib_mul]
  apply disjoint_smul_finset_mulStabLib_mul_mulStabLib
  rw [mul_comm, mulStabLib_mul]
  contrapose has
  exact subset_trans has hst

@[to_additive]
lemma disjoint_mul_sub_card_le {a : α} (b : α) {s t C : Finset α} (has : a ∈ s)
    (hsC : Disjoint t (a • C.mulStabLib))
    (hst : (s ∩ a • C.mulStabLib * (t ∩ b • C.mulStabLib)).mulStabLib ⊆ C.mulStabLib) :
    (#C.mulStabLib : ℤ) -
        #(s ∩ a • C.mulStabLib * (s ∩ a • C.mulStabLib * (t ∩ b • C.mulStabLib)).mulStabLib) ≤
      #((s ∪ t) * C.mulStabLib) -
        #((s ∪ t) * (s ∩ a • C.mulStabLib * (t ∩ b • C.mulStabLib)).mulStabLib) := by
  obtain rfl | hC := C.eq_empty_or_nonempty
  · simp
  calc
    (#C.mulStabLib : ℤ) -
          #(s ∩ a • C.mulStabLib * (s ∩ a • C.mulStabLib * (t ∩ b • C.mulStabLib)).mulStabLib) =
        #(a • C.mulStabLib \
            (s ∩ a • C.mulStabLib * (s ∩ a • C.mulStabLib * (t ∩ b • C.mulStabLib)).mulStabLib)) := by
      rw [card_sdiff_of_subset
          (subset_trans (mul_subset_mul_left hst)
            (subset_trans (mul_subset_mul_right inter_subset_right) _)),
        card_smul_finset, Int.ofNat_sub]
      · apply le_trans (card_le_card (mul_subset_mul_left hst))
        apply
          le_trans (card_le_card inter_mul_subset)
            (le_of_le_of_eq (card_le_card inter_subset_right) _)
        rw [smul_mul_assoc, mulStabLib_mul_mulStabLib, card_smul_finset]
      · simp only [smul_mul_assoc, mulStabLib_mul_mulStabLib, Subset.rfl]
    _ ≤ #((s ∪ t) * C.mulStabLib) -
          #((s ∪ t) * (s ∩ a • C.mulStabLib * (t ∩ b • C.mulStabLib)).mulStabLib) := by
      rw [← Int.ofNat_sub (card_le_card (mul_subset_mul_left hst)),
        ← card_sdiff_of_subset (mul_subset_mul_left hst)]
      norm_cast
      gcongr #?_
      refine fun x hx => mem_sdiff.mpr ⟨?_, ?_⟩
      · apply smul_finset_subset_smul (mem_union_left t has) (mem_sdiff.mp hx).1
      have hx' := (mem_sdiff.mp hx).2
      contrapose hx'
      obtain ⟨y, hyst, d, hd, hxyd⟩ := mem_mul.mp hx'
      obtain ⟨c, hc, hcx⟩ := mem_smul_finset.mp (mem_sdiff.mp hx).1
      rw [← hcx, ← eq_mul_inv_iff_mul_eq] at hxyd
      have hyC : y ∈ a • C.mulStabLib := by
        rw [hxyd, smul_mul_assoc, smul_mem_smul_finset_iff, ← mulStabLib_mul_mulStabLib]
        apply mul_mem_mul hc ((mem_mulStabLib hC).mpr (inv_smul_eq_iff.mpr _))
        exact Eq.symm ((mem_mulStabLib hC).mp (hst hd))
      replace hyst : y ∈ s := by
        apply or_iff_not_imp_right.mp (mem_union.mp hyst)
        contrapose hsC
        exact not_disjoint_iff.mpr ⟨y, hsC, hyC⟩
      rw [eq_mul_inv_iff_mul_eq, hcx] at hxyd
      rw [← hxyd]
      exact mul_mem_mul (mem_inter.mpr ⟨hyst, hyC⟩) hd

@[to_additive]
lemma inter_mul_sub_card_le {a : α} {s t C : Finset α} (has : a ∈ s)
    (hst : (s ∩ a • C.mulStabLib * (t ∩ a • C.mulStabLib)).mulStabLib ⊆ C.mulStabLib) :
    (#C.mulStabLib : ℤ) -
          #(s ∩ a • C.mulStabLib * (s ∩ a • C.mulStabLib * (t ∩ a • C.mulStabLib)).mulStabLib) -
        #(t ∩ a • C.mulStabLib * (s ∩ a • C.mulStabLib * (t ∩ a • C.mulStabLib)).mulStabLib) ≤
      #((s ∪ t) * C.mulStabLib) -
        #((s ∪ t) * (s ∩ a • C.mulStabLib * (t ∩ a • C.mulStabLib)).mulStabLib) := by
  obtain rfl | hC := C.eq_empty_or_nonempty
  · simp
  calc
    (#C.mulStabLib : ℤ) -
            #(s ∩ a • C.mulStabLib * (s ∩ a • C.mulStabLib * (t ∩ a • C.mulStabLib)).mulStabLib) -
          #(t ∩ a • C.mulStabLib * (s ∩ a • C.mulStabLib * (t ∩ a • C.mulStabLib)).mulStabLib) ≤
        #(a • C.mulStabLib \
            ((s ∩ a • C.mulStabLib ∪ t ∩ a • C.mulStabLib) *
              (s ∩ a • C.mulStabLib * (t ∩ a • C.mulStabLib)).mulStabLib)) := by
      rw [card_sdiff_of_subset, Int.ofNat_sub (card_le_card _), card_smul_finset]
      · grw [union_mul, le_sub_iff_add_le, card_union_le]
        norm_num
      all_goals
        apply subset_trans (mul_subset_mul_left hst)
        rw [← union_inter_distrib_right]
        refine subset_trans (mul_subset_mul_right inter_subset_right) ?_
        simp only [smul_mul_assoc, mulStabLib_mul_mulStabLib, Subset.rfl]
    _ ≤ #((s ∪ t) * C.mulStabLib) -
          #((s ∪ t) * (s ∩ a • C.mulStabLib * (t ∩ a • C.mulStabLib)).mulStabLib) := by
      rw [← Int.ofNat_sub (card_le_card (mul_subset_mul_left hst)),
        ← card_sdiff_of_subset (mul_subset_mul_left hst)]
      norm_cast
      apply card_le_card
      refine fun x hx => mem_sdiff.mpr ⟨?_, ?_⟩
      · apply smul_finset_subset_smul (mem_union_left t has) (mem_sdiff.mp hx).1
      have hx' := (mem_sdiff.mp hx).2
      contrapose hx'
      rw [← union_inter_distrib_right]
      obtain ⟨y, hyst, d, hd, hxyd⟩ := mem_mul.mp hx'
      obtain ⟨c, hc, hcx⟩ := mem_smul_finset.mp (mem_sdiff.mp hx).1
      rw [← hcx, ← eq_mul_inv_iff_mul_eq] at hxyd
      have hyC : y ∈ a • C.mulStabLib := by
        rw [hxyd, smul_mul_assoc, smul_mem_smul_finset_iff, ← mulStabLib_mul_mulStabLib]
        apply mul_mem_mul hc ((mem_mulStabLib hC).mpr (inv_smul_eq_iff.mpr _))
        exact Eq.symm ((mem_mulStabLib hC).mp (hst hd))
      rw [eq_mul_inv_iff_mul_eq, hcx] at hxyd
      rw [← hxyd]
      exact mul_mem_mul (mem_inter.mpr ⟨hyst, hyC⟩) hd

set_option linter.dupNamespace false in
@[to_additive]
private lemma card_mul_add_card_lt (hC : C.Nonempty) (hs : s' ⊆ s) (ht : t' ⊆ t)
    (hCst : C ⊆ s * t) (hCst' : Disjoint C (s' * t')) :
    #(s' * t') + #s' < #(s * t) + #s :=
  add_lt_add_of_lt_of_le
      (by
        rw [← tsub_pos_iff_lt, ← card_sdiff_of_subset (mul_subset_mul hs ht), card_pos]
        exact hC.mono (subset_sdiff.2 ⟨hCst, hCst'⟩)) <|
    card_le_card hs

/-! ### Kneser's theorem -/

variable (s t)

/-- **Kneser's multiplication theorem**: A lower bound on the size of `s * t` in terms of its
stabilizer. -/
@[to_additive /-- **Kneser's addition theorem**: A lower bound on the size of `s + t` in terms of
its stabilizer. -/]
theorem mul_kneserLib :
    #(s * (s * t).mulStabLib) + #(t * (s * t).mulStabLib)
      ≤ #(s * t) + #(s * t).mulStabLib := by
  -- We're doing induction on `#(s * t) + #s` generalizing the group. This is a bit tricky
  -- in Lean.
  set n : ℕ := #(s * t) + #s with hn
  clear_value n
  induction n using Nat.strong_induction_on generalizing α with | ind n ih =>
  subst hn
  -- The cases `s = ∅` and `t = ∅` are easily taken care of.
  obtain rfl | hs := s.eq_empty_or_nonempty
  · simp
  obtain rfl | ht := t.eq_empty_or_nonempty
  · simp
  classical
  -- We distinguish whether `s * t` has trivial stabilizer.
  obtain hstab | hstab := ne_or_eq (s * t).mulStabLib 1
  · have image_coe_mul :
      ((s * t).image (↑) : Finset (α ⧸ stabilizer α (↑(s * t) : Set α))) =
        s.image (↑) * t.image (↑) :=
      image_mul (QuotientGroup.mk' _ : α →* α ⧸ stabilizer α (↑(s * t) : Set α))
    suffices hineq :
      #(s * t).mulStabLib *
          (#(s.image (↑) : Finset (α ⧸ stabilizer α (↑(s * t) : Set α))) +
              #(t.image (↑) : Finset (α ⧸ stabilizer α (↑(s * t) : Set α))) -  1) ≤
        #(s * t) by
    -- now to prove that `#(s * (s * t).mulStabLib) = #(s * t).mulStabLib * #(s.image (↑))` and
    -- the analogous statement for `s` and `t` interchanged
    -- this will conclude the proof of the first case immediately
      rw [mul_tsub, mul_one, mul_add, tsub_le_iff_left, card_mulStabLib_mul_card_image_coe',
        card_mulStabLib_mul_card_image_coe'] at hineq
      convert! hineq using 1
      exact add_comm _ _
    refine le_of_le_of_eq (mul_le_mul_right ?_ _) (card_mul_card_eq_mulStabLib_card_mul_coe s t).symm
    have := ih _ ?_ (s.image (↑) : Finset (α ⧸ stabilizer α (↑(s * t) : Set α))) (t.image (↑)) rfl
    · classical
      simpa only [← image_coe_mul, mulStabLib_image_coe_quotient (hs.mul ht), mul_one,
        tsub_le_iff_right, card_one] using this
    rw [← image_coe_mul, card_mul_card_eq_mulStabLib_card_mul_coe]
    exact
      add_lt_add_of_lt_of_le
        (lt_mul_left ((hs.mul ht).image _).card_pos <|
          Finset.one_lt_card.2 ((hs.mul ht).mulStabLib_nontrivial.2 hstab))
        card_image_le
  -- Simplify the induction hypothesis a bit. We will only need it over `α` from now on.
  simp only [hstab, mul_one, card_one] at ih ⊢
  replace ih := fun s' t' h => @ih _ h α _ _ s' t' rfl
  obtain ⟨a, rfl⟩ | ⟨a, ha, b, hb, hab⟩ := hs.exists_eq_singleton_or_nontrivial
  · rw [card_singleton, card_singleton_mul, add_comm]
  have : b / a ∉ t.mulStabLib := by
    refine fun h => hab (Eq.symm (eq_of_div_eq_one ?_))
    replace h := subset_mulStabLib_mul_right hs h
    rw [hstab, mem_one] at h
    exact h
  simp only [mem_mulStabLib' ht, smul_eq_mul, Classical.not_forall, exists_prop] at this
  obtain ⟨c, hc, hbac⟩ := this
  set t' := (a / c) • t with ht'
  clear_value t'
  rw [← inv_smul_eq_iff] at ht'
  subst ht'
  rename' t' => t
  rw [mem_inv_smul_finset_iff, smul_eq_mul, div_mul_cancel] at hc
  rw [div_mul_comm, mem_inv_smul_finset_iff, smul_eq_mul, ← mul_assoc, div_mul_div_cancel',
    div_self', one_mul] at hbac
  rw [smul_finset_nonempty] at ht
  simp only [mul_smul_comm, mulStabLib_smul, card_smul_finset] at *
  have hst : (s ∩ t).Nonempty := ⟨_, mem_inter.2 ⟨ha, hc⟩⟩
  have hsts : s ∩ t ⊂ s :=
    ⟨inter_subset_left, not_subset.2 ⟨_, hb, fun h => hbac <| inter_subset_right h⟩⟩
  clear! a b
  set convergent : Set (Finset α) :=
    {C | C ⊆ s * t ∧ #(s ∩ t) + #((s ∪ t) * C.mulStabLib) ≤ #C + #C.mulStabLib}
  have convergent_nonempty : convergent.Nonempty := by
    refine ⟨s ∩ t * (s ∪ t), inter_mul_union_subset, (add_le_add_left (card_le_card <|
      subset_mul_left _ <| one_mem_mulStabLib.2 <| hst.mul <| hs.mono subset_union_left) _).trans <|
        ih (s ∩ t) (s ∪ t) ?_⟩
    exact add_lt_add_of_le_of_lt (card_le_card inter_mul_union_subset) (card_lt_card hsts)
  let C := argminOn (fun C : Finset α => #C.mulStabLib) _ convergent_nonempty
  set H := C.mulStabLib with hH
  obtain ⟨hCst, hCcard⟩ : C ∈ convergent := argminOn_mem _ _ _
  have hCmin (D : Finset α) (hDH : D.mulStabLib ⊂ H) : D ∉ convergent := fun hD ↦
    (card_lt_card hDH).not_ge <| argminOn_le (fun D : Finset α => #D.mulStabLib) _ hD
  clear_value C
  clear convergent_nonempty
  obtain rfl | hC := C.eq_empty_or_nonempty
  · simp [hst.ne_empty] at hCcard
  -- If the stabilizer of `C` is trivial, then
  -- `#s + #t - 1 = #(s ∩ t) + #(s ∪ t) - 1 = ≤ #C ≤ #(s * t)`
  obtain hCstab | hCstab := eq_singleton_or_nontrivial (one_mem_mulStabLib.2 hC)
  · simp only [hCstab, card_singleton, card_mul_singleton, card_inter_add_card_union] at hCcard
    grw [hCcard, hCst]
  exfalso
  have : ¬s * t * H ⊆ s * t := by
    rw [mul_subset_left_iff (hs.mul ht), hstab, ← coe_subset, coe_one]
    exact hCstab.coe.not_subset_singleton
  simp_rw [mul_subset_iff_left, Classical.not_forall, mem_mul] at this
  obtain ⟨_, ⟨a, ha, b, hb, rfl⟩, hab⟩ := this
  set s₁ := s ∩ a • H with hs₁
  set s₂ := s ∩ b • H with hs₂
  set t₁ := t ∩ b • H with ht₁
  set t₂ := t ∩ a • H with ht₂
  have hs₁s : s₁ ⊆ s := inter_subset_left
  have hs₂s : s₂ ⊆ s := inter_subset_left
  have ht₁t : t₁ ⊆ t := inter_subset_left
  have ht₂t : t₂ ⊆ t := inter_subset_left
  have has₁ : a ∈ s₁ := mem_inter.mpr ⟨ha, mem_smul_finset.2 ⟨1, one_mem_mulStabLib.2 hC, mul_one _⟩⟩
  have hbt₁ : b ∈ t₁ := mem_inter.mpr ⟨hb, mem_smul_finset.2 ⟨1, one_mem_mulStabLib.2 hC, mul_one _⟩⟩
  have hs₁ne : s₁.Nonempty := ⟨_, has₁⟩
  have ht₁ne : t₁.Nonempty := ⟨_, hbt₁⟩
  set C₁ := C ∪ s₁ * t₁
  set C₂ := C ∪ s₂ * t₂
  set H₁ := (s₁ * t₁).mulStabLib with hH₁
  set H₂ := (s₂ * t₂).mulStabLib
  have hC₁st : C₁ ⊆ s * t := union_subset hCst (mul_subset_mul hs₁s ht₁t)
  have hC₂st : C₂ ⊆ s * t := union_subset hCst (mul_subset_mul hs₂s ht₂t)
  have hstabH₁ : s₁ * t₁ ⊆ (a * b) • H := by
    rw [hH, ← mulStabLib_mul_mulStabLib C, ← smul_mul_smul_comm]
    apply mul_subset_mul inter_subset_right inter_subset_right
  have hstabH₂ : s₂ * t₂ ⊆ (a * b) • H := by
    rw [hH, ← mulStabLib_mul_mulStabLib C, ← smul_mul_smul_comm, mul_comm s₂ t₂]
    apply mul_subset_mul inter_subset_right inter_subset_right
  have hCst₁ := disjoint_of_subset_right hstabH₁ (disjoint_smul_mulStabLib hCst hab)
  have hCst₂ := disjoint_of_subset_right hstabH₂ (disjoint_smul_mulStabLib hCst hab)
  have hst₁ : #(s₁ * t₁) + #s₁ < #(s * t) + #s :=
    card_mul_add_card_lt hC hs₁s ht₁t hCst hCst₁
  have hst₂ : #(s₂ * t₂) + #s₂ < #(s * t) + #s :=
    card_mul_add_card_lt hC hs₂s ht₂t hCst hCst₂
  have hC₁stab : C₁.mulStabLib = H₁ := mulStabLib_union hs₁ne ht₁ne hab hCst₁
  have hH₁H : H₁ ⊂ H := mulStabLib_mul_ssubset_mulStabLib hs₁ne ht₁ne hab
  have aux1₁ :=
    mul_aux1 (ih _ _ hst₁) hCcard
      (not_le.1 fun h => hCmin _ (hC₁stab.trans_ssubset hH₁H) ⟨hC₁st, h⟩) hC₁stab hCst₁
  obtain ht₂ | ht₂ne := t₂.eq_empty_or_nonempty
  · have aux₁_contr :=
      disjoint_mul_sub_card_le b (hs₁s has₁) (disjoint_iff_inter_eq_empty.2 ht₂) hH₁H.subset
    linarith [aux1₁, aux₁_contr, Int.natCast_nonneg #(t₁ * (s₁ * t₁).mulStabLib)]
  obtain hs₂ | hs₂ne := s₂.eq_empty_or_nonempty
  · have aux1₁_contr :
      (#C.mulStabLib : ℤ) - #(t₁ * (s₁ * t₁).mulStabLib) ≤
        #((s ∪ t) * C.mulStabLib) - #((s ∪ t) * (s₁ * t₁).mulStabLib) := by
      simpa [union_comm, mul_comm s₁ t₁] using
        disjoint_mul_sub_card_le a (ht₁t hbt₁) (disjoint_iff_inter_eq_empty.2 hs₂)
          (by rw [mul_comm]; exact hH₁H.subset)
    linarith [aux1₁, aux1₁_contr, Int.natCast_nonneg #(s₁ * (s₁ * t₁).mulStabLib)]
  have hC₂stab : C₂.mulStabLib = H₂ := mulStabLib_union hs₂ne ht₂ne (by rwa [mul_comm]) hCst₂
  have hH₂H : H₂ ⊂ H := mulStabLib_mul_ssubset_mulStabLib hs₂ne ht₂ne (by rwa [mul_comm])
  have aux1₂ :=
    mul_aux1 (ih _ _ hst₂) hCcard
      (not_le.1 fun h => hCmin _ (hC₂stab.trans_ssubset hH₂H) ⟨hC₂st, h⟩) hC₂stab hCst₂
  obtain habH | habH := eq_or_ne (a • H) (b • H)
  · rw [hH₁, hs₁, ht₁, ← habH, hH] at hH₁H
    refine aux1₁.not_ge ?_
    simp only [hs₁, ht₁, ← habH, inter_mul_sub_card_le (hs₁s has₁) hH₁H.subset, H]
  -- temporarily skipping deduction of inequality (2)
  set S := a • H \ (s₁ ∪ t₂) with hS
  set T := b • H \ (s₂ ∪ t₁) with hT
  have hST : Disjoint S T :=
    (C.pairwiseDisjoint_smul_finset_mulStabLib (Set.mem_range_self _) (Set.mem_range_self _)
          habH).mono
      sdiff_le sdiff_le
  have hSst : S ⊆ a • H \ (s ∪ t) := by
    simp only [hS, hs₁, ht₂, ← union_inter_distrib_right, sdiff_inter_self_right, Subset.rfl]
  have hTst : T ⊆ b • H \ (s ∪ t) := by
    simp only [hT, hs₂, ht₁, ← union_inter_distrib_right, sdiff_inter_self_right, Subset.rfl]
  have hSTst : Disjoint (S ∪ T) (s ∪ t) := (subset_sdiff.1 hSst).2.sup_left (subset_sdiff.1 hTst).2
  have hstconv : s * t ∉ convergent := by
    apply hCmin (s * t)
    rw [hstab]
    refine (hC.mulStabLib_nontrivial.mp hCstab).symm.ssubset_of_subset ?_
    simp only [one_subset, one_mem_mulStabLib, hC]
  simp only [Set.mem_ofPred_eq, Subset.rfl, true_and, not_le, hstab, mul_one, card_one,
    convergent] at hstconv
  zify at hstconv
  have hSTcard : (#S : ℤ) + #T + #(s ∪ t) ≤ #((s ∪ t) * H) := by
    norm_cast
    conv_lhs => rw [← card_union_of_disjoint hST, ← card_union_of_disjoint hSTst, ← mul_one (s ∪ t)]
    refine card_le_card
      (union_subset (union_subset ?_ ?_) <| mul_subset_mul_left <| one_subset.2 hC.one_mem_mulStabLib)
    · exact hSst.trans (sdiff_subset.trans <| smul_finset_subset_smul <| mem_union_left _ ha)
    · exact hTst.trans (sdiff_subset.trans <| smul_finset_subset_smul <| mem_union_right _ hb)
  have hH₁ne : H₁.Nonempty := (hs₁ne.mul ht₁ne).mulStabLib
  have hH₂ne : H₂.Nonempty := (hs₂ne.mul ht₂ne).mulStabLib
  -- Now we prove inequality (2)
  have aux2₁ : (#s₁ : ℤ) + #t₁ + #H₁ ≤ #H := by
    rw [← le_sub_iff_add_le']
    refine (Int.le_of_dvd ((sub_nonneg_of_le <| Nat.cast_le.2 <| card_le_card <|
      mul_subset_mul_left hH₁H.subset).trans_lt aux1₁) <| dvd_sub
        (dvd_sub (card_mulStabLib_dvd_card_mulStabLib (hs₁ne.mul ht₁ne) hH₁H.subset).natCast
          (card_mulStabLib_dvd_card_mul_mulStabLib _ _).natCast) <|
        (card_mulStabLib_dvd_card_mul_mulStabLib _ _).natCast).trans ?_
    rw [sub_sub]
    gcongr _ - (Nat.cast ?_ + Nat.cast ?_) <;> exact card_le_card_mul_right hH₁ne
  have aux2₂ : (#s₂ : ℤ) + #t₂ + #H₂ ≤ #H := by
    rw [← le_sub_iff_add_le']
    refine (Int.le_of_dvd ((sub_nonneg_of_le <| Nat.cast_le.2 <| card_le_card <|
      mul_subset_mul_left hH₂H.subset).trans_lt aux1₂) <| dvd_sub
        (dvd_sub (card_mulStabLib_dvd_card_mulStabLib (hs₂ne.mul ht₂ne) hH₂H.subset).natCast
          (card_mulStabLib_dvd_card_mul_mulStabLib _ _).natCast) <|
        (card_mulStabLib_dvd_card_mul_mulStabLib _ _).natCast).trans ?_
    rw [sub_sub]
    exact sub_le_sub_left (add_le_add (Nat.cast_le.2 <| card_le_card_mul_right hH₂ne) <|
      Nat.cast_le.2 <| card_le_card_mul_right hH₂ne) _
  -- Now we deduce inequality (3) using the above lemma in addition to the facts that `s * t` is not
  -- convergent and then induction hypothesis applied to `sᵢ` and `tᵢ`
  have aux3₁ : (#S : ℤ) + #T + #s₁ + #t₁ - #H₁ < #H :=
    calc
      (#S : ℤ) + #T + #s₁ + #t₁ - #H₁
        < #S + #T + #(s ∪ t) + #(s ∩ t) - #(s * t) + #(s₁ * t₁) := by
        have ih₁ :=
          (add_le_add (card_le_card_mul_right hH₁ne) <| card_le_card_mul_right hH₁ne).trans
            (ih _ _ hst₁)
        zify at ih₁
        linarith [hstconv, ih₁]
      _ ≤ #((s ∪ t) * H) + #(s ∩ t) - #C := by
        suffices (#C : ℤ) + #(s₁ * t₁) ≤ #(s * t) by linarith [this, hSTcard]
        · norm_cast
          simpa only [← card_union_of_disjoint hCst₁] using card_le_card hC₁st
      _ ≤ #H := by
        simpa only [sub_le_iff_le_add, ← Int.natCast_add, Int.ofNat_le, add_comm _ #C,
          add_comm _ #(s ∩ t)] using hCcard
  have aux3₂ : (#S : ℤ) + #T + #s₂ + #t₂ - #H₂ < #H :=
    calc
      (#S : ℤ) + #T + #s₂ + #t₂ - #H₂
       < #S + #T + #(s ∪ t) + #(s ∩ t) - #(s * t) + #(s₂ * t₂) := by
        have ih₂ :=
          (add_le_add (card_le_card_mul_right hH₂ne) <| card_le_card_mul_right hH₂ne).trans
            (ih _ _ hst₂)
        zify at hstconv ih₂
        linarith [ih₂]
      _ ≤ #((s ∪ t) * H) + #(s ∩ t) - #C := by
        suffices (#C : ℤ) + #(s₂ * t₂) ≤ #(s * t) by linarith [this, hSTcard]
        · norm_cast
          simpa only [← card_union_of_disjoint hCst₂] using card_le_card hC₂st
      _ ≤ #H := by
        simpa only [sub_le_iff_le_add, ← Int.natCast_add, Int.ofNat_le, add_comm _ #C,
          add_comm _ #(s ∩ t)] using hCcard
  have aux4₁ : #H ≤ #S + (#s₁ + #t₂) := by
    grw [← card_smul_finset a H, card_le_card_sdiff_add_card, card_union_le]
  have aux4₂ : #H ≤ #T + (#s₂ + #t₁) := by
    grw [← card_smul_finset b H, card_le_card_sdiff_add_card, card_union_le]
  linarith [aux2₁, aux2₂, aux3₁, aux3₂, aux4₁, aux4₂]

/-- The strict version of **Kneser's multiplication theorem**. If the LHS of `Finset.mul_kneserLib`
does not equal the RHS, then it is in fact much smaller. -/
@[to_additive /-- The strict version of **Kneser's addition theorem**. If the LHS of
`Finset.add_kneserLib` does not equal the RHS, then it is in fact much smaller. -/]
lemma mul_strict_kneser (h : #(s * (s * t).mulStabLib) + #(t * (s * t).mulStabLib) <
      #(s * t) + #(s * t).mulStabLib) :
    #(s * (s * t).mulStabLib) + #(t * (s * t).mulStabLib) ≤ #(s * t) :=
  Nat.le_of_lt_add_of_dvd h
      ((card_mulStabLib_dvd_card_mul_mulStabLib _ _).add <| card_mulStabLib_dvd_card_mul_mulStabLib _ _) <|
    card_mulStabLib_dvd_card _

end Finset
