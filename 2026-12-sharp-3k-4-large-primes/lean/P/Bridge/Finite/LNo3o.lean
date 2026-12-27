import P.Bridge.Finite.LNoBasic

/-!
# Lemma L, no neighbour, step (iii), all outer (w4b l.1140–1150)

Points `x < w < y` of `A' ∖ {0}` have `x + y mod l ∈ A'`, so if both sides are nonempty they split
`A'` critically (`CritSplitHyp`). If `A' ⊆ [0, w − 1]`: `A'` and `w − 1 − A'` partition `[0, w − 1]`,
`b = a + 1`, `w = l − 2`, `l − 1 ∉ A' + A'`, and every `x ≥ 2` of `A'` has `x − 2 ∈ A'`:
`ρ₂(A) ≤ 3`.
-/

open Finset
open scoped Pointwise

namespace BridgePlan.Finite

set_option linter.unusedSectionVars false

namespace N3

variable {l m a b p q w : ℤ} {A B : Finset ℤ} (h : N3 l m a b p q w A B)
include h

/-- `x < w < y` (both outer side): `x + y mod l ∈ A'`. -/
theorem across {x y : ℤ} (hx : x ∈ A) (hx1 : 1 ≤ x) (hxw : x < w) (hy : y ∈ A) (hyw : w < y)
    (hy2 : y ≤ l - 1) (ho : outerW w l A B x) : (x + y) % l ∈ resid A l := by
  have hl := h.lpos
  obtain ⟨hw3, hwl2, hiff⟩ := h.wf
  unfold outerW at ho
  have hHy : w + l - x - y ∉ B := fun hb => ho (by
    rw [show w + l - x = y + (w + l - x - y) by ring]; exact h.nb.lq.ld.mem_T hy hb)
  have e : (w - (x + y)) % l = w + l - x - y := emod_eq_of_dvd (by omega) (by omega) ⟨-1, by ring⟩
  have hnB : (w - (x + y)) % l ∉ resid B l := by
    rw [e, h.nb.mem_B' (by omega) (by omega)]
    rintro (hb | hb)
    · exact hHy hb
    · omega
  have := (hiff _ (Int.emod_nonneg _ (by omega)) (Int.emod_lt_of_pos _ (by omega))).not.1 hnB
  rwa [not_not, sub_sub_emod'] at this

/-- All outer: one side of `w` is empty. -/
theorem outer_split (hCS : CritSplitHyp) (hall : ∀ x ∈ A, 1 ≤ x → x ≤ l - 1 → outerW w l A B x) :
    (∀ x ∈ A, 1 ≤ x → x < w → False) ∨ (∀ y ∈ A, w < y → y ≤ l - 1 → False) := by
  by_contra hc
  push Not at hc
  obtain ⟨⟨x0, hx0, hx01, hx0w, -⟩, ⟨y0, hy0, hy0w, hy02, -⟩⟩ := hc
  have hl := h.lpos
  obtain ⟨hw3, hwl2, -⟩ := h.wf
  set L := A.filter (fun x => 1 ≤ x ∧ x < w)
  set R := A.filter (fun y => w < y ∧ y ≤ l - 1)
  have hLA : insert 0 L ⊆ resid A l := by
    intro z hz
    rcases mem_insert.1 hz with rfl | hz
    · exact mem_resid.2 ⟨0, h.nb.lq.ld.h0A, by simp⟩
    · obtain ⟨hz1, hz2, hz3⟩ := mem_filter.1 hz; exact (h.memA' hz2 (by omega)).2 hz1
  have hRA : insert 0 R ⊆ resid A l := by
    intro z hz
    rcases mem_insert.1 hz with rfl | hz
    · exact mem_resid.2 ⟨0, h.nb.lq.ld.h0A, by simp⟩
    · obtain ⟨hz1, hz2, hz3⟩ := mem_filter.1 hz; exact (h.memA' (by omega) hz3).2 hz1
  have h0L : (0 : ℤ) ∉ L := fun h0 => by have := (mem_filter.1 h0).2.1; omega
  have h0R : (0 : ℤ) ∉ R := fun h0 => by have := (mem_filter.1 h0).2.1; omega
  have hLc : 2 ≤ (insert 0 L).card := by
    rw [card_insert_of_notMem h0L]
    have : 0 < L.card := card_pos.2 ⟨x0, mem_filter.2 ⟨hx0, hx01, hx0w⟩⟩; omega
  have hRc : 2 ≤ (insert 0 R).card := by
    rw [card_insert_of_notMem h0R]
    have : 0 < R.card := card_pos.2 ⟨y0, mem_filter.2 ⟨hy0, hy0w, hy02⟩⟩; omega
  have hcover : ∀ z ∈ resid A l, z = 0 ∨ z ∈ L ∨ z ∈ R := by
    intro z hz
    have hzb := resid_bd (by omega) hz
    by_cases hz0 : z = 0
    · left; exact hz0
    · have hzA := (h.memA' (by omega) (by omega)).1 hz
      have hzw : z ≠ w := fun e => h.w_notA (e ▸ hzA)
      right
      by_cases hzlt : z < w
      · left; exact mem_filter.2 ⟨hzA, by omega, hzlt⟩
      · right; exact mem_filter.2 ⟨hzA, by omega, by omega⟩
  have hsum : resid (insert 0 L + insert 0 R) l = resid A l := by
    apply subset_antisymm
    · intro s hs
      obtain ⟨t, ht, rfl⟩ := mem_resid.1 hs
      obtain ⟨x, hx, y, hy, rfl⟩ := mem_add.1 ht
      rcases mem_insert.1 hx with rfl | hx
      · rcases mem_insert.1 hy with rfl | hy
        · simpa using mem_resid.2 ⟨0, h.nb.lq.ld.h0A, by simp⟩
        · rw [zero_add]; exact mem_resid.2 ⟨y, (mem_filter.1 hy).1, rfl⟩
      · obtain ⟨hx1, hx2, hx3⟩ := mem_filter.1 hx
        rcases mem_insert.1 hy with rfl | hy
        · rw [add_zero]; exact mem_resid.2 ⟨x, hx1, rfl⟩
        · obtain ⟨hy1, hy2, hy3⟩ := mem_filter.1 hy
          exact h.across hx1 hx2 hx3 hy1 hy2 hy3 (hall x hx1 hx2 (by omega))
    · intro z hz
      have hzb := resid_bd (by omega) hz
      rcases hcover z hz with rfl | hzL | hzR
      · exact mem_resid.2 ⟨0 + 0, add_mem_add (mem_insert_self _ _) (mem_insert_self _ _), by simp⟩
      · exact mem_resid.2 ⟨z + 0, add_mem_add (mem_insert_of_mem hzL) (mem_insert_self _ _), by
          rw [add_zero, Int.emod_eq_of_lt hzb.1 hzb.2]⟩
      · exact mem_resid.2 ⟨0 + z, add_mem_add (mem_insert_self _ _) (mem_insert_of_mem hzR), by
          rw [zero_add, Int.emod_eq_of_lt hzb.1 hzb.2]⟩
  have hcard : ((insert 0 L).card : ℤ) + (insert 0 R).card = (resid A l).card + 1 := by
    have hunion : insert 0 L ∪ insert 0 R = resid A l := by
      apply subset_antisymm (union_subset hLA hRA)
      intro z hz
      rcases hcover z hz with rfl | hzL | hzR
      · exact mem_union_left _ (mem_insert_self _ _)
      · exact mem_union_left _ (mem_insert_of_mem hzL)
      · exact mem_union_right _ (mem_insert_of_mem hzR)
    have hinter : insert 0 L ∩ insert 0 R = {0} := by
      ext z
      simp only [mem_inter, mem_insert, mem_singleton]
      constructor
      · rintro ⟨h1 | h1, h2 | h2⟩
        · exact h1
        · exact h1
        · exact h2
        · exfalso; have := (mem_filter.1 h1).2.2; have := (mem_filter.1 h2).2.1; omega
      · rintro rfl; exact ⟨Or.inl rfl, Or.inl rfl⟩
    have := card_union_add_card_inter (insert 0 L) (insert 0 R)
    rw [hunion, hinter, card_singleton] at this
    push_cast; omega
  exact hCS l m a b p q w A B h (insert 0 L) (insert 0 R) hLA hRA (mem_insert_self _ _)
    (mem_insert_self _ _) hLc hRc hsum hcard

/-- All outer with `A' ⊆ [0, w − 1]`: `ρ₂(A) ≤ 3`. -/
theorem outer_left (hall : ∀ x ∈ A, 1 ≤ x → x ≤ l - 1 → outerW w l A B x)
    (hR : ∀ y ∈ A, w < y → y ≤ l - 1 → False) : FewRuns A B m := by
  have hl := h.lpos; have hlm := h.nb.hl; have hm := h.nb.lq.ld.hm
  obtain ⟨hw3, hwl2, hiff⟩ := h.wf
  have hAb : ∀ x ∈ A, 0 ≤ x ∧ x ≤ l := fun x hx => h.nb.lq.ld.hA x hx
  have hwA := h.w_notA
  -- `A ∩ [0, l − 1] ⊆ [0, w − 1]`
  have hlow : ∀ x ∈ A, x ≤ l - 1 → x < w := by
    intro x hx hxl
    by_contra hc
    exact hR x hx (lt_of_le_of_ne (not_lt.1 hc) (fun e => hwA (e ▸ hx))) hxl
  -- (1) `w − 1 ∉ A`
  have hw1 : w - 1 ∉ A := by
    intro hA
    apply h.hw
    refine mem_resid.2 ⟨(w - 1) + m, h.nb.lq.ld.mem_T hA h.nb.lq.ld.hmB, ?_⟩
    rw [show w - 1 + m = w + l * 1 by omega, Int.add_mul_emod_self_left, Int.emod_eq_of_lt h.hw0 h.hwl]
  -- (2) no `x + y = w − 1` with `x, y ∈ A ∖ {0}`, `x, y ≤ l − 1`
  have hno : ∀ x ∈ A, ∀ y ∈ A, 1 ≤ x → 1 ≤ y → x ≤ l - 1 → y ≤ l - 1 → x + y ≠ w - 1 := by
    intro x hx y hy hx1 hy1 hx2 hy2 e
    exact hall x hx hx1 hx2 (by rw [show w + l - x = y + m by omega]; exact h.nb.lq.ld.mem_T hy h.nb.lq.ld.hmB)
  -- (3) `A'` and `w − 1 − A'` are disjoint in `[0, w − 1]`
  set A0 := A.filter (· ≤ l - 1)
  have hA0c : (A0.card : ℤ) = a - 1 := by
    have : A0 = A.erase l := by
      ext x; simp only [A0, mem_filter, mem_erase]
      constructor
      · rintro ⟨hx, hxl⟩; exact ⟨by omega, hx⟩
      · rintro ⟨hxl, hx⟩; exact ⟨hx, by have := hAb x hx; omega⟩
    rw [this, card_erase_of_mem h.nb.lq.ld.hlA]
    have := h.nb.lq.ld.hcA; have : 1 ≤ A.card := card_pos.2 ⟨0, h.nb.lq.ld.h0A⟩
    omega
  have hA0b : ∀ x ∈ A0, 0 ≤ x ∧ x ≤ w - 2 := by
    intro x hx
    obtain ⟨hxA, hxl⟩ := mem_filter.1 hx
    have := hAb x hxA; have := hlow x hxA hxl
    exact ⟨by omega, by
      by_contra hc
      exact hw1 (by rw [show w - 1 = x by omega]; exact hxA)⟩
  set S' := A0.image (fun x => w - 1 - x)
  have hdisj : Disjoint A0 S' := by
    rw [disjoint_left]
    intro x hx hxS
    obtain ⟨x', hx', e⟩ := mem_image.1 hxS
    obtain ⟨hxA, hxl⟩ := mem_filter.1 hx
    obtain ⟨hx'A, hx'l⟩ := mem_filter.1 hx'
    have := hAb x hxA; have := hAb x' hx'A
    by_cases hx0 : x = 0
    · exact hw1 (by rw [show w - 1 = x' by omega]; exact hx'A)
    · by_cases hx'0 : x' = 0
      · exact hw1 (by rw [show w - 1 = x by omega]; exact hxA)
      · exact hno x hxA x' hx'A (by omega) (by omega) hxl hx'l (by omega)
  have hsub : A0 ∪ S' ⊆ Ico 0 w := by
    intro x hx
    rcases mem_union.1 hx with hx | hx
    · have := hA0b x hx; exact mem_Ico.2 ⟨this.1, by omega⟩
    · obtain ⟨x', hx', rfl⟩ := mem_image.1 hx
      have := hA0b x' hx'; exact mem_Ico.2 ⟨by omega, by omega⟩
  have hc1 := card_le_card hsub
  rw [card_union_of_disjoint hdisj, card_image_of_injective _ (fun x y e => by simpa using e),
    Int.card_Ico] at hc1
  have hb1 := (h.nb.extra h.hbig).1
  have hba : b = a + 1 := by omega
  have hwl' : w = l - 2 := by omega
  have hpart : A0 ∪ S' = Ico 0 w := eq_of_subset_of_card_le hsub (by
    rw [card_union_of_disjoint hdisj, card_image_of_injective _ (fun x y e => by simpa using e),
      Int.card_Ico]; omega)
  -- (4) `l − 1 ∉ A' + A'`
  have hno2 : ∀ x ∈ A0, ∀ y ∈ A0, 1 ≤ x → 1 ≤ y → x + y ≠ l - 1 := by
    intro x hx y hy hx1 hy1 e
    obtain ⟨hxA, hxl⟩ := mem_filter.1 hx
    obtain ⟨hyA, hyl⟩ := mem_filter.1 hy
    have ho := hall x hxA hx1 hxl
    unfold outerW at ho
    have hHy : w + l - x - y ∉ B := fun hb => ho (by
      rw [show w + l - x = y + (w + l - x - y) by ring]; exact h.nb.lq.ld.mem_T hyA hb)
    have hnB : l - 1 ∉ resid B l := by
      rw [h.nb.mem_B' (by omega) (by omega)]
      rintro (hb | hb)
      · exact hHy (by rw [show w + l - x - y = l - 1 by omega]; exact hb)
      · omega
    have := (hiff (l - 1) (by omega) (by omega)).not.1 hnB
    rw [not_not, show w - (l - 1) = (w + 1) + l * (-1) by ring, Int.add_mul_emod_self_left,
      Int.emod_eq_of_lt (by omega) (by omega)] at this
    have := (h.memA' (by omega) (by omega)).1 this
    have := hlow _ this (by omega)
    omega
  -- (5) `x ≥ 2` in `A'` has `x − 2 ∈ A'`
  have hstep : ∀ x ∈ A0, 2 ≤ x → x - 2 ∈ A0 := by
    intro x hx hx2
    by_contra hn
    have hxb := hA0b x hx
    have : x - 2 ∈ A0 ∪ S' := by rw [hpart]; exact mem_Ico.2 ⟨by omega, by omega⟩
    rcases mem_union.1 this with h1 | h1
    · exact hn h1
    · obtain ⟨x'', hx'', e⟩ := mem_image.1 h1
      have := hA0b x'' hx''
      exact hno2 x hx x'' hx'' (by omega) (by omega) (by omega)
  -- (6) `ρ₂(A) ≤ 3`
  refine ⟨2, by norm_num, by omega, Or.inl ?_⟩
  apply zruns_le_three' A 2 0 1 l
  intro v hv hv2
  have := hAb v hv
  by_cases hvl : v ≤ l - 1
  · have hv0 : v ∈ A0 := mem_filter.2 ⟨hv, hvl⟩
    by_cases hv' : 2 ≤ v
    · exact absurd (mem_filter.1 (hstep v hv0 hv')).1 hv2
    · omega
  · right; right; omega

end N3

end BridgePlan.Finite
