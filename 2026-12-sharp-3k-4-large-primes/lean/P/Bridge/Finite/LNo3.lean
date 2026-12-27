import P.Bridge.Finite.LNoBasic

/-!
# Lemma L, no neighbour, `l = m − 1`, step (iii): `D'` misses `w`, no interior duplication
(w4b l.1102–1139)

For `x ∈ A ∩ [1, l − 1]` the class `w − x` has exactly one representative in `T`; `x` is *outer* if
the hole is `w + l − x`. Mixed identity: outer `x`, inner `y` have `x + y mod l ∈ A'`. Hence mixed
labels give a critical splitting of `A'` (`CritSplitHyp`, Kemperman's theorem in the source). If
all `x` are inner, the residues missed by `T` modulo `p = 2l − 1` lie in `w − [0, l − 1]`: the cover.
-/

open Finset
open scoped Pointwise

namespace BridgePlan.Finite

set_option linter.unusedSectionVars false

namespace N3

variable {l m a b p q w : ℤ} {A B : Finset ℤ} (h : N3 l m a b p q w A B)
include h

/-- **Mixed identity.** -/
theorem mixed {x y : ℤ} (hx : x ∈ A) (hx1 : 1 ≤ x) (hx2 : x ≤ l - 1) (hy : y ∈ A) (hy1 : 1 ≤ y)
    (hy2 : y ≤ l - 1) (ho : outerW w l A B x) (hin : ¬ outerW w l A B y) :
    (x + y) % l ∈ resid A l := by
  have hl := h.lpos; have hlm := h.nb.hl
  obtain ⟨hw3, hwl2, hiff⟩ := h.wf
  have hyw : y ≠ w := fun e => h.w_notA (e ▸ hy)
  have hxw : x ≠ w := fun e => h.w_notA (e ▸ hx)
  unfold outerW at ho hin; push Not at hin
  have hyhole := (h.hole hy hy1 hy2).1 hin
  -- it suffices that the class of `w − x − y` is not in `B'`
  suffices hs : (w - (x + y)) % l ∉ resid B l by
    have := (hiff _ (Int.emod_nonneg _ (by omega)) (Int.emod_lt_of_pos _ (by omega))).not.1 hs
    rw [not_not, sub_sub_emod'] at this; exact this
  have key : ∀ H u, H ∉ A + B → u ∈ A → 0 ≤ H - u → H - u ≤ l - 1 → H - u ≠ 1 →
      l ∣ (H - u) - (w - (x + y)) → (w - (x + y)) % l ∉ resid B l := by
    intro H u hH hu h0 h1 hne hd
    have hHu : H - u ∉ B := fun hb => hH (by rw [show H = u + (H - u) by ring]; exact h.nb.lq.ld.mem_T hu hb)
    have e : (w - (x + y)) % l = H - u := by
      have := emod_eq_of_dvd (m := l) (s := w - (x + y)) (r := H - u) h0 (by omega) (by
        rw [show w - (x + y) - (H - u) = -((H - u) - (w - (x + y))) by ring, dvd_neg]; exact hd)
      exact this
    rw [e, h.nb.mem_B' h0 (by omega)]
    tauto
  by_cases hc1 : w < x + y ∧ x + y ≤ w + l
  · by_cases hex : x + y = w + l - 1
    · exfalso
      have hyw' : ¬ y < w := by omega
      rw [if_neg hyw'] at hyhole
      exact hyhole (by rw [show w - y + 2 * l = x + m by omega]; exact h.nb.lq.ld.mem_T hx h.nb.lq.ld.hmB)
    · exact key (w + l - x) y ho hy (by omega) (by omega) (by omega) ⟨1, by ring⟩
  · by_cases hc2 : x + y ≤ w
    · have hyw' : y < w := by omega
      rw [if_pos hyw'] at hyhole
      by_cases hex : x + y = w - 1
      · exfalso
        exact ho (by rw [show w + l - x = y + m by omega]; exact h.nb.lq.ld.mem_T hy h.nb.lq.ld.hmB)
      · exact key (w - y) x hyhole hx (by omega) (by omega) (by omega) ⟨0, by ring⟩
    · have hyw' : ¬ y < w := by omega
      rw [if_neg hyw'] at hyhole
      exact key (w - y + 2 * l) x hyhole hx (by omega) (by omega) (by omega) ⟨2, by ring⟩

/-- **All inner**: the cover. -/
theorem cover_inner (hall : ∀ x ∈ A, 1 ≤ x → x ≤ l - 1 → ¬ outerW w l A B x) :
    ∃ w' : ℤ, ∀ s : ℤ, s % p ∉ resid (A + B) p → ∃ j, 0 ≤ j ∧ j ≤ l - 1 ∧ (w' - j - s) % p = 0 := by
  have hl := h.lpos; have hlm := h.nb.hl; have hp := h.nb.lq.ld.hp
  obtain ⟨hw3, hwl2, hiff⟩ := h.wf
  refine ⟨w, fun s hs => ?_⟩
  set r := s % p
  have hr0 : 0 ≤ r := Int.emod_nonneg _ (by omega)
  have hrp : r < p := Int.emod_lt_of_pos _ (by omega)
  have hrT : r ∉ A + B := fun hT => hs (mem_resid.2 ⟨r, hT, Int.emod_eq_of_lt hr0 hrp⟩)
  have hds : p ∣ s - r := dvd_sub_emod p s
  suffices hj : ∃ j, 0 ≤ j ∧ j ≤ l - 1 ∧ p ∣ w - j - r by
    obtain ⟨j, h0, h1, hd⟩ := hj
    refine ⟨j, h0, h1, Int.emod_eq_zero_of_dvd ?_⟩
    rw [show w - j - s = (w - j - r) - (s - r) by ring]; exact dvd_sub hd hds
  have hT0 : ∀ y ∈ B, y ∈ A + B := fun y hy => by simpa using h.nb.lq.ld.mem_T h.nb.lq.ld.h0A hy
  have hTl : ∀ y ∈ B, y + l ∈ A + B := fun y hy => by
    rw [show y + l = l + y by ring]; exact h.nb.lq.ld.mem_T h.nb.lq.ld.hlA hy
  -- the class of `r`
  set c := r % l
  have hc0 : 0 ≤ c := Int.emod_nonneg _ (by omega)
  have hcl : c < l := Int.emod_lt_of_pos _ (by omega)
  have hrc : r = c ∨ r = c + l := by
    have hd : l ∣ r - c := dvd_sub_emod l r
    obtain ⟨k, hk⟩ := hd
    have : k = 0 ∨ k = 1 := by
      have : 0 ≤ k := by by_contra hc; push Not at hc; nlinarith
      have : k ≤ 1 := by by_contra hc; push Not at hc; nlinarith
      omega
    rcases this with rfl | rfl
    · left; linarith
    · right; linarith
  by_cases hcw : c = w
  · rcases hrc with e | e
    · exact ⟨0, le_rfl, by omega, ⟨0, by omega⟩⟩
    · exact ⟨l - 1, by omega, le_rfl, ⟨-1, by omega⟩⟩
  by_cases hcB : c ∈ resid B l
  · rw [h.nb.mem_B' hc0 hcl] at hcB
    rcases hcB with hcB | hc1
    · exfalso
      rcases hrc with e | e
      · exact hrT (e ▸ hT0 c hcB)
      · exact hrT (e ▸ hTl c hcB)
    · rcases hrc with e | e
      · exact ⟨w - 1, by omega, by omega, ⟨0, by omega⟩⟩
      · exfalso; apply hrT; rw [e, hc1, show 1 + l = m by omega]; exact hT0 m h.nb.lq.ld.hmB
  · -- `c = w − x` for `x ∈ A' ∖ {0}`
    have hxA : (w - c) % l ∈ resid A l := by
      have := (hiff c hc0 hcl).not.1 hcB; rwa [not_not] at this
    set x := (w - c) % l
    have hx0 : 0 ≤ x := Int.emod_nonneg _ (by omega)
    have hxl : x < l := Int.emod_lt_of_pos _ (by omega)
    have hxne : x ≠ 0 := by
      intro e
      have hd : l ∣ w - c := Int.dvd_of_emod_eq_zero e
      exact hcw (eq_of_dvd_of_bounds h.hw0 h.hwl hc0 hcl hd).symm
    have hxA' : x ∈ A := (h.memA' (by omega) (by omega)).1 hxA
    have hcx : c = (w - x) % l := by
      rw [sub_sub_emod', Int.emod_eq_of_lt hc0 hcl]
    have hin := hall x hxA' (by omega) (by omega)
    unfold outerW at hin; push Not at hin
    have hhole := (h.hole hxA' (by omega) (by omega)).1 hin
    have hxw : x ≠ w := fun e => h.w_notA (e ▸ hxA')
    by_cases hxlt : x < w
    · rw [if_pos hxlt] at hhole
      rw [Int.emod_eq_of_lt (by omega) (by omega)] at hcx
      rcases hrc with e | e
      · exact ⟨x, by omega, by omega, ⟨0, by omega⟩⟩
      · exfalso; apply hrT; rw [e, hcx, show w - x + l = w + l - x by ring]; exact hin
    · rw [if_neg hxlt] at hhole
      rw [emod_eq_of_dvd (r := w - x + l) (by omega) (by omega) ⟨-1, by ring⟩] at hcx
      rcases hrc with e | e
      · exfalso; apply hrT; rw [e, hcx, show w - x + l = w + l - x by ring]; exact hin
      · exact ⟨x - 1, by omega, by omega, ⟨-1, by omega⟩⟩

/-- Labels: all inner or all outer. -/
theorem labels (hCS : CritSplitHyp) :
    (∀ x ∈ A, 1 ≤ x → x ≤ l - 1 → ¬ outerW w l A B x) ∨
      (∀ x ∈ A, 1 ≤ x → x ≤ l - 1 → outerW w l A B x) := by
  by_contra hc
  push Not at hc
  obtain ⟨⟨x0, hx0, hx01, hx02, hox⟩, ⟨y0, hy0, hy01, hy02, hiy⟩⟩ := hc
  have hl := h.lpos
  set O := A.filter (fun x => 1 ≤ x ∧ x ≤ l - 1 ∧ outerW w l A B x)
  set I := A.filter (fun x => 1 ≤ x ∧ x ≤ l - 1 ∧ ¬ outerW w l A B x)
  have hOA : insert 0 O ⊆ resid A l := by
    intro z hz
    rcases mem_insert.1 hz with rfl | hz
    · exact mem_resid.2 ⟨0, h.nb.lq.ld.h0A, by simp⟩
    · obtain ⟨hz1, hz2, hz3, -⟩ := mem_filter.1 hz; exact (h.memA' hz2 hz3).2 hz1
  have hIA : insert 0 I ⊆ resid A l := by
    intro z hz
    rcases mem_insert.1 hz with rfl | hz
    · exact mem_resid.2 ⟨0, h.nb.lq.ld.h0A, by simp⟩
    · obtain ⟨hz1, hz2, hz3, -⟩ := mem_filter.1 hz; exact (h.memA' hz2 hz3).2 hz1
  have hx0O : x0 ∈ O := mem_filter.2 ⟨hx0, hx01, hx02, hox⟩
  have hy0I : y0 ∈ I := mem_filter.2 ⟨hy0, hy01, hy02, hiy⟩
  have h0O : (0 : ℤ) ∉ O := fun h0 => by have := (mem_filter.1 h0).2.1; omega
  have h0I : (0 : ℤ) ∉ I := fun h0 => by have := (mem_filter.1 h0).2.1; omega
  have hOc : 2 ≤ (insert 0 O).card := by
    rw [card_insert_of_notMem h0O]; have := card_pos.2 ⟨x0, hx0O⟩; omega
  have hIc : 2 ≤ (insert 0 I).card := by
    rw [card_insert_of_notMem h0I]; have := card_pos.2 ⟨y0, hy0I⟩; omega
  have hsum : resid (insert 0 O + insert 0 I) l = resid A l := by
    apply subset_antisymm
    · intro s hs
      obtain ⟨t, ht, rfl⟩ := mem_resid.1 hs
      obtain ⟨x, hx, y, hy, rfl⟩ := mem_add.1 ht
      rcases mem_insert.1 hx with rfl | hx
      · rcases mem_insert.1 hy with rfl | hy
        · simpa using mem_resid.2 ⟨0, h.nb.lq.ld.h0A, by simp⟩
        · obtain ⟨hy1, hy2, hy3, -⟩ := mem_filter.1 hy
          rw [zero_add]; exact mem_resid.2 ⟨y, hy1, rfl⟩
      · obtain ⟨hx1, hx2, hx3, hx4⟩ := mem_filter.1 hx
        rcases mem_insert.1 hy with rfl | hy
        · rw [add_zero]; exact mem_resid.2 ⟨x, hx1, rfl⟩
        · obtain ⟨hy1, hy2, hy3, hy4⟩ := mem_filter.1 hy
          exact h.mixed hx1 hx2 hx3 hy1 hy2 hy3 hx4 hy4
    · intro z hz
      have hzb := resid_bd (by omega) hz
      by_cases hz0 : z = 0
      · exact mem_resid.2 ⟨0 + 0, add_mem_add (mem_insert_self _ _) (mem_insert_self _ _), by
          rw [hz0]; simp⟩
      · have hzA := (h.memA' (by omega) (by omega)).1 hz
        by_cases hoz : outerW w l A B z
        · exact mem_resid.2 ⟨z + 0, add_mem_add (mem_insert_of_mem (mem_filter.2
            ⟨hzA, by omega, by omega, hoz⟩)) (mem_insert_self _ _), by
            rw [add_zero, Int.emod_eq_of_lt hzb.1 hzb.2]⟩
        · exact mem_resid.2 ⟨0 + z, add_mem_add (mem_insert_self _ _) (mem_insert_of_mem
            (mem_filter.2 ⟨hzA, by omega, by omega, hoz⟩)), by
            rw [zero_add, Int.emod_eq_of_lt hzb.1 hzb.2]⟩
  have hcard : ((insert 0 O).card : ℤ) + (insert 0 I).card = (resid A l).card + 1 := by
    have hunion : insert 0 O ∪ insert 0 I = resid A l := by
      apply subset_antisymm (union_subset hOA hIA)
      intro z hz
      have hzb := resid_bd (by omega) hz
      by_cases hz0 : z = 0
      · rw [hz0]; exact mem_union_left _ (mem_insert_self _ _)
      · have hzA := (h.memA' (by omega) (by omega)).1 hz
        by_cases hoz : outerW w l A B z
        · exact mem_union_left _ (mem_insert_of_mem (mem_filter.2 ⟨hzA, by omega, by omega, hoz⟩))
        · exact mem_union_right _ (mem_insert_of_mem (mem_filter.2 ⟨hzA, by omega, by omega, hoz⟩))
    have hinter : insert 0 O ∩ insert 0 I = {0} := by
      ext z
      simp only [mem_inter, mem_insert, mem_singleton]
      constructor
      · rintro ⟨h1 | h1, h2 | h2⟩
        · exact h1
        · exact h1
        · exact h2
        · exact absurd (mem_filter.1 h2).2.2.2 (by have := (mem_filter.1 h1).2.2.2; tauto)
      · rintro rfl; exact ⟨Or.inl rfl, Or.inl rfl⟩
    have := card_union_add_card_inter (insert 0 O) (insert 0 I)
    rw [hunion, hinter, card_singleton] at this
    push_cast; omega
  exact hCS l m a b p q w A B h (insert 0 O) (insert 0 I) hOA hIA (mem_insert_self _ _)
    (mem_insert_self _ _) hOc hIc hsum hcard

end N3

end BridgePlan.Finite
