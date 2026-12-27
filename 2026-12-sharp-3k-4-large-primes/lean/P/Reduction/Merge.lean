import Mathlib.Order.Interval.Set.LinearOrder
import Mathlib.Data.Finset.Card
import Mathlib.Order.CompleteLattice.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith

/-!
# Merging a finite union of closed intervals (used by B1.2b)

A finite family `s` of closed intervals `[x.1, x.2]` of `ℝ` has a *merged form*: a finite family `R`
of pairwise separated closed intervals with the same union, each right end of `R` a right end of
`s`, each interval of `s` inside one of `R` (`exists_merged`). Enlarging every interval of `s` at
its right end by `δ` below the gaps of `R` enlarges every interval of `R` by `δ`
(`biUnion_enlarge_eq`).
-/

open Set

namespace Reduction

/-- the merged form of a finite family of closed intervals -/
structure Merged (s R : Finset (ℝ × ℝ)) : Prop where
  le : ∀ x ∈ R, x.1 ≤ x.2
  union : (⋃ x ∈ R, Icc x.1 x.2) = ⋃ y ∈ s, Icc y.1 y.2
  sep : ∀ x ∈ R, ∀ y ∈ R, x ≠ y → x.2 < y.1 ∨ y.2 < x.1
  right : ∀ x ∈ R, ∃ y ∈ s, y.2 = x.2
  cover : ∀ y ∈ s, ∃ x ∈ R, x.1 ≤ y.1 ∧ y.2 ≤ x.2

theorem exists_merged (s : Finset (ℝ × ℝ)) (hs : ∀ y ∈ s, y.1 ≤ y.2) :
    ∃ R, Merged s R := by
  suffices H : ∀ n, ∀ s : Finset (ℝ × ℝ), s.card = n → (∀ y ∈ s, y.1 ≤ y.2) → ∃ R, Merged s R from
    H _ s rfl hs
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro s hn hs
  by_cases h : ∃ x ∈ s, ∃ y ∈ s, x ≠ y ∧ y.1 ≤ x.2 ∧ x.1 ≤ y.2
  · obtain ⟨x, hx, y, hy, hxy, h1, h2⟩ := h
    set z : ℝ × ℝ := (min x.1 y.1, max x.2 y.2) with hz
    have hyx : y ∈ s.erase x := Finset.mem_erase.2 ⟨hxy.symm, hy⟩
    have hcard : (insert z ((s.erase x).erase y)).card < n := by
      have := Finset.card_insert_le z ((s.erase x).erase y)
      rw [Finset.card_erase_of_mem hyx, Finset.card_erase_of_mem hx, hn] at this
      have : 2 ≤ n := by
        rw [← hn]
        exact Finset.one_lt_card.2 ⟨x, hx, y, hy, hxy⟩
      omega
    set s' := insert z ((s.erase x).erase y)
    have hs' : ∀ w ∈ s', w.1 ≤ w.2 := by
      intro w hw
      rcases Finset.mem_insert.1 hw with rfl | hw
      · exact le_trans (min_le_left _ _) ((hs x hx).trans (le_max_left _ _))
      · exact hs w (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hw))
    obtain ⟨R, hR⟩ := ih _ hcard s' rfl hs'
    have hzxy : Icc z.1 z.2 = Icc x.1 x.2 ∪ Icc y.1 y.2 := (Icc_union_Icc' h1 h2).symm
    refine ⟨R, hR.le, ?_, hR.sep, ?_, ?_⟩
    · rw [hR.union]
      ext w
      simp only [mem_iUnion, exists_prop]
      constructor
      · rintro ⟨v, hv, hw⟩
        rcases Finset.mem_insert.1 hv with rfl | hv
        · rw [hzxy] at hw
          rcases hw with hw | hw
          · exact ⟨x, hx, hw⟩
          · exact ⟨y, hy, hw⟩
        · exact ⟨v, Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hv), hw⟩
      · rintro ⟨v, hv, hw⟩
        by_cases hvx : v = x
        · subst hvx; exact ⟨z, Finset.mem_insert_self _ _, by rw [hzxy]; exact Or.inl hw⟩
        by_cases hvy : v = y
        · subst hvy; exact ⟨z, Finset.mem_insert_self _ _, by rw [hzxy]; exact Or.inr hw⟩
        exact ⟨v, Finset.mem_insert_of_mem (Finset.mem_erase.2 ⟨hvy, Finset.mem_erase.2 ⟨hvx, hv⟩⟩), hw⟩
    · intro r hr
      obtain ⟨v, hv, hvr⟩ := hR.right r hr
      rcases Finset.mem_insert.1 hv with rfl | hv
      · rcases max_choice x.2 y.2 with hm | hm
        · exact ⟨x, hx, by rw [← hvr]; exact hm.symm⟩
        · exact ⟨y, hy, by rw [← hvr]; exact hm.symm⟩
      · exact ⟨v, Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hv), hvr⟩
    · intro v hv
      by_cases hvx : v = x
      · subst hvx
        obtain ⟨r, hr, hr1, hr2⟩ := hR.cover z (Finset.mem_insert_self _ _)
        exact ⟨r, hr, hr1.trans (min_le_left _ _), (le_max_left _ _).trans hr2⟩
      by_cases hvy : v = y
      · subst hvy
        obtain ⟨r, hr, hr1, hr2⟩ := hR.cover z (Finset.mem_insert_self _ _)
        exact ⟨r, hr, hr1.trans (min_le_right _ _), (le_max_right _ _).trans hr2⟩
      exact hR.cover v (Finset.mem_insert_of_mem (Finset.mem_erase.2 ⟨hvy, Finset.mem_erase.2 ⟨hvx, hv⟩⟩))
  · push Not at h
    refine ⟨s, hs, rfl, fun x hx y hy hxy => ?_, fun x hx => ⟨x, hx, rfl⟩,
      fun y hy => ⟨y, hy, le_rfl, le_rfl⟩⟩
    by_contra hc
    push Not at hc
    exact absurd hc.2 (not_le.2 (h x hx y hy hxy hc.1))

/-- two merged intervals with a common point are equal -/
lemma Merged.eq_of_mem {s R : Finset (ℝ × ℝ)} (hR : Merged s R) {x x' : ℝ × ℝ} (hx : x ∈ R)
    (hx' : x' ∈ R) {t : ℝ} (ht : t ∈ Icc x.1 x.2) (ht' : t ∈ Icc x'.1 x'.2) : x = x' := by
  by_contra hne
  rcases hR.sep x hx x' hx' hne with h | h
  · linarith [ht.2, ht'.1]
  · linarith [ht.1, ht'.2]

/-- the cover map, made total -/
noncomputable def Merged.cov {s R : Finset (ℝ × ℝ)} (hR : Merged s R) (y : ℝ × ℝ) : ℝ × ℝ := by
  classical
  exact if h : y ∈ s then Classical.choose (hR.cover y h) else y

lemma Merged.cov_spec {s R : Finset (ℝ × ℝ)} (hR : Merged s R) {y : ℝ × ℝ} (hy : y ∈ s) :
    hR.cov y ∈ R ∧ (hR.cov y).1 ≤ y.1 ∧ y.2 ≤ (hR.cov y).2 := by
  classical
  unfold Merged.cov
  rw [dif_pos hy]
  exact Classical.choose_spec (hR.cover y hy)

lemma Merged.subset_image {s R : Finset (ℝ × ℝ)} (hR : Merged s R) : R ⊆ s.image hR.cov := by
  intro x hx
  have hx1 : x.1 ∈ ⋃ z ∈ R, Icc z.1 z.2 := mem_iUnion₂.2 ⟨x, hx, le_rfl, hR.le x hx⟩
  rw [hR.union] at hx1
  obtain ⟨y, hy, hy1⟩ := mem_iUnion₂.1 hx1
  obtain ⟨h1, h2, h3⟩ := hR.cov_spec hy
  refine Finset.mem_image.2 ⟨y, hy, hR.eq_of_mem h1 hx (t := x.1) ⟨by linarith [hy1.1], ?_⟩
    ⟨le_rfl, hR.le x hx⟩⟩
  linarith [hy1.2]

theorem Merged.card_le {s R : Finset (ℝ × ℝ)} (hR : Merged s R) : R.card ≤ s.card :=
  (Finset.card_le_card hR.subset_image).trans Finset.card_image_le

theorem Merged.card_lt {s R : Finset (ℝ × ℝ)} (hR : Merged s R) {y y' : ℝ × ℝ} (hy : y ∈ s)
    (hy' : y' ∈ s) (hne : y ≠ y') {t : ℝ} (ht : t ∈ Icc y.1 y.2) (ht' : t ∈ Icc y'.1 y'.2) :
    R.card < s.card := by
  classical
  refine (Finset.card_le_card hR.subset_image).trans_lt ?_
  refine lt_of_le_of_ne Finset.card_image_le fun heq => hne ?_
  have hinj := Finset.card_image_iff.1 heq
  apply hinj hy hy'
  obtain ⟨a1, a2, a3⟩ := hR.cov_spec hy
  obtain ⟨b1, b2, b3⟩ := hR.cov_spec hy'
  exact hR.eq_of_mem a1 b1 (t := t) ⟨by linarith [ht.1], by linarith [ht.2]⟩
    ⟨by linarith [ht'.1], by linarith [ht'.2]⟩

/-- enlarging at the right ends by `δ` below the gaps of the merged form -/
theorem biUnion_enlarge_eq {s R : Finset (ℝ × ℝ)} (hR : Merged s R) (hs : ∀ y ∈ s, y.1 ≤ y.2)
    {δ : ℝ} (hδ : 0 ≤ δ) :
    (⋃ y ∈ s, Icc y.1 (y.2 + δ)) = ⋃ x ∈ R, Icc x.1 (x.2 + δ) := by
  ext w
  simp only [mem_iUnion, exists_prop, mem_Icc]
  constructor
  · rintro ⟨y, hy, hw1, hw2⟩
    obtain ⟨x, hx, h1, h2⟩ := hR.cover y hy
    exact ⟨x, hx, h1.trans hw1, hw2.trans (by linarith)⟩
  · rintro ⟨x, hx, hw1, hw2⟩
    by_cases hwx : w ≤ x.2
    · have : w ∈ ⋃ x ∈ R, Icc x.1 x.2 := mem_iUnion₂.2 ⟨x, hx, hw1, hwx⟩
      rw [hR.union] at this
      obtain ⟨y, hy, hy1, hy2⟩ := mem_iUnion₂.1 this
      exact ⟨y, hy, hy1, by linarith⟩
    · push Not at hwx
      obtain ⟨y, hy, hyx⟩ := hR.right x hx
      exact ⟨y, hy, by linarith [hs y hy], by linarith⟩

end Reduction
