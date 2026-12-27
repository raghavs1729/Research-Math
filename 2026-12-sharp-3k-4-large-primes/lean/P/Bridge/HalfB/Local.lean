import Mathlib

/-!
# Block `HalfB`: counting primitives for sums of high deficits (Lemma w8b-local, Prop. w8b-seam (8)–(10))

Abstract setting: two finite sets `H, H'` of nonnegative integers containing `0`, with maxima `t, t'`,
and a threshold `m` that is not a sum `H + H'`. `cnt H v = |H ∩ (v, ∞)|`, `ups H H' m` the number of
sums larger than `m`. The primitives below are the counting facts of the proof of (8) in
Proposition w8b-seam and of Lemma w8b-local (w8b-s4.tex); `local_tails` is Lemma w8b-local.
-/

open Finset
open scoped Pointwise

namespace BridgePlan.HalfB.Local

/-- `|H ∩ (v, ∞)|`. -/
def cnt (H : Finset ℤ) (v : ℤ) : ℤ := (H.filter (fun w => v < w)).card

/-- Number of sums of `H + H'` larger than `m`. -/
def ups (H H' : Finset ℤ) (m : ℤ) : ℤ := ((H + H').filter (fun s => m < s)).card

variable {H H' : Finset ℤ} {t t' m : ℤ}

theorem cnt_nonneg (H : Finset ℤ) (v : ℤ) : 0 ≤ cnt H v := by unfold cnt; positivity

theorem ups_comm (H H' : Finset ℤ) (m : ℤ) : ups H H' m = ups H' H m := by
  unfold ups; rw [add_comm]

theorem cnt_anti (H : Finset ℤ) {u v : ℤ} (h : u ≤ v) : cnt H v ≤ cnt H u := by
  unfold cnt
  exact_mod_cast card_le_card fun w hw => by
    simp only [mem_filter] at hw ⊢; exact ⟨hw.1, by omega⟩

/-- Elements above `v` and at most `t`: at most `t − v`. -/
theorem cnt_le_width (ht : ∀ w ∈ H, w ≤ t) (v : ℤ) (hv : v ≤ t) : cnt H v ≤ t - v := by
  unfold cnt
  have : H.filter (fun w => v < w) ⊆ Icc (v + 1) t := fun w hw => by
    simp only [mem_filter] at hw; simp only [mem_Icc]; exact ⟨by omega, ht w hw.1⟩
  have h2 := card_le_card this
  simp only [Int.card_Icc] at h2
  omega

/-- Elements of a set of nonnegative integers: `cnt H (−1) = |H|`. -/
theorem cnt_neg_one (hH : ∀ w ∈ H, 0 ≤ w) : cnt H (-1) = H.card := by
  unfold cnt; congr 2; exact filter_true_of_mem fun w hw => by have := hH w hw; omega

/-- (P1) The elements `w > u` of `H` with `w + t' ≥ m` give sums `w + t' > m`. -/
theorem cnt_le_ups (ht' : t' ∈ H') (hm : m ∉ H + H') {u : ℤ} (hu : m ≤ u + 1 + t') :
    cnt H u ≤ ups H H' m := by
  unfold cnt ups
  exact_mod_cast card_le_card_of_injOn (fun w => w + t')
    (fun w hw => by
      simp only [coe_filter, Set.mem_ofPred_eq] at hw ⊢
      have hs : w + t' ∈ H + H' := add_mem_add hw.1 ht'
      refine ⟨hs, ?_⟩
      rcases lt_or_eq_of_le (show m ≤ w + t' by omega) with h | h
      · exact h
      · exact absurd (h ▸ hs) hm)
    (fun a _ b _ h => by simpa using h)

/-- (P1') The same with the roles of the two sets exchanged. -/
theorem cnt_le_ups' (ht : t ∈ H) (hm : m ∉ H + H') {u : ℤ} (hu : m ≤ u + 1 + t) :
    cnt H' u ≤ ups H H' m := by
  rw [ups_comm]; rw [add_comm] at hm; exact cnt_le_ups ht hm hu

/-- (P2) The two windows `(m − t' − 1, t]` of `H` and `(m − t − 1, t']` of `H'` reflect into each
other under `w ↦ m − w`; as `m ∉ H + H'` their counts add up to at most `t + t' + 1 − m`. -/
theorem pair_le (ht : ∀ w ∈ H, w ≤ t) (ht' : ∀ w ∈ H', w ≤ t') (hm : m ∉ H + H')
    (hle : m ≤ t + t' + 1) :
    cnt H (m - t' - 1) + cnt H' (m - t - 1) ≤ t + t' + 1 - m := by
  unfold cnt
  set A := H.filter (fun w => m - t' - 1 < w)
  set B := (H'.filter (fun w => m - t - 1 < w)).image (fun w => m - w)
  have hB : B.card = (H'.filter (fun w => m - t - 1 < w)).card :=
    card_image_of_injective _ (fun a b h => by simpa using h)
  have hdisj : Disjoint A B := by
    refine disjoint_left.2 fun a ha hb => ?_
    obtain ⟨w, hw, rfl⟩ := mem_image.1 hb
    simp only [A, mem_filter] at ha hw
    exact hm (by rw [show m = (m - w) + w by ring]; exact add_mem_add ha.1 hw.1)
  have hsub : A ∪ B ⊆ Icc (m - t') t := by
    intro a ha
    rcases mem_union.1 ha with ha | ha
    · simp only [A, mem_filter] at ha; simp only [mem_Icc]; exact ⟨by omega, ht a ha.1⟩
    · obtain ⟨w, hw, rfl⟩ := mem_image.1 ha
      simp only [mem_filter] at hw; have := ht' w hw.1
      simp only [mem_Icc]; constructor <;> omega
  have := card_le_card hsub
  rw [card_union_of_disjoint hdisj, hB, Int.card_Icc] at this
  omega

/-- (P3) Cauchy–Davenport over the integers for the sums above `m`: if `H'` has `r ≥ 1` elements
above `m` and `H` is nonnegative and nonempty, at least `|H| + r − 1` sums exceed `m`. -/
theorem cd_ups (hH : ∀ w ∈ H, 0 ≤ w) (hne : H.Nonempty) (hr : 1 ≤ cnt H' m) :
    (H.card : ℤ) + cnt H' m - 1 ≤ ups H H' m := by
  unfold cnt at hr ⊢; unfold ups
  set B := H'.filter (fun w => m < w)
  have hBne : B.Nonempty := by
    rw [← Finset.card_pos]; exact_mod_cast (show (0 : ℤ) < B.card by omega)
  have hcd := cauchy_davenport_add_of_linearOrder_isCancelAdd hne hBne
  have hsub : H + B ⊆ (H + H').filter (fun s => m < s) := by
    intro s hs
    obtain ⟨a, ha, b, hb, rfl⟩ := mem_add.1 hs
    simp only [B, mem_filter] at hb
    simp only [mem_filter]
    exact ⟨add_mem_add ha hb.1, by have := hH a ha; omega⟩
  have := card_le_card hsub
  omega

/-- (P4) Low elements of `H'` below `m` reflect into the gaps of `H`: `|H' ∩ [m − t, m)| ≤ t + 1 − |H|`
(`H ⊆ [0, t]`, `0 ∈ H`). Written with `cnt`: `cnt H' (m − t − 1) − cnt H' (m − 1) ≤ t + 1 − |H|`. -/
theorem low_le_gaps (hH : ∀ w ∈ H, 0 ≤ w) (ht : ∀ w ∈ H, w ≤ t) (ht0 : 0 ≤ t) (hm : m ∉ H + H') :
    cnt H' (m - t - 1) - cnt H' (m - 1) ≤ t + 1 - H.card := by
  unfold cnt
  set A := H'.filter (fun w => m - t - 1 < w)
  set A2 := H'.filter (fun w => m - 1 < w)
  set G := (A.filter (fun w => w ≤ m - 1)).image (fun w => m - w)
  have hA : A.card = (A.filter (fun w => w ≤ m - 1)).card + A2.card := by
    rw [← card_filter_add_card_filter_not (s := A) (fun w => w ≤ m - 1)]
    congr 1
    congr 1; ext w; simp only [A, A2, mem_filter]; constructor
    · rintro ⟨⟨h1, h2⟩, h3⟩; exact ⟨h1, by omega⟩
    · rintro ⟨h1, h2⟩; exact ⟨⟨h1, by omega⟩, by omega⟩
  have hG : G.card = (A.filter (fun w => w ≤ m - 1)).card :=
    card_image_of_injective _ (fun a b h => by simpa using h)
  have hdisj : Disjoint G H := by
    refine disjoint_left.2 fun a ha hb => ?_
    obtain ⟨w, hw, rfl⟩ := mem_image.1 ha
    simp only [A, mem_filter] at hw
    exact hm (by rw [show m = (m - w) + w by ring]; exact add_mem_add hb hw.1.1)
  have hsub : G ∪ H ⊆ Icc 0 t := by
    intro a ha
    rcases mem_union.1 ha with ha | ha
    · obtain ⟨w, hw, rfl⟩ := mem_image.1 ha
      have hw1 := (mem_filter.1 hw).2
      have hw2 := (mem_filter.1 (mem_filter.1 hw).1).2
      simp only [mem_Icc]; constructor <;> omega
    · simp only [mem_Icc]; exact ⟨hH a ha, ht a ha⟩
  have := card_le_card hsub
  rw [card_union_of_disjoint hdisj, hG, Int.card_Icc] at this
  omega

/-- (P5) Elements below `m` on both sides: `|H ∩ [0, m)| + |H' ∩ [0, m)| ≤ m + 1`, written
`(|H| − cnt H (m − 1)) + (|H'| − cnt H' (m − 1)) ≤ m + 1`. -/
theorem low_pair (hH : ∀ w ∈ H, 0 ≤ w) (hH' : ∀ w ∈ H', 0 ≤ w) (hm0 : 0 ≤ m) (hm : m ∉ H + H') :
    ((H.card : ℤ) - cnt H (m - 1)) + ((H'.card : ℤ) - cnt H' (m - 1)) ≤ m + 1 := by
  unfold cnt
  have e1 := card_filter_add_card_filter_not (s := H) (fun w => m - 1 < w)
  have e2 := card_filter_add_card_filter_not (s := H') (fun w => m - 1 < w)
  set A := H.filter (fun w => ¬ m - 1 < w)
  set B := (H'.filter (fun w => ¬ m - 1 < w)).image (fun w => m - w)
  have hB : B.card = (H'.filter (fun w => ¬ m - 1 < w)).card :=
    card_image_of_injective _ (fun a b h => by simpa using h)
  have hdisj : Disjoint A B := by
    refine disjoint_left.2 fun a ha hb => ?_
    obtain ⟨w, hw, rfl⟩ := mem_image.1 hb
    simp only [A, mem_filter] at ha hw
    exact hm (by rw [show m = (m - w) + w by ring]; exact add_mem_add ha.1 hw.1)
  have hsub : A ∪ B ⊆ Icc 0 m := by
    intro a ha
    rcases mem_union.1 ha with ha | ha
    · simp only [A, mem_filter] at ha; simp only [mem_Icc]; exact ⟨hH a ha.1, by omega⟩
    · obtain ⟨w, hw, rfl⟩ := mem_image.1 ha
      simp only [mem_filter] at hw; have := hH' w hw.1
      simp only [mem_Icc]; constructor <;> omega
  have := card_le_card hsub
  rw [card_union_of_disjoint hdisj, hB, Int.card_Icc] at this
  omega

/-- `m ∉ H` when `0 ∈ H'` and `m ∉ H + H'`; then `cnt H (m − 1) = cnt H m`. -/
theorem cnt_pred (h0 : (0 : ℤ) ∈ H') (hm : m ∉ H + H') : cnt H (m - 1) = cnt H m := by
  unfold cnt; congr 2; ext w; simp only [mem_filter]
  constructor
  · rintro ⟨hw, h⟩
    refine ⟨hw, lt_of_le_of_ne (by omega) fun he => hm ?_⟩
    rw [he, show w = w + 0 by ring]; exact add_mem_add hw h0
  · rintro ⟨hw, h⟩; exact ⟨hw, by omega⟩

/-- The data of Lemma w8b-local for one set. -/
structure Side (H : Finset ℤ) (t ω κ : ℤ) : Prop where
  zero_mem : (0 : ℤ) ∈ H
  nonneg : ∀ w ∈ H, 0 ≤ w
  t_mem : t ∈ H
  le_t : ∀ w ∈ H, w ≤ t
  om_le : ω ≤ 2 * H.card - 2
  om_path : ∀ v : ℤ, 0 ≤ v → v ≤ κ - 1 → ω ≤ v + 2 * cnt H v

/-- **Lemma w8b-local** (local tails): `ω + ω' ≤ m − 1 + 2Υ`. -/
theorem local_tails {ω ω' κ κ' : ℤ} (hS : Side H t ω κ) (hS' : Side H' t' ω' κ')
    (hm1 : 1 ≤ m) (hm : m ∉ H + H') (hα : 1 ≤ t + t' + 1 - m) (hκ : m - t' ≤ κ)
    (hκ' : m - t ≤ κ') : ω + ω' ≤ m - 1 + 2 * ups H H' m := by
  have htm : t ≠ m := fun h => hm (by rw [← h, show t = t + 0 by ring]; exact add_mem_add hS.t_mem hS'.zero_mem)
  have htm' : t' ≠ m := fun h => hm (by rw [← h, show t' = 0 + t' by ring]; exact add_mem_add hS.zero_mem hS'.t_mem)
  have hh : (1 : ℤ) ≤ H.card := by
    have := card_pos.2 ⟨_, hS.zero_mem⟩; omega
  have hh' : (1 : ℤ) ≤ H'.card := by
    have := card_pos.2 ⟨_, hS'.zero_mem⟩; omega
  rcases lt_or_gt_of_ne htm with h1 | h1 <;> rcases lt_or_gt_of_ne htm' with h2 | h2
  · -- `t, t' < m`
    have p1 := hS.om_path (m - t' - 1) (by omega) (by omega)
    have p2 := hS'.om_path (m - t - 1) (by omega) (by omega)
    have c1 := cnt_le_ups (H := H) hS'.t_mem hm (u := m - t' - 1) (by omega)
    have c2 := cnt_le_ups' (H' := H') hS.t_mem hm (u := m - t - 1) (by omega)
    have pr := pair_le hS.le_t hS'.le_t hm (by omega)
    omega
  · -- `t < m < t'`
    have p2 := hS'.om_path (m - t - 1) (by omega) (by omega)
    have c2 := cnt_le_ups' (H' := H') hS.t_mem hm (u := m - t - 1) (by omega)
    have lg := low_le_gaps hS.nonneg hS.le_t (hS.nonneg _ hS.t_mem) hm
    have cp := cnt_pred (H := H') (m := m) hS.zero_mem (by rw [add_comm]; exact hm)
    have hr : 1 ≤ cnt H' m := by
      unfold cnt; have : t' ∈ H'.filter (fun w => m < w) := mem_filter.2 ⟨hS'.t_mem, h2⟩
      have := card_pos.2 ⟨_, this⟩; omega
    have cd := cd_ups hS.nonneg ⟨_, hS.zero_mem⟩ hr
    have := hS.om_le
    omega
  · -- `t' < m < t`
    have p1 := hS.om_path (m - t' - 1) (by omega) (by omega)
    have c1 := cnt_le_ups (H := H) hS'.t_mem hm (u := m - t' - 1) (by omega)
    have hm' : m ∉ H' + H := by rw [add_comm]; exact hm
    have lg := low_le_gaps hS'.nonneg hS'.le_t (hS'.nonneg _ hS'.t_mem) hm'
    have cp := cnt_pred (H := H) (m := m) hS'.zero_mem hm
    have hr : 1 ≤ cnt H m := by
      unfold cnt; have : t ∈ H.filter (fun w => m < w) := mem_filter.2 ⟨hS.t_mem, h1⟩
      have := card_pos.2 ⟨_, this⟩; omega
    have cd := cd_ups hS'.nonneg ⟨_, hS'.zero_mem⟩ hr
    rw [ups_comm] at cd
    have := hS'.om_le
    omega
  · -- `t, t' > m`
    have lp := low_pair hS.nonneg hS'.nonneg (by omega) hm
    have cp := cnt_pred (H := H) (m := m) hS'.zero_mem hm
    have cp' := cnt_pred (H := H') (m := m) hS.zero_mem (by rw [add_comm]; exact hm)
    have hr : 1 ≤ cnt H m := by
      unfold cnt; have : t ∈ H.filter (fun w => m < w) := mem_filter.2 ⟨hS.t_mem, h1⟩
      have := card_pos.2 ⟨_, this⟩; omega
    have hr' : 1 ≤ cnt H' m := by
      unfold cnt; have : t' ∈ H'.filter (fun w => m < w) := mem_filter.2 ⟨hS'.t_mem, h2⟩
      have := card_pos.2 ⟨_, this⟩; omega
    have cd := cd_ups hS.nonneg ⟨_, hS.zero_mem⟩ hr'
    have cd' := cd_ups hS'.nonneg ⟨_, hS'.zero_mem⟩ hr
    rw [ups_comm] at cd'
    have := hS.om_le; have := hS'.om_le
    -- `2(h + h' − 2) ≤ (l + l') + 2 max(l, l') + 2(r + r') − 4`
    rcases le_total ((H.card : ℤ) - cnt H m) ((H'.card : ℤ) - cnt H' m) with e | e <;> omega

end BridgePlan.HalfB.Local
