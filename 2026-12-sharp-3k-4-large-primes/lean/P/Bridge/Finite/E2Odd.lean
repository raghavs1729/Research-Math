import P.Bridge.Finite.E2OddCore

/-! # Lemma E2, Step 3: `q` odd gives `ρ₁(B) ≤ 3` -/

open Finset
open scoped Pointwise

namespace BridgePlan.Finite

set_option linter.unusedSectionVars false

namespace E2P

variable {m α q : ℤ} {W : Finset ℤ} (h : E2P m α q W)
include h

theorem odd_bounds (hodd : q % 2 = 1) : 3 ≤ q ∧ q ≤ m - 3 ∧ q - 1 ∉ W ∧ q + 1 ∉ W := by
  have hq1 := h.q1; have hq2 := h.q2; have hm := h.hm; have hev := h.even
  have r1 := (h.refl_odd hodd 1).1 ((inR_lt (by norm_num) (by omega)).2 h.h1)
  have r2 := (h.refl_odd hodd (m - 1)).1 ((inR_lt (by omega) (by omega)).2 h.hm1)
  have hq3 : q ≠ 1 := by
    intro e; apply r1; rw [e]; exact (inR_lt le_rfl (by omega)).2 h.h0
  have hqm : q ≠ m - 1 := by
    intro e; apply r2; rw [e, sub_self]; exact (inR_lt le_rfl (by omega)).2 h.h0
  refine ⟨by omega, by omega, ?_, ?_⟩
  · rwa [inR_lt (by omega) (by omega)] at r1
  · rwa [inR_neg (by omega) (by omega), show q - (m - 1) + m = q + 1 by ring] at r2

theorem odd_inner (hodd : q % 2 = 1) (hin : q + 1 + m ∉ W.erase α + W) : zruns W 1 ≤ 3 := by
  have hq2 := h.q2; have hm := h.hm
  obtain ⟨hq3, hqm3, hqm1, hqp1⟩ := h.odd_bounds hodd
  have hsr := fun {s : ℤ} (h0 : 0 ≤ s) (hs : s ≤ q) => h.srefl_odd hodd h0 hs
  have c1 : ∀ w ∈ W, q + 2 ≤ w → (w - 1 ∈ W ∨ (w = α ∧ 2 * α = q + 1 + m)) := by
    intro w hw h1
    have hwm := (h.mem_le hw).2
    obtain ⟨r1, r2⟩ := h.hole_rule hin hw
    have key : q + 1 + m - w ∉ W → w - 1 ∈ W := by
      intro hn
      have := (h.refl_odd hodd (q + 1 + m - w)).not.1 (by rwa [inR_lt (by omega) (by omega)])
      push Not at this
      rwa [show q - (q + 1 + m - w) = w - 1 - m by ring, inR_neg (by omega) (by omega),
        show w - 1 - m + m = w - 1 by ring] at this
    rcases r1 with r1 | r1
    · left; exact key r1
    · by_cases hwα : w = α
      · right; exact ⟨hwα, by omega⟩
      · left; exact key (r2 hwα)
  have hF : (W.filter (q < ·)).Nonempty := ⟨m - 1, mem_filter.2 ⟨h.hm1, by omega⟩⟩
  set w0 := (W.filter (q < ·)).min' hF with hw0
  have hw0F := min'_mem _ hF
  rw [← hw0, mem_filter] at hw0F
  have hmin : ∀ w ∈ W, q < w → w0 ≤ w := fun w hw h1 => by
    have := min'_le (W.filter (q < ·)) w (mem_filter.2 ⟨hw, h1⟩); rwa [← hw0] at this
  have hw02 : q + 2 ≤ w0 := by
    rcases (show w0 = q + 1 ∨ q + 2 ≤ w0 by omega) with e | e
    · exact absurd (e ▸ hw0F.1) hqp1
    · exact e
  obtain ⟨hw0α, hα2⟩ : w0 = α ∧ 2 * α = q + 1 + m := by
    rcases c1 w0 hw0F.1 hw02 with h3 | h3
    · have := hmin _ h3 (by omega); omega
    · exact h3
  have hαq : q < α := hw0α ▸ hw0F.2
  have hgapU : ∀ w ∈ W, q < w → α ≤ w := fun w hw h1 => hw0α ▸ hmin w hw h1
  have hup : ∀ t, α ≤ t → t ≤ m → t ∈ W := by
    apply Icc_sub_of_down W m α h.hmm
    intro w hw h1 h2
    rcases c1 w hw (by omega) with h3 | h3
    · exact h3
    · omega
  -- `g` and `k`
  have hG : ((Icc 0 q).filter (· ∉ W)).Nonempty :=
    ⟨q, mem_filter.2 ⟨mem_Icc.2 ⟨by omega, le_rfl⟩, h.q_notin⟩⟩
  set g := ((Icc 0 q).filter (· ∉ W)).min' hG with hg
  have hgF := min'_mem _ hG
  rw [← hg, mem_filter, mem_Icc] at hgF
  have hlow : ∀ t, 0 ≤ t → t ≤ g - 1 → t ∈ W := by
    intro t h0 h1; by_contra hc
    have := min'_le ((Icc 0 q).filter (· ∉ W)) t (mem_filter.2 ⟨mem_Icc.2 ⟨h0, by omega⟩, hc⟩)
    rw [← hg] at this; omega
  have hg2 : 2 ≤ g := by
    by_contra hc
    rcases (show g = 0 ∨ g = 1 by omega) with e | e
    · exact hgF.2 (e ▸ h.h0)
    · exact hgF.2 (e ▸ h.h1)
  have hhigh : ∀ w ∈ W, q < w → w + 1 ∉ W → w = m := by
    intro w hw h1 hn
    have := hgapU w hw h1
    have hwm := (h.mem_le hw).2
    by_contra hc
    exact hn (hup (w + 1) (by omega) (by omega))
  by_cases hK : (W.filter (fun w => g < w ∧ w ≤ q)).Nonempty
  swap
  · apply zruns_le_three _ 1 (g - 1) m m
    intro w hw hn
    have hw0 := (h.mem_le hw).1
    rcases lt_or_ge q w with h1 | h1
    · right; left; exact hhigh w hw h1 hn
    · left
      rcases lt_trichotomy w g with h2 | h2 | h2
      · by_contra hc; exact hn (hlow (w + 1) (by omega) (by omega))
      · exact absurd (h2 ▸ hw) hgF.2
      · exact absurd ⟨w, mem_filter.2 ⟨hw, h2, h1⟩⟩ hK
  set k := (W.filter (fun w => g < w ∧ w ≤ q)).min' hK with hk
  have hkF := min'_mem _ hK
  rw [← hk, mem_filter] at hkF
  have hkmin : ∀ w ∈ W, g < w → w ≤ q → k ≤ w := fun w hw h1 h2 => by
    have := min'_le (W.filter (fun w => g < w ∧ w ≤ q)) w (mem_filter.2 ⟨hw, h1, h2⟩)
    rwa [← hk] at this
  have hgap : ∀ s, g ≤ s → s ≤ k - 1 → s ∉ W := by
    intro s h1 h2 hs
    rcases lt_or_eq_of_le h1 with h1 | rfl
    · have := hkmin s hs h1 (by omega); omega
    · exact hgF.2 hs
  rcases lt_or_ge (2 * k) q with hkq | hkq
  · exact (h.odd_core hodd hαq hα2 hup g k hg2 hkF.2.1 hkq hlow hgap hkF.1).elim
  have hkq' : q < 2 * k := by omega
  -- `S = [0, g−1] ∪ [k, q − g]`
  have hmid : ∀ t, k ≤ t → t ≤ q - g → t ∈ W := by
    intro t h1 h2
    have hs := hgap (q - t) (by omega) (by omega)
    by_contra hc
    exact hs ((hsr (s := q - t) (by omega) (by omega)).2 (by rwa [show q - (q - t) = t by ring]))
  have htop : ∀ t, q - g + 1 ≤ t → t ≤ q → t ∉ W := by
    intro t h1 h2 ht
    have hs := hlow (q - t) (by omega) (by omega)
    exact (hsr (s := q - t) (by omega) (by omega)).1 hs (by rwa [show q - (q - t) = t by ring])
  apply zruns_le_three _ 1 (g - 1) (q - g) m
  intro w hw hn
  have hw0 := (h.mem_le hw).1
  rcases lt_or_ge q w with h1 | h1
  · right; right; exact hhigh w hw h1 hn
  rcases lt_trichotomy w g with h2 | h2 | h2
  · left; by_contra hc; exact hn (hlow (w + 1) (by omega) (by omega))
  · exact absurd (h2 ▸ hw) hgF.2
  · right; left
    have := hkmin w hw h2 h1
    by_contra hc
    rcases lt_or_ge w (q - g) with h3 | h3
    · exact hn (hmid (w + 1) (by omega) (by omega))
    · exact htop w (by omega) h1 hw

/-- **Step 3**: for `q` odd, `ρ₁(B) ≤ 3`. -/
theorem odd_main (hodd : q % 2 = 1) : zruns W 1 ≤ 3 := by
  have hq2 := h.q2; have hm := h.hm; have hev := h.even
  obtain ⟨hq3, hqm3, hqm1, hqp1⟩ := h.odd_bounds hodd
  by_cases hin : q + 1 + m ∉ W.erase α + W
  · exact h.odd_inner hodd hin
  push Not at hin
  have hout : q + 1 ∉ W.erase α + W := fun h' =>
    (h.hole1 (q + 1) (by omega) (by omega) hqp1 (by omega)).1 h' hin
  by_cases hin1 : q - 1 ∉ W.erase α + W
  · have h' := h.reflect h.q1
    have := h'.odd_inner (by omega) (by
      intro hc
      apply hin1
      have e := (E1P.mem_rf_add (m := m) (X := W.erase α) (Y := W)).1 (by rwa [E1P.rf_erase])
      rwa [show 2 * m - (m - q + 1 + m) = q - 1 by ring] at e)
    rwa [E1P.zruns_rf] at this
  push Not at hin1
  have hout1 : q - 1 + m ∉ W.erase α + W :=
    (h.hole1 (q - 1) (by omega) (by omega) hqm1 (by omega)).1 hin1
  -- both outer
  have up : ∀ w ∈ W, q < w → w < m → w ≠ α → w + 1 ∈ W := by
    intro w hw h1 h2 hwα
    have hn := (h.hole_rule hout1 hw).2 hwα
    have := (h.refl_odd hodd (q - 1 + m - w)).not.1 (by rwa [inR_lt (by omega) (by omega)])
    push Not at this
    rw [show q - (q - 1 + m - w) = w + 1 - m by ring] at this
    rcases lt_or_eq_of_le (show w + 1 - m ≤ 0 by omega) with e | e
    · rwa [inR_neg (by omega) e, show w + 1 - m + m = w + 1 by ring] at this
    · rw [show w + 1 = m by omega]; exact h.hmm
  have down : ∀ w ∈ W, 0 < w → w < q → w ≠ α → w - 1 ∈ W := by
    intro w hw h1 h2 hwα
    have hn := (h.hole_rule hout hw).2 hwα
    have := (h.refl_odd hodd (q + 1 - w)).not.1 (by rwa [inR_lt (by omega) (by omega)])
    push Not at this
    rwa [show q - (q + 1 - w) = w - 1 by ring, inR_lt (by omega) (by omega)] at this
  rw [zruns_split W q h.q_notin]
  have hlo : zruns (W.filter (· < q)) 1 ≤ ({0, α} : Finset ℤ).card := by
    apply zruns_le_card_starts
    intro w hw hn
    rw [mem_filter] at hw
    have hw0 := (h.mem_le hw.1).1
    by_contra hc
    simp only [mem_insert, mem_singleton, not_or] at hc
    exact hn (mem_filter.2 ⟨down w hw.1 (by omega) hw.2 hc.2, by omega⟩)
  have hhi : zruns (W.filter (q < ·)) 1 ≤ ({m, α} : Finset ℤ).card := by
    apply zruns_le_of_ends
    intro w hw hn
    rw [mem_filter] at hw
    have hwm := (h.mem_le hw.1).2
    by_contra hc
    simp only [mem_insert, mem_singleton, not_or] at hc
    exact hn (mem_filter.2 ⟨up w hw.1 hw.2 (by omega) hc.2, by omega⟩)
  have hαq : α ≠ q := fun e => h.q_notin (e ▸ h.αW)
  rcases lt_or_gt_of_ne hαq with hα | hα
  · -- `α < q`: the high part has only the end `m`
    have hhi' : zruns (W.filter (q < ·)) 1 ≤ ({m} : Finset ℤ).card := by
      apply zruns_le_of_ends
      intro w hw hn
      rw [mem_filter] at hw
      have hwm := (h.mem_le hw.1).2
      by_contra hc
      simp only [mem_singleton] at hc
      exact hn (mem_filter.2 ⟨up w hw.1 hw.2 (by omega) (by omega), by omega⟩)
    have := card_le_two (a := (0 : ℤ)) (b := α)
    simp only [card_singleton] at hhi'
    omega
  · have hlo' : zruns (W.filter (· < q)) 1 ≤ ({0} : Finset ℤ).card := by
      apply zruns_le_card_starts
      intro w hw hn
      rw [mem_filter] at hw
      have hw0 := (h.mem_le hw.1).1
      by_contra hc
      simp only [mem_singleton] at hc
      exact hn (mem_filter.2 ⟨down w hw.1 (by omega) hw.2 (by omega), by omega⟩)
    have := card_le_two (a := m) (b := α)
    simp only [card_singleton] at hlo'
    omega

end E2P

end BridgePlan.Finite
