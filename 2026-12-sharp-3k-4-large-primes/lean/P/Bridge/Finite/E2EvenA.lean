import P.Bridge.Finite.E2EvenBasic

/-! # Lemma E2, Step 4(a): `q` even, `α = m − 1` -/

open Finset
open scoped Pointwise

namespace BridgePlan.Finite

set_option linter.unusedSectionVars false

namespace E2P

variable {m α q : ℤ} {W : Finset ℤ} (h : E2P m α q W)
include h

theorem even_a (hev : q % 2 = 0) (hαq : 2 * α = q + m) (hαm : α = m - 1) :
    zruns W 1 ≤ 3 ∨ zruns (W.erase α) 4 ≤ 3 := by
  have hm := h.hm; have hevm := h.even; have hq1 := h.q1; have hq2 := h.q2
  obtain ⟨hq, hβ1, hβW, -⟩ := h.even_data hev hαq
  set β := α - m / 2 with hβ
  have hsr := fun {s : ℤ} (h0 : 0 ≤ s) (hs : s ≤ q) (hsb : s ≠ β) => h.srefl_even hev hαq h0 hs hsb
  have hout := fun {H w : ℤ} (hH : H ∉ W.erase α + W) (hw : w ∈ W) (h0 : 0 ≤ H - w)
    (h1 : H - w ≤ m - 1) => h.even_out hev hαq hH hw h0 h1
  have hqm : q = m - 2 := by omega
  -- `g`
  have hG : ((Icc 0 q).filter (· ∉ W)).Nonempty :=
    ⟨β, mem_filter.2 ⟨mem_Icc.2 ⟨by omega, by omega⟩, hβW⟩⟩
  set g := ((Icc 0 q).filter (· ∉ W)).min' hG with hg
  have hgF := min'_mem _ hG
  rw [← hg, mem_filter, mem_Icc] at hgF
  have hgβ : g ≤ β := by
    have := min'_le ((Icc 0 q).filter (· ∉ W)) β (mem_filter.2 ⟨mem_Icc.2 ⟨by omega, by omega⟩, hβW⟩)
    rwa [← hg] at this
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
    have hwm := (h.mem_le hw).2
    by_contra hc
    exact hn (by rw [show w + 1 = m by omega]; exact h.hmm)
  by_cases hK : (W.filter (fun w => g < w ∧ w ≤ q)).Nonempty
  swap
  · left
    apply zruns_le_three _ 1 (g - 1) m m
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
  have hkβ : k ≠ β := fun e => hβW (e ▸ hkF.1)
  rcases lt_or_gt_of_ne hkβ with hkβ | hkβ
  swap
  · -- `k > β`: `S = [0, g−1] ∪ [k, q − g]`
    left
    have hmid : ∀ t, k ≤ t → t ≤ q - g → t ∈ W := by
      intro t h1 h2
      have hs := hgap (q - t) (by omega) (by omega)
      by_contra hc
      exact hs ((hsr (s := q - t) (by omega) (by omega) (by omega)).2
        (by rwa [show q - (q - t) = t by ring]))
    have htop : ∀ t, q - g + 1 ≤ t → t ≤ q → t ∉ W := by
      intro t h1 h2 ht
      have hs := hlow (q - t) (by omega) (by omega)
      exact (hsr (s := q - t) (by omega) (by omega) (by omega)).1 hs
        (by rwa [show q - (q - t) = t by ring])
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
  -- `g < k < β`
  have hk := hkF.1
  have t_low : ∀ t, 0 ≤ t → t ≤ 2 * g - 2 → t ∈ W.erase α + W := by
    intro t h0 h1
    have := h.sum_mem (hlow (min t (g - 1)) (by omega) (by omega))
      (hlow (t - min t (g - 1)) (by omega) (by omega)) (by omega)
    rwa [show min t (g - 1) + (t - min t (g - 1)) = t by ring] at this
  have hk1 : k - 1 + m ∈ W.erase α + W := by
    have := h.sum_mem hk h.αW (by omega)
    rwa [show k + α = k - 1 + m by omega] at this
  have hk1' : k - 1 ∉ W.erase α + W := fun h' =>
    (h.hole1 (k - 1) (by omega) (by omega) (hgap _ (by omega) le_rfl) (by omega)).1 h' hk1
  have hk2g : 2 * g ≤ k := by
    by_contra hc; exact hk1' (t_low _ (by omega) (by omega))
  have t_up : ∀ r, g ≤ r → r ≤ 2 * g - 2 → r + m ∉ W.erase α + W := fun r h1 h2 =>
    (h.hole1 r (by omega) (by omega) (hgap r h1 (by omega)) (by omega)).1 (t_low r (by omega) h2)
  have hqk : q - k ∉ W := (hsr (s := k) (by omega) (by omega) hkβ.ne).1 hk
  have hqk1 : q - k + 1 ∈ W := by
    have h' := hgap (k - 1) (by omega) le_rfl
    by_contra hc
    exact h' ((hsr (s := k - 1) (by omega) (by omega) (by omega)).2
      (by rwa [show q - (k - 1) = q - k + 1 by ring]))
  have hii : q - k ∉ W.erase α + W := by
    intro h'
    apply (h.hole1 (q - k) (by omega) (by omega) hqk (by omega)).1 h'
    have := h.sum_mem hqk1 h.αW (by omega)
    rwa [show q - k + 1 + α = q - k + m by omega] at this
  have hiii : ∀ w, 0 ≤ w → w ≤ g - 1 → k + w ∈ W ∨ k + w = β := by
    intro w h0 h1
    rcases hout hii (hlow w h0 h1) (by omega) (by omega) with e | e
    · left; rwa [show q - (q - k) + w = k + w by ring, inR_lt (by omega) (by omega)] at e
    · right; rwa [show q - (q - k) + w = k + w by ring, Int.emod_eq_of_lt (by omega) (by omega)] at e
  have hiv : ∀ t, 2 * g + 2 ≤ t → t ≤ k + 2 * g - 1 → t ≤ q → t ∉ W := by
    intro t h1 h2 h3 ht
    set s := min (k - 1) (t - 2 - g)
    have hsW := hgap s (by omega) (by omega)
    have hqs : q - s ∈ W := by
      by_contra hc; exact hsW ((hsr (s := s) (by omega) (by omega) (by omega)).2 hc)
    have := h.sum_mem ht hqs (by omega)
    rw [show t + (q - s) = (t - 2 - s) + m by omega] at this
    exact t_up (t - 2 - s) (by omega) (by omega) this
  have hkup : k ≤ g + 3 := by
    by_contra hc
    by_cases hk22 : 2 * g + 2 ≤ k
    · have a1 := hiii 0 le_rfl (by omega)
      have a2 := hiii 1 (by norm_num) (by omega)
      have b1 := hiv (k + 0) (by omega) (by omega) (by omega)
      have b2 := hiv (k + 1) (by omega) (by omega) (by omega)
      rcases a1 with a1 | a1
      · exact b1 a1
      rcases a2 with a2 | a2
      · exact b2 a2
      omega
    · have a1 := hiii (2 * g + 2 - k) (by omega) (by omega)
      have a2 := hiii (2 * g + 3 - k) (by omega) (by omega)
      rw [show k + (2 * g + 2 - k) = 2 * g + 2 by ring] at a1
      rw [show k + (2 * g + 3 - k) = 2 * g + 3 by ring] at a2
      have b1 := hiv (2 * g + 2) le_rfl (by omega) (by omega)
      have b2 := hiv (2 * g + 3) (by omega) (by omega) (by omega)
      rcases a1 with a1 | a1
      · exact b1 a1
      rcases a2 with a2 | a2
      · exact b2 a2
      omega
  have hgk : (g = 2 ∧ k = 4) ∨ (g = 2 ∧ k = 5) ∨ (g = 3 ∧ k = 6) := by omega
  clear_value k g
  rcases hgk with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · -- `(2, 4)`: `ρ₄(A) ≤ 3`
    right
    have h2T : (2 : ℤ) ∈ W.erase α + W := by
      have := h.sum_mem h.h1 h.h1 (by omega); norm_num at this; exact this
    have hm2 : m + 2 ∉ W.erase α + W := by
      have := (h.hole1 2 (by omega) (by omega) (hgap 2 le_rfl (by omega)) (by omega)).1 h2T
      rwa [add_comm 2 m] at this
    have hstep : ∀ w ∈ W, 4 ≤ w → w ≤ q → w - 4 ∈ W ∨ w - 4 = β := by
      intro w hw h1 h2
      rcases hout hm2 hw (by omega) (by omega) with e | e
      · left; rwa [show q - (m + 2) + w = w - 4 by omega, inR_lt (by omega) (by omega)] at e
      · right; rwa [show q - (m + 2) + w = w - 4 by omega, Int.emod_eq_of_lt (by omega) (by omega)] at e
    have hq2W : q - 2 ∈ W := by
      have h' := hgap 2 le_rfl (by omega)
      by_contra hc; exact h' ((hsr (s := 2) (by omega) (by omega) (by omega)).2 hc)
    apply zruns_le_three' _ 4 0 1 (β + 4)
    intro a ha hn
    have haW := (mem_erase.1 ha).2
    have haα := (mem_erase.1 ha).1
    have hab := h.mem_le haW
    rcases (show a ≤ 3 ∨ (4 ≤ a ∧ a ≤ q) ∨ q < a by omega) with e | e | e
    · rcases (show a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3 by omega) with e2 | e2 | e2 | e2
      · left; exact e2
      · right; left; exact e2
      · exact absurd (e2 ▸ haW) (hgap 2 le_rfl (by omega))
      · exact absurd (e2 ▸ haW) (hgap 3 (by omega) (by omega))
    · rcases hstep a haW e.1 e.2 with e2 | e2
      · exact absurd (mem_erase.2 ⟨by omega, e2⟩) hn
      · right; right; omega
    · exfalso
      have : a = m := by omega
      exact hn (mem_erase.2 ⟨by omega, by rw [this, show m - 4 = q - 2 by omega]; exact hq2W⟩)
  · -- `(2, 5)`
    exfalso
    have a1 := hiii 1 (by norm_num) le_rfl
    have b1 := hiv 6 le_rfl (by norm_num) (by omega)
    have hβ6 : β = 6 := by
      rcases a1 with a1 | a1
      · exact absurd a1 b1
      · omega
    have h4 := hgap 4 (by norm_num) (by norm_num)
    have h8 : q - 4 ∈ W := by
      by_contra hc; exact h4 ((hsr (s := 4) (by norm_num) (by omega) (by omega)).2 hc)
    have := h.sum_mem h8 h8 (by omega)
    exact t_up 2 le_rfl (by norm_num) (by rwa [show q - 4 + (q - 4) = 2 + m by omega] at this)
  · -- `(3, 6)`
    exfalso
    have a1 := hiii 2 (by norm_num) le_rfl
    have b1 := hiv 8 le_rfl (by norm_num) (by omega)
    have hβ8 : β = 8 := by
      rcases a1 with a1 | a1
      · exact absurd a1 b1
      · omega
    have h5 := hgap 5 (by norm_num) (by norm_num)
    have h11 : q - 5 ∈ W := by
      by_contra hc; exact h5 ((hsr (s := 5) (by norm_num) (by omega) (by omega)).2 hc)
    exact hiv (q - 5) (by omega) (by omega) (by omega) h11

end E2P

end BridgePlan.Finite
