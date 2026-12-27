import P.Bridge.Finite.E1Step4c

/-! # Lemma E1, Step 4 assembled: `q ≥ 4` gives `ρ₁(B) ≤ 3` -/

open Finset
open scoped Pointwise

namespace BridgePlan.Finite

set_option linter.unusedSectionVars false

namespace E1N

variable {m x y : ℤ} {W : Finset ℤ} (h : E1N m x y W)
include h

theorem s4c_runs (hx : 2 ≤ x) (hT : 2 * x + 1 ∈ W.erase x + W.erase y) :
    zruns (W.erase y) 1 ≤ 3 := by
  have hx2 := h.x2
  obtain ⟨hyq, hy2, hup, hgapU⟩ := h.s4c_upper hx hT
  have hG : ((Icc 0 (2 * x)).filter (· ∉ W)).Nonempty :=
    ⟨2 * x, mem_filter.2 ⟨mem_Icc.2 ⟨by omega, le_rfl⟩, h.q_notin⟩⟩
  set g := ((Icc 0 (2 * x)).filter (· ∉ W)).min' hG with hg
  have hgF := min'_mem _ hG
  rw [← hg, mem_filter, mem_Icc] at hgF
  have hlow : ∀ t, 0 ≤ t → t ≤ g - 1 → t ∈ W := by
    intro t h0 h1; by_contra hc
    have := min'_le ((Icc 0 (2 * x)).filter (· ∉ W)) t (mem_filter.2 ⟨mem_Icc.2 ⟨h0, by omega⟩, hc⟩)
    rw [← hg] at this; omega
  have hg2 : 2 ≤ g := by
    by_contra hc
    have hg0 := hgF.1.1
    rcases (show g = 0 ∨ g = 1 by omega) with e | e
    · exact hgF.2 (e ▸ h.h0)
    · exact hgF.2 (e ▸ h.h1)
  -- `w + 1 = y` never happens for an end `w ∈ W`
  have hy1 : ∀ w ∈ W, w + 1 ≠ y := by
    intro w hw he
    rcases lt_or_eq_of_le (show 2 * x ≤ w by omega) with h' | h'
    · have := hgapU w hw h'; omega
    · exact h.q_notin (h' ▸ hw)
  have hends : ∀ w ∈ W.erase y, w + 1 ∉ W.erase y → w ∈ W ∧ w + 1 ∉ W ∧ w ≠ y := by
    intro w hwB hn
    have hw := (mem_erase.1 hwB).2
    exact ⟨hw, fun h' => hn (mem_erase.2 ⟨hy1 w hw, h'⟩), (mem_erase.1 hwB).1⟩
  have hhigh : ∀ w ∈ W, 2 * x < w → w + 1 ∉ W → w ≠ y → w = m := by
    intro w hw h1 hn hwy
    have := hgapU w hw h1
    have hwm := (h.mem_le hw).2
    by_contra hc
    exact hn (hup (w + 1) (by omega) (by omega))
  by_cases hK : (W.filter (fun w => g < w ∧ w ≤ 2 * x)).Nonempty
  swap
  · apply zruns_le_three _ 1 (g - 1) m m
    intro w hwB hn
    obtain ⟨hw, hn1, hwy⟩ := hends w hwB hn
    have hw0 := (h.mem_le hw).1
    rcases lt_or_ge (2 * x) w with h1 | h1
    · right; left; exact hhigh w hw h1 hn1 hwy
    · left
      rcases lt_trichotomy w g with h2 | h2 | h2
      · by_contra hc; exact hn1 (hlow (w + 1) (by omega) (by omega))
      · exact absurd (h2 ▸ hw) hgF.2
      · exact absurd ⟨w, mem_filter.2 ⟨hw, h2, h1⟩⟩ hK
  set k := (W.filter (fun w => g < w ∧ w ≤ 2 * x)).min' hK with hk
  have hkF := min'_mem _ hK
  rw [← hk, mem_filter] at hkF
  have hkmin : ∀ w ∈ W, g < w → w ≤ 2 * x → k ≤ w := fun w hw h1 h2 => by
    have := min'_le (W.filter (fun w => g < w ∧ w ≤ 2 * x)) w (mem_filter.2 ⟨hw, h1, h2⟩)
    rwa [← hk] at this
  have hgap : ∀ s, g ≤ s → s ≤ k - 1 → s ∉ W := by
    intro s h1 h2 hs
    rcases lt_or_eq_of_le h1 with h1 | rfl
    · have := hkmin s hs h1 (by omega); omega
    · exact hgF.2 hs
  have hgx : g < x := by
    rcases lt_trichotomy g x with h1 | h1 | h1
    · exact h1
    · exact absurd (h1 ▸ h.xW) hgF.2
    · exfalso
      have hs : 2 * x - k ∈ W := hlow _ (by omega) (by omega)
      exact (h.srefl (s := 2 * x - k) (by omega) (by omega) (by omega)).1 hs
        (by rw [show 2 * x - (2 * x - k) = k by ring]; exact hkF.1)
  have hkx : k ≤ x := hkmin x h.xW hgx (by omega)
  rcases lt_or_eq_of_le hkx with hkx | hkx
  · exact (h.s4c_core hx hyq hy2 hup g k hg2 hkF.2.1 hkx hlow hgap hkF.1).elim
  -- `k = x`: `S = [0, g−1] ∪ [x, q − g]`
  have hmid : ∀ t, x + 1 ≤ t → t ≤ 2 * x - g → t ∈ W := by
    intro t h1 h2
    have hs := hgap (2 * x - t) (by omega) (by omega)
    by_contra hc
    exact hs ((h.srefl (s := 2 * x - t) (by omega) (by omega) (by omega)).2
      (by rwa [show 2 * x - (2 * x - t) = t by ring]))
  have htop : ∀ t, 2 * x - g + 1 ≤ t → t ≤ 2 * x → t ∉ W := by
    intro t h1 h2 ht
    have hs := hlow (2 * x - t) (by omega) (by omega)
    exact (h.srefl (s := 2 * x - t) (by omega) (by omega) (by omega)).1 hs
      (by rwa [show 2 * x - (2 * x - t) = t by ring])
  apply zruns_le_three _ 1 (g - 1) (2 * x - g) m
  intro w hwB hn
  obtain ⟨hw, hn1, hwy⟩ := hends w hwB hn
  have hw0 := (h.mem_le hw).1
  rcases lt_or_ge (2 * x) w with h1 | h1
  · right; right; exact hhigh w hw h1 hn1 hwy
  rcases lt_trichotomy w g with h2 | h2 | h2
  · left; by_contra hc; exact hn1 (hlow (w + 1) (by omega) (by omega))
  · exact absurd (h2 ▸ hw) hgF.2
  · right; left
    have := hkmin w hw h2 h1
    by_contra hc
    rcases lt_or_ge w (2 * x - g) with h3 | h3
    · exact hn1 (hmid (w + 1) (by omega) (by omega))
    · exact htop w (by omega) h1 hw

/-- **Step 4**: for `q = 2x ≥ 4` the set `B` has at most three `1`-runs. -/
theorem step4 (hx : 2 ≤ x) : zruns (W.erase y) 1 ≤ 3 := by
  by_cases hT : 2 * x + 1 ∈ W.erase x + W.erase y
  · exact h.s4c_runs hx hT
  · exact h.s4b hx hT

end E1N

end BridgePlan.Finite
