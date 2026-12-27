import P.Bridge.Finite.E1Basic

/-!
# Lemma E1, Step 4: the case `q = 2x ≥ 4` (w4b.tex, proof of `lem:w4b-E1`)
-/

open Finset
open scoped Pointwise

namespace BridgePlan.Finite

set_option linter.unusedSectionVars false

namespace E1N

variable {m x y : ℤ} {W : Finset ℤ} (h : E1N m x y W)
include h

/-- Reflection on `[0, q]`. -/
theorem srefl {s : ℤ} (h0 : 0 ≤ s) (hs : s ≤ 2 * x) (hsx : s ≠ x) : s ∈ W ↔ 2 * x - s ∉ W := by
  have hx2 := h.x2
  have hsx' : s % m ≠ x := by rw [Int.emod_eq_of_lt h0 (by omega)]; exact hsx
  have := h.refl s hsx'
  rwa [h.inR_iff h0 (by omega), h.inR_iff (by omega) (by omega)] at this

theorem qm1_notin (hx : 2 ≤ x) : 2 * x - 1 ∉ W := by
  have hx2 := h.x2
  have := (h.srefl (s := 1) (by norm_num) (by omega) (by omega)).1 h.h1
  rwa [show 2 * x - 1 = 2 * x - 1 by ring] at this

theorem qp1 : 2 * x + 1 ∉ W ∧ 2 * x + 1 < m := by
  have hx2 := h.x2; have hx1 := h.x1; have hm := h.hm
  have hne : (m - 1) % m ≠ x := by
    rw [Int.emod_eq_of_lt (by omega) (by omega)]; omega
  have h1 := (h.refl (m - 1) hne).1 ((h.inR_iff (by omega) (by omega)).2 h.hm1)
  have hlt : 2 * x - (m - 1) < 0 := by
    rcases lt_or_eq_of_le (show 2 * x - (m - 1) ≤ 0 by omega) with h' | h'
    · exact h'
    · exfalso; apply h1; rw [h']; exact (h.inR_iff le_rfl h.mpos).2 h.h0
  rw [h.inR_iff_add (by omega) hlt, show 2 * x - (m - 1) + m = 2 * x + 1 by ring] at h1
  exact ⟨h1, by omega⟩

/-- Step 4(a): `q − 1 ∈ T`. -/
theorem s4a (hx : 2 ≤ x) : 2 * x - 1 ∈ W.erase x + W.erase y := by
  have hx2 := h.x2
  by_contra hn
  have hF : (W.filter (· < 2 * x)).Nonempty := ⟨1, mem_filter.2 ⟨h.h1, by omega⟩⟩
  set w := (W.filter (· < 2 * x)).max' hF with hw
  have hwF := max'_mem _ hF
  rw [← hw, mem_filter] at hwF
  have hw0 := (h.mem_le hwF.1).1
  rcases h.hole_rule hn hwF.1 (by omega) (by omega) with h1 | h1
  · rw [show 2 * x - (2 * x - 1) + w = w + 1 by ring, h.inR_iff (by omega) (by omega)] at h1
    have hne : w + 1 ≠ 2 * x := fun e => h.q_notin (e ▸ h1)
    have := le_max' (W.filter (· < 2 * x)) (w + 1) (mem_filter.2 ⟨h1, by omega⟩)
    rw [← hw] at this; omega
  · omega

/-- Consequence of 4(a): above `q`, points other than `y` and `m` have their successor in `W`. -/
theorem s4a' (hx : 2 ≤ x) {w : ℤ} (hw : w ∈ W) (h1 : 2 * x < w) (h2 : w < m) (hy : w ≠ y) :
    w + 1 ∈ W := by
  have hx2 := h.x2
  have hH : 2 * x - 1 + m ∉ W.erase x + W.erase y :=
    (h.hole1 (2 * x - 1) (by omega) (by omega) (h.qm1_notin hx) (by omega)).1 (h.s4a hx)
  rcases h.hole_rule hH hw (by omega) (by omega) with h3 | h3
  · rw [show 2 * x - (2 * x - 1 + m) + w = w + 1 - m by ring] at h3
    rcases lt_or_eq_of_le (show w + 1 - m ≤ 0 by omega) with h4 | h4
    · rwa [h.inR_iff_add (by omega) h4, show w + 1 - m + m = w + 1 by ring] at h3
    · rw [show w + 1 = m by omega]; exact h.hmm
  · exact absurd h3.1 hy

/-- Step 4(b): if `q + 1` is a hole, `B` has at most three `1`-runs. -/
theorem s4b (hx : 2 ≤ x) (hn : 2 * x + 1 ∉ W.erase x + W.erase y) :
    zruns (W.erase y) 1 ≤ 3 := by
  have hx2 := h.x2
  have down : ∀ w ∈ W, 1 ≤ w → w ≤ 2 * x - 1 → w - 1 ∈ W := by
    intro w hw h1 h2
    rcases h.hole_rule hn hw (by omega) (by omega) with h3 | h3
    · rwa [show 2 * x - (2 * x + 1) + w = w - 1 by ring, h.inR_iff (by omega) (by omega)] at h3
    · omega
  have hF : (W.filter (· < 2 * x)).Nonempty := ⟨1, mem_filter.2 ⟨h.h1, by omega⟩⟩
  set z := (W.filter (· < 2 * x)).max' hF with hz
  have hzF := max'_mem _ hF
  rw [← hz, mem_filter] at hzF
  have hint := Icc_sub_of_down W z 0 hzF.1 (fun w hw h1 h2 => down w hw (by omega) (by omega))
  apply zruns_le_three _ 1 z m (y - 1)
  intro w hwB hn1
  have hw := (mem_erase.1 hwB).2
  have hwy := (mem_erase.1 hwB).1
  have hwb := h.mem_le hw
  by_cases hy1 : w + 1 = y
  · right; right; omega
  have hn2 : w + 1 ∉ W := fun h' => hn1 (mem_erase.2 ⟨hy1, h'⟩)
  rcases lt_trichotomy w (2 * x) with h1 | h1 | h1
  · left
    have := le_max' (W.filter (· < 2 * x)) w (mem_filter.2 ⟨hw, h1⟩)
    rw [← hz] at this
    by_contra hne
    exact hn2 (hint (w + 1) (by omega) (by omega))
  · exact absurd (h1 ▸ hw) h.q_notin
  · right; left
    by_contra hne
    exact hn2 (h.s4a' hx hw h1 (by omega) hwy)

end E1N

end BridgePlan.Finite
