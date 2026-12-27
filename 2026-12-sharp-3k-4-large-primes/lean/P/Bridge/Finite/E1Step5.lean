import P.Bridge.Finite.E1Step4

/-!
# Lemma E1, Step 5: the case `q = 2` (w4b.tex, proof of `lem:w4b-E1`)

Here `x = 1`, `A = W ∖ {1}`. `W = {0, 1} ∪ H_W` with `H_W ⊆ [4, m]`, and the starts of `H_W` are
symmetric under `s ↦ m + 3 − s`. With `[z, E]` the first run of `H_W` and `t`, `s₃` the next starts:
if there are at most two runs, `ρ₁(A) ≤ 3`; if `E ≤ z + 1`, `ρ_{E−1}(A) ≤ 3`; otherwise contradiction.
-/

open Finset
open scoped Pointwise

namespace BridgePlan.Finite

set_option linter.unusedSectionVars false

namespace E1N

variable {m x y : ℤ} {W : Finset ℤ} (h : E1N m x y W)
include h

theorem refl5 (hx : x = 1) {s : ℤ} (h2 : 2 ≤ s) (hs : s ≤ m) : s ∈ W ↔ m + 2 - s ∉ W := by
  subst hx
  have hm := h.hm
  have hsx : s % m ≠ 1 := by
    rcases lt_or_eq_of_le hs with hs | rfl
    · rw [Int.emod_eq_of_lt (by omega) hs]; omega
    · rw [Int.emod_self]; omega
  have := h.refl s hsx
  have e1 : inR W m s ↔ s ∈ W := by
    rcases lt_or_eq_of_le hs with hs | rfl
    · exact h.inR_iff (by omega) hs
    · unfold inR; rw [Int.emod_self]; exact ⟨fun _ => h.hmm, fun _ => h.h0⟩
  have e2 : inR W m (2 * 1 - s) ↔ m + 2 - s ∈ W := by
    rcases lt_or_eq_of_le h2 with h2 | rfl
    · rw [h.inR_iff_add (by omega) (by omega)]; ring_nf
    · unfold inR; norm_num; exact ⟨fun _ => h.hmm, fun _ => h.h0⟩
  rw [e1, e2] at this; exact this

theorem step5 (hx : x = 1) : FewRuns (W.erase x) (W.erase y) m := by
  have hm := h.hm; have hodd := h.odd
  obtain ⟨h3, h3m⟩ := h.qp1
  rw [hx] at h3 h3m
  norm_num at h3 h3m
  have h2 : (2 : ℤ) ∉ W := by have := h.q_notin; rwa [hx] at this
  have hy1 : y ≠ 1 := fun e => h.xy (hx.trans e.symm)
  have hy := h.y2
  -- starts are symmetric
  have hsym : ∀ s ∈ W, 4 ≤ s → s - 1 ∉ W → m + 3 - s ∈ W ∧ m + 2 - s ∉ W := by
    intro s hs h4 hs1
    have hsm := (h.mem_le hs).2
    refine ⟨?_, (h.refl5 hx (by omega) hsm).1 hs⟩
    have := (h.refl5 hx (s := s - 1) (by omega) (by omega)).not.1 hs1
    push Not at this; rwa [show m + 2 - (s - 1) = m + 3 - s by ring] at this
  -- `z`: least point of `W` from 4 on
  have hZ : (W.filter (4 ≤ ·)).Nonempty := ⟨m, mem_filter.2 ⟨h.hmm, by omega⟩⟩
  set z := (W.filter (4 ≤ ·)).min' hZ with hz
  have hzF := min'_mem _ hZ
  rw [← hz, mem_filter] at hzF
  have hzmin : ∀ w ∈ W, 4 ≤ w → z ≤ w := fun w hw h4 => by
    have := min'_le (W.filter (4 ≤ ·)) w (mem_filter.2 ⟨hw, h4⟩); rwa [← hz] at this
  have hlow : ∀ w ∈ W, 2 ≤ w → z ≤ w := by
    intro w hw h2'
    rcases (show w = 2 ∨ w = 3 ∨ 4 ≤ w by omega) with e | e | e
    · exact absurd (e ▸ hw) h2
    · exact absurd (e ▸ hw) h3
    · exact hzmin w hw e
  -- `E`: end of the run of `z`
  have hEn : (W.filter (fun e => z ≤ e ∧ e + 1 ∉ W)).Nonempty :=
    ⟨m, mem_filter.2 ⟨h.hmm, by have := (h.mem_le hzF.1).2; omega,
      fun h' => by have := (h.mem_le h').2; omega⟩⟩
  set E := (W.filter (fun e => z ≤ e ∧ e + 1 ∉ W)).min' hEn with hE
  have hEF := min'_mem _ hEn
  rw [← hE, mem_filter] at hEF
  have hzE : ∀ t, z ≤ t → t ≤ E → t ∈ W := by
    apply Icc_sub_of_up W z E hzF.1
    intro w hw h1 h2'
    by_contra hc
    have := min'_le (W.filter (fun e => z ≤ e ∧ e + 1 ∉ W)) w (mem_filter.2 ⟨hw, h1, hc⟩)
    rw [← hE] at this; omega
  have hEm := (h.mem_le hEF.1).2
  -- case: one run above 4
  by_cases hEm' : E = m
  · refine ⟨1, le_rfl, by omega, .inl ?_⟩
    rw [hx]
    apply zruns_le_three' _ 1 0 z z
    intro a ha hn
    have haW := (mem_erase.1 ha).2
    have ha1 := (mem_erase.1 ha).1
    have ha0 := (h.mem_le haW).1
    have haM := (h.mem_le haW).2
    rcases (show a = 0 ∨ 2 ≤ a by omega) with e | e
    · left; exact e
    · right; left
      have := hlow a haW e
      by_contra hc
      exact hn (mem_erase.2 ⟨by omega, hzE (a - 1) (by omega) (by omega)⟩)
  have hEm2 : E ≤ m - 2 := by
    rcases (show E = m - 1 ∨ E ≤ m - 2 by omega) with e | e
    · exact absurd (by rw [e]; ring_nf; exact h.hmm) hEF.2.2
    · exact e
  -- `t`: second start
  have hT : (W.filter (E + 2 ≤ ·)).Nonempty := ⟨m, mem_filter.2 ⟨h.hmm, by omega⟩⟩
  set t := (W.filter (E + 2 ≤ ·)).min' hT with ht
  have htF := min'_mem _ hT
  rw [← ht, mem_filter] at htF
  have htmin : ∀ w ∈ W, E + 1 ≤ w → t ≤ w := by
    intro w hw h1
    rcases lt_or_eq_of_le h1 with h1 | h1
    · have := min'_le (W.filter (E + 2 ≤ ·)) w (mem_filter.2 ⟨hw, by omega⟩); rwa [← ht] at this
    · exact absurd (h1 ▸ hw) hEF.2.2
  -- the only start of `W` in `[4, t)` is `z`
  have honly : ∀ w ∈ W, 2 ≤ w → w < t → z ≤ w ∧ w ≤ E := by
    intro w hw h2' h1
    refine ⟨hlow w hw h2', ?_⟩
    by_contra hc; have := htmin w hw (by omega); omega
  have htm := (h.mem_le htF.1).2
  have hz4 := hzF.2
  -- `E'`: end of the run of `t`
  have hE'n : (W.filter (fun e => t ≤ e ∧ e + 1 ∉ W)).Nonempty :=
    ⟨m, mem_filter.2 ⟨h.hmm, htm, fun h' => by have := (h.mem_le h').2; omega⟩⟩
  set E' := (W.filter (fun e => t ≤ e ∧ e + 1 ∉ W)).min' hE'n with hE'
  have hE'F := min'_mem _ hE'n
  rw [← hE', mem_filter] at hE'F
  have htE' : ∀ u, t ≤ u → u ≤ E' → u ∈ W := by
    apply Icc_sub_of_up W t E' htF.1
    intro w hw h1 h2'
    by_contra hc
    have := min'_le (W.filter (fun e => t ≤ e ∧ e + 1 ∉ W)) w (mem_filter.2 ⟨hw, h1, hc⟩)
    rw [← hE'] at this; omega
  have hE'm := (h.mem_le hE'F.1).2
  by_cases hE'm' : E' = m
  · refine ⟨1, le_rfl, by omega, .inl ?_⟩
    rw [hx]
    apply zruns_le_three' _ 1 0 z t
    intro a ha hn
    have haW := (mem_erase.1 ha).2
    have ha1 := (mem_erase.1 ha).1
    have ha0 := (h.mem_le haW).1
    have haM := (h.mem_le haW).2
    have hn' : a - 1 ∉ W ∨ a - 1 = 1 := by
      by_contra hc; push Not at hc; exact hn (mem_erase.2 ⟨hc.2, hc.1⟩)
    rcases (show a = 0 ∨ 2 ≤ a by omega) with e | e
    · left; exact e
    right
    rcases lt_or_ge a t with h1 | h1
    · left
      obtain ⟨h4, h5⟩ := honly a haW e h1
      by_contra hc
      rcases hn' with hn' | hn'
      · exact hn' (hzE (a - 1) (by omega) (by omega))
      · omega
    · right
      by_contra hc
      rcases hn' with hn' | hn'
      · exact hn' (htE' (a - 1) (by omega) (by omega))
      · omega
  have hE'm2 : E' ≤ m - 2 := by
    rcases (show E' = m - 1 ∨ E' ≤ m - 2 by omega) with e | e
    · exact absurd (by rw [e]; ring_nf; exact h.hmm) hE'F.2.2
    · exact e
  -- `s₃`: a third start
  have hS3 : (W.filter (E' + 2 ≤ ·)).Nonempty := ⟨m, mem_filter.2 ⟨h.hmm, by omega⟩⟩
  set s3 := (W.filter (E' + 2 ≤ ·)).min' hS3 with hs3
  have hs3F := min'_mem _ hS3
  rw [← hs3, mem_filter] at hs3F
  have hs3s : s3 - 1 ∉ W := by
    intro h'
    rcases (show s3 - 1 = E' + 1 ∨ E' + 2 ≤ s3 - 1 by omega) with e | e
    · exact hE'F.2.2 (e ▸ h')
    · have := min'_le (W.filter (E' + 2 ≤ ·)) (s3 - 1) (mem_filter.2 ⟨h', e⟩)
      rw [← hs3] at this; omega
  have hs3m := (h.mem_le hs3F.1).2
  -- symmetry: `2t ≤ m + 3`
  have hts : t - 1 ∉ W := by
    intro h'; have := htmin (t - 1) h' (by
      by_contra hc
      rcases (show t - 1 = E + 1 ∨ t - 1 ≤ E by omega) with e | e
      · exact hEF.2.2 (e ▸ h')
      · omega)
    omega
  have h2t : 2 * t ≤ m + 3 := by
    by_contra hc
    obtain ⟨hs1, -⟩ := hsym t htF.1 (by omega) hts
    obtain ⟨h4, -⟩ := honly (m + 3 - t) hs1 (by omega) (by omega)
    -- `m + 3 − t` is a start below `t`, so it is `z`
    have hst : m + 3 - t - 1 ∉ W := by
      have := (hsym t htF.1 (by omega) hts).2
      rwa [show m + 3 - t - 1 = m + 2 - t by ring]
    have hz' : m + 3 - t = z := by
      by_contra hne
      exact hst (hzE _ (by omega) (by obtain ⟨-, h5⟩ := honly (m + 3 - t) hs1 (by omega) (by omega); omega))
    obtain ⟨hs4, -⟩ := hsym s3 hs3F.1 (by omega) hs3s
    have := hlow (m + 3 - s3) hs4 (by omega)
    omega
  -- the hole `E + 1 + m`
  have hE1T : E + 1 ∈ W.erase x + W.erase y := by
    have := h.sum_mem hEF.1 h.h1 (by omega); exact this
  have hH : E + 1 + m ∉ W.erase x + W.erase y :=
    (h.hole1 (E + 1) (by omega) (by omega) hEF.2.2 (by rw [hx]; omega)).1 hE1T
  have hr : ∀ w ∈ W, E + 2 ≤ w → (w - E + 1 ∈ W ∨ (w = y ∧ E + 1 + m = 2 * y)) := by
    intro w hw h1
    have hwm := (h.mem_le hw).2
    rcases h.hole_rule hH hw (by omega) (by omega) with h4 | h4
    · left
      rw [hx, show 2 * 1 - (E + 1 + m) + w = w - E + 1 - m by ring,
        h.inR_iff_add (by omega) (by omega), show w - E + 1 - m + m = w - E + 1 by ring] at h4
      exact h4
    · right; exact h4
  by_cases hEz : E ≤ z + 1
  · -- step `d = E − 1`
    refine ⟨E - 1, by omega, by omega, .inl ?_⟩
    rw [hx]
    apply zruns_le_three' _ (E - 1) 0 y E
    intro a ha hn
    have haW := (mem_erase.1 ha).2
    have ha1 := (mem_erase.1 ha).1
    have ha0 := (h.mem_le haW).1
    have haM := (h.mem_le haW).2
    have hn' : a - (E - 1) ∉ W ∨ a - (E - 1) = 1 := by
      by_contra hc; push Not at hc; exact hn (mem_erase.2 ⟨hc.2, hc.1⟩)
    rcases (show a = 0 ∨ 2 ≤ a by omega) with e | e
    · left; exact e
    have hza := hlow a haW e
    rcases le_or_gt a E with h1 | h1
    · right; right
      rcases hn' with hn' | hn'
      · exfalso
        rcases (show a - (E - 1) = 0 ∨ a - (E - 1) = 1 by omega) with e2 | e2
        · exact hn' (by rw [e2]; exact h.h0)
        · exact hn' (by rw [e2]; exact h.h1)
      · omega
    · have ha2 : E + 2 ≤ a := by
        rcases (show a = E + 1 ∨ E + 2 ≤ a by omega) with e2 | e2
        · exact absurd (e2 ▸ haW) hEF.2.2
        · exact e2
      rcases hr a haW ha2 with h4 | h4
      · rcases hn' with hn' | hn'
        · exact absurd (by rwa [show a - (E - 1) = a - E + 1 by ring]) hn'
        · omega
      · right; left; exact h4.1
  -- `E ≥ z + 2`: contradiction
  exfalso
  have ht1 : t - E + 1 ∈ W := by
    rcases hr t htF.1 htF.2 with h4 | h4
    · exact h4
    · omega
  have ht1T : t - 1 + m ∈ W.erase x + W.erase y := by
    have := h.sum_mem htF.1 h.hm1 (by omega)
    rwa [show t + (m - 1) = t - 1 + m by ring] at this
  have ht1' : t - 1 ∉ W.erase x + W.erase y := fun h' =>
    (h.hole1 (t - 1) (by omega) (by omega) hts (by rw [hx]; omega)).1 h' ht1T
  have hE2 := hzE (E - 2) (by omega) (by omega)
  have hyE : t - E + 1 = E - 2 ∧ y = E - 2 := by
    by_contra hc
    apply ht1'
    have := h.sum_mem ht1 hE2 (by rw [hx]; omega)
    rwa [show t - E + 1 + (E - 2) = t - 1 by ring] at this
  have hzE3 : z = E - 2 := by
    by_contra hc
    apply ht1'
    have := h.sum_mem (hzE (E - 1) (by omega) (by omega)) (hzE (E - 3) (by omega) (by omega))
      (by omega)
    rwa [show E - 1 + (E - 3) = t - 1 by omega] at this
  -- the last start `s = m + 3 − z`
  have hzs : z - 1 ∉ W := by
    intro h'; have := hlow (z - 1) h' (by omega); omega
  obtain ⟨hsW, hs1⟩ := hsym z hzF.1 hz4 hzs
  obtain ⟨hs4, -⟩ := hsym s3 hs3F.1 (by omega) hs3s
  have hs3le := hlow (m + 3 - s3) hs4 (by omega)
  have hsT : m + 2 - z + m ∈ W.erase x + W.erase y := by
    have := h.sum_mem hsW h.hm1 (by rw [hx]; omega)
    rwa [show m + 3 - z + (m - 1) = m + 2 - z + m by ring] at this
  have hsT' : m + 2 - z ∉ W.erase x + W.erase y := fun h' =>
    (h.hole1 (m + 2 - z) (by omega) (by omega) hs1 (by rw [hx]; omega)).1 h' hsT
  rcases h.hole_rule hsT' hzF.1 (by omega) (by omega) with h4 | h4
  · rw [hx, show 2 * 1 - (m + 2 - z) + z = 2 * z - m by ring,
      h.inR_iff_add (by omega) (by omega), show 2 * z - m + m = 2 * z by ring] at h4
    exact hts (by rwa [show t - 1 = 2 * z by omega])
  · omega

end E1N

end BridgePlan.Finite
