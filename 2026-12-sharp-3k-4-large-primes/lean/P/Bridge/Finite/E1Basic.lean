import P.Bridge.Finite.Common

/-!
# Lemma E1, normalized setting: basic tools

Normalized data of w4b.tex, proof of Lemma `lem:w4b-E1`, after Step 2: `W ⊆ [0, m]` with
`0, 1, m−1, m ∈ W`; `A = W ∖ {x}`, `B = W ∖ {y}`, `x ≠ y` in `W ∩ [1, m−1]`; the missing residue is
`q = 2x` with `x ≤ (m−1)/2`; reflection `q − Λ = Λᶜ ∪ {x}` (eq. `eq:w4b-E1refl`) and the hole facts
of Step 3. Here: the sum rule, the hole rule, and counting runs by their ends.
-/

open Finset
open scoped Pointwise

namespace BridgePlan.Finite

/-- Normalized hypotheses of Lemma E1. -/
structure E1N (m x y : ℤ) (W : Finset ℤ) : Prop where
  hm : 3 ≤ m
  odd : m % 2 = 1
  sub : InIcc W m
  h0 : (0 : ℤ) ∈ W
  h1 : (1 : ℤ) ∈ W
  hm1 : m - 1 ∈ W
  hmm : m ∈ W
  x1 : 1 ≤ x
  x2 : 2 * x ≤ m - 1
  xW : x ∈ W
  y1 : 1 ≤ y
  y2 : y ≤ m - 1
  yW : y ∈ W
  xy : x ≠ y
  refl : ∀ s, s % m ≠ x → (inR W m s ↔ ¬ inR W m (2 * x - s))
  hole1 : ∀ s, 1 ≤ s → s ≤ m - 1 → s ∉ W → s ≠ 2 * x →
    (s ∈ W.erase x + W.erase y ↔ s + m ∉ W.erase x + W.erase y)
  holeq : 2 * x ∉ W.erase x + W.erase y
  holeq' : 2 * x + m ∉ W.erase x + W.erase y

set_option linter.unusedSectionVars false

namespace E1N

variable {m x y : ℤ} {W : Finset ℤ} (h : E1N m x y W)
include h

theorem mpos : 0 < m := by linarith [h.hm]

theorem inR_iff {s : ℤ} (h0 : 0 ≤ s) (h1 : s < m) : inR W m s ↔ s ∈ W := by
  unfold inR; rw [Int.emod_eq_of_lt h0 h1]

theorem inR_iff_sub {s : ℤ} (h0 : m ≤ s) (h1 : s < 2 * m) : inR W m s ↔ s - m ∈ W := by
  unfold inR
  rw [show s % m = (s - m) % m by rw [Int.sub_emod, Int.emod_self, sub_zero, Int.emod_emod]]
  rw [Int.emod_eq_of_lt (by linarith) (by linarith)]

theorem inR_iff_add {s : ℤ} (h0 : -m ≤ s) (h1 : s < 0) : inR W m s ↔ s + m ∈ W := by
  unfold inR
  rw [show s % m = (s + m) % m by rw [Int.add_emod_right]]
  rw [Int.emod_eq_of_lt (by linarith) (by linarith)]

theorem mem_le {w : ℤ} (hw : w ∈ W) : 0 ≤ w ∧ w ≤ m := h.sub w hw

/-- Sum rule: `u + v ∈ T` for `u, v ∈ W` unless `u = v ∈ {x, y}`. -/
theorem sum_mem {u v : ℤ} (hu : u ∈ W) (hv : v ∈ W) (hne : ¬ (u = v ∧ (u = x ∨ u = y))) :
    u + v ∈ W.erase x + W.erase y := by
  by_cases h1 : u ≠ x ∧ v ≠ y
  · exact add_mem_add (mem_erase.2 ⟨h1.1, hu⟩) (mem_erase.2 ⟨h1.2, hv⟩)
  by_cases h2 : v ≠ x ∧ u ≠ y
  · rw [add_comm u v]; exact add_mem_add (mem_erase.2 ⟨h2.1, hv⟩) (mem_erase.2 ⟨h2.2, hu⟩)
  exfalso; apply hne
  have hxy := h.xy
  push Not at h1 h2
  by_cases hux : u = x
  · subst hux
    by_cases hvx : v = u
    · exact ⟨hvx.symm, .inl rfl⟩
    · exact absurd (h2 hvx) hxy
  · have hvy := h1 hux
    subst hvy
    by_cases hvx : v = x
    · exact absurd hvx.symm hxy
    · exact ⟨h2 hvx, .inr (h2 hvx)⟩

theorem mem_T {t : ℤ} (ht : t ∈ W.erase x + W.erase y) :
    ∃ u ∈ W, ∃ v ∈ W, u ≠ x ∧ v ≠ y ∧ t = u + v := by
  obtain ⟨u, hu, v, hv, rfl⟩ := mem_add.1 ht
  exact ⟨u, (mem_erase.1 hu).2, v, (mem_erase.1 hv).2, (mem_erase.1 hu).1, (mem_erase.1 hv).1, rfl⟩

theorem x_lt_m : x < m := by linarith [h.x2, h.x1]

theorem q_notin : 2 * x ∉ W := by
  intro hq
  have hq' : (2 * x) % m ≠ x := by
    rw [Int.emod_eq_of_lt (by linarith [h.x1]) (by linarith [h.x2])]; linarith [h.x1]
  have := (h.refl (2 * x) hq').1 ((h.inR_iff (by linarith [h.x1]) (by linarith [h.x2])).2 hq)
  apply this; rw [sub_self]; exact (h.inR_iff le_rfl h.mpos).2 h.h0

/-- **Hole rule** (Step 3): if `H ∉ T`, `w ∈ W` and `0 ≤ H − w ≤ m`, then the residue of
`q − H + w` lies in `Λ`, unless `w = y` and `H = 2y`. -/
theorem hole_rule {H w : ℤ} (hH : H ∉ W.erase x + W.erase y) (hw : w ∈ W) (h0 : 0 ≤ H - w)
    (hm : H - w ≤ m) : inR W m (2 * x - H + w) ∨ (w = y ∧ H = 2 * y) := by
  have hx1 := h.x1; have hy1 := h.y1; have hx2 := h.x2; have hy2 := h.y2
  have hwb := h.mem_le hw
  set s := H - w with hs
  have hs0 : s ≠ 0 := by
    intro h0'; apply hH
    have := h.sum_mem hw h.h0 (by omega)
    rwa [show w + 0 = H by omega] at this
  have hsm : s ≠ m := by
    intro h0'; apply hH
    have := h.sum_mem hw h.hmm (by omega)
    rwa [show w + m = H by omega] at this
  have hs1 : 1 ≤ s := by omega
  have hs2 : s ≤ m - 1 := by omega
  have key : s ∉ W ∨ s = x ∨ (w = y ∧ s = y) := by
    by_cases hsW : s ∈ W
    · right
      by_cases hsx : s = x
      · exact .inl hsx
      · right
        by_cases hwy : w = y
        · refine ⟨hwy, ?_⟩
          by_contra hsy
          apply hH
          have := h.sum_mem hsW hw (by omega)
          rwa [show s + w = H by omega] at this
        · exfalso; apply hH
          have := h.sum_mem hsW hw (by omega)
          rwa [show s + w = H by omega] at this
    · exact .inl hsW
  rcases key with hsW | hsx | ⟨hwy, hsy⟩
  · left
    have hsx : s % m ≠ x := by
      rw [Int.emod_eq_of_lt (by omega) (by omega)]; intro e; exact hsW (e ▸ h.xW)
    have := (h.refl s hsx).1
    have hnot : ¬ inR W m s := by rwa [h.inR_iff (by omega) (by omega)]
    by_contra hc
    exact hnot ((h.refl s hsx).2 (by rwa [show 2 * x - s = 2 * x - H + w by omega]))
  · left; rw [show 2 * x - H + w = x by omega]; exact (h.inR_iff (by omega) (by omega)).2 h.xW
  · right; exact ⟨hwy, by omega⟩

end E1N

end BridgePlan.Finite
