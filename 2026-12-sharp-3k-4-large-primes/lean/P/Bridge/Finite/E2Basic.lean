import P.Bridge.Finite.Common

/-!
# Lemma E2 (w4b.tex, `lem:w4b-E2`): setting, sum rule, hole rule, reflection symmetry

`W = B ⊆ [0, m]`, `m = 2a` even, `0, 1, m−1, m ∈ W`, `|W| = a + 1`, `A = W ∖ {α}`, `T = A + W`; the
residue `q` is missed by `T` and every other `s ∈ [1, m−1] ∖ W` has exactly one of `s, s + m` in `T`.
-/

open Finset
open scoped Pointwise

namespace BridgePlan.Finite

set_option linter.unusedSectionVars false

/-- Hypotheses of Lemma E2 (with `W = B`, `α = α₀`). -/
structure E2P (m α q : ℤ) (W : Finset ℤ) : Prop where
  hm : 6 ≤ m
  even : m % 2 = 0
  sub : InIcc W m
  h0 : (0 : ℤ) ∈ W
  h1 : (1 : ℤ) ∈ W
  hm1 : m - 1 ∈ W
  hmm : m ∈ W
  α1 : 1 ≤ α
  α2 : α ≤ m - 1
  αW : α ∈ W
  q0 : 0 ≤ q
  q2 : q ≤ m - 1
  card : 2 * (W.card : ℤ) = m + 2
  miss : ∀ t ∈ W.erase α + W, t % m ≠ q
  hole1 : ∀ s, 1 ≤ s → s ≤ m - 1 → s ∉ W → s ≠ q →
    (s ∈ W.erase α + W ↔ s + m ∉ W.erase α + W)

namespace E2P

variable {m α q : ℤ} {W : Finset ℤ} (h : E2P m α q W)
include h

theorem mpos : 0 < m := by linarith [h.hm]

theorem mem_le {w : ℤ} (hw : w ∈ W) : 0 ≤ w ∧ w ≤ m := h.sub w hw

/-- Sum rule: `u + v ∈ T` unless `u = v = α`. -/
theorem sum_mem {u v : ℤ} (hu : u ∈ W) (hv : v ∈ W) (hne : ¬ (u = α ∧ v = α)) :
    u + v ∈ W.erase α + W := by
  by_cases h1 : u = α
  · have h2 : v ≠ α := fun e => hne ⟨h1, e⟩
    rw [add_comm u v]; exact add_mem_add (mem_erase.2 ⟨h2, hv⟩) hu
  · exact add_mem_add (mem_erase.2 ⟨h1, hu⟩) hv

theorem q_ne_zero : q ≠ 0 := by
  intro e
  have := h.miss 0 (by have := h.sum_mem h.h0 h.h0 (by have := h.α1; omega); simpa using this)
  simp at this; exact this e.symm

theorem q1 : 1 ≤ q := by have := h.q_ne_zero; have := h.q0; omega

theorem q_notin : q ∉ W := by
  intro hq
  have := h.miss _ (h.sum_mem hq h.h0 (by have := h.α1; omega))
  rw [add_zero, Int.emod_eq_of_lt h.q0 (by linarith [h.q2])] at this; exact this rfl

theorem q_notT : q ∉ W.erase α + W := fun hq =>
  h.miss q hq (Int.emod_eq_of_lt h.q0 (by linarith [h.q2]))

theorem qm_notT : q + m ∉ W.erase α + W := fun hq =>
  h.miss _ hq (by rw [Int.add_emod_right, Int.emod_eq_of_lt h.q0 (by linarith [h.q2])])

/-- Hole rule (raw form): `H − w ∉ A`, and `H − w ∉ W` when `w ≠ α`. -/
theorem hole_rule {H w : ℤ} (hH : H ∉ W.erase α + W) (hw : w ∈ W) :
    (H - w ∉ W ∨ H - w = α) ∧ (w ≠ α → H - w ∉ W) := by
  constructor
  · by_contra hc; push Not at hc
    exact hH (by have := add_mem_add (mem_erase.2 ⟨hc.2, hc.1⟩) hw; rwa [sub_add_cancel] at this)
  · intro hwα hc
    exact hH (by have := add_mem_add (mem_erase.2 ⟨hwα, hw⟩) hc; rwa [add_sub_cancel] at this)

end E2P

namespace E2P

variable {m α q : ℤ} {W : Finset ℤ}

open E1P in
theorem reflect (h : E2P m α q W) (hq : 1 ≤ q) : E2P m (m - α) (m - q) (rf m W) := by
  have hm := h.hm
  have hT : ∀ z, z ∈ (rf m W).erase (m - α) + rf m W ↔ 2 * m - z ∈ W.erase α + W := by
    intro z; rw [← rf_erase, mem_rf_add]
  refine {
    hm := h.hm, even := h.even, sub := ?_, h0 := ?_, h1 := ?_, hm1 := ?_, hmm := ?_,
    α1 := (by linarith [h.α2]), α2 := (by linarith [h.α1]), αW := ?_, q0 := (by linarith [h.q2]),
    q2 := (by linarith), card := ?_, miss := ?_, hole1 := ?_ }
  · intro z hz; rw [mem_rf] at hz; have := h.sub _ hz; constructor <;> linarith [this.1, this.2]
  · rw [mem_rf, sub_zero]; exact h.hmm
  · rw [mem_rf]; exact h.hm1
  · rw [mem_rf, show m - (m - 1) = 1 by ring]; exact h.h1
  · rw [mem_rf, sub_self]; exact h.h0
  · rw [mem_rf, show m - (m - α) = α by ring]; exact h.αW
  · unfold rf; rw [card_image_of_injective _ (fun a b e => by simpa using e)]; exact h.card
  · intro t ht e
    rw [hT] at ht
    apply h.miss _ ht
    have hd := dvd_sub_emod m t
    rw [e] at hd
    apply emod_eq_of_dvd h.q0 (by linarith [h.q2])
    rw [show 2 * m - t - q = -(t - (m - q)) + m by ring]
    exact dvd_add (dvd_neg.2 hd) (dvd_refl m)
  · intro s h1 h2 hs hq'
    rw [mem_rf] at hs
    have := h.hole1 (m - s) (by omega) (by omega) hs (by omega)
    rw [hT, hT, show 2 * m - s = m - s + m by ring, show 2 * m - (s + m) = m - s by ring]
    tauto

end E2P

end BridgePlan.Finite
