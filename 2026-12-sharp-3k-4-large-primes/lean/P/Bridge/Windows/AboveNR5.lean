import P.Bridge.Windows.AboveNR4

/-!
# Above four: Lemma noreversal (w5 `lem:noreversal`)

For `b ≤ a` and `Q = b - supp V`: every `q ∈ Q` is `≥` every `u ∈ supp U`.
Assembly of parts 1–4: a reversed pair gives a gap pair, hence `a = b`, the shape
`f = 1_{[0,α₁] ∪ [c,a]}`, and the tripling contradiction (after reflecting, if `α₁ < β₁`).
-/

open Set

namespace BridgePlan.Above

namespace Kept

variable {C : Cfg} {a b : ℝ} (h : Kept C a b)
include h

/-- **Lemma noreversal.** -/
theorem noreversal (hba : b ≤ a) {u v : ℝ} (hu : InSupp (PU C (a + b)) u)
    (hv : InSupp (PV C (a + b)) v) : u ≤ b - v := by
  by_contra hlt
  push Not at hlt
  obtain ⟨q, u, hu, hq, hqu, gU, gQ⟩ := h.min_pair hba ⟨u, v, hu, hv, hlt⟩
  obtain ⟨hab, hσ, hd, hAuq, hBuq, eqAB, e1, e2⟩ := h.gap_facts hba hu hq hqu gU gQ
  obtain ⟨c, hcu, hca, hAc, hAac⟩ := h.right_block hba hu hq hqu gU gQ
  obtain ⟨α₁, hα0, hαq, hAα, hAα0⟩ := h.left_block hba hu hq hqu gU gQ
  obtain ⟨hu0, huh, -⟩ := h.supp_PU hu
  have ha2 : a < 2 := by have := h.hmin; rw [← hab, min_self] at this; exact this
  have hua : u ≤ a := by linarith [h.hha]
  have hFu : C.A u - C.A 0 = u / 2 := by have := eqAB u hu0 hua; linarith
  have hα : α₁ = u / 2 := by linarith
  have hmA := h.massA
  have hsum : α₁ + (a - c) = 1 := by linarith
  have h2α : 2 * α₁ < c := by linarith
  have hc1 : 1 < c := by linarith
  have hα0' : 0 < α₁ := by linarith
  -- `B` has the same shape
  have q1 := eqAB α₁ hα0 (by linarith)
  have q2 := eqAB c (by linarith) hca
  have q3 := eqAB a (by linarith [h.ha1]) le_rfl
  have hB1 : C.B α₁ - C.B 0 = α₁ := by linarith
  have hB2 : C.B c = C.B α₁ := by linarith
  have hB3 : C.B a - C.B c = a - c := by linarith
  have hA2 : C.A c = C.A α₁ := by linarith
  rcases le_total (a - c) α₁ with hβα | hαβ
  · exact tripling C a α₁ c h.ha2 hα0' hsum h2α hc1 hca hβα hAα0 hA2 hAac hB1 hB2 hB3
  · -- reflect
    apply tripling (C.refl a b) a (a - c) (a - α₁) h.ha2 (by linarith) (by linarith) (by linarith)
      (by linarith) (by linarith) (by linarith)
    · rw [Cfg.refl_A, Cfg.refl_A]; rw [show a - (a - c) = c by ring, sub_zero]; linarith
    · rw [Cfg.refl_A, Cfg.refl_A]; rw [show a - (a - α₁) = α₁ by ring, show a - (a - c) = c by ring]
      linarith
    · rw [Cfg.refl_A, Cfg.refl_A]; rw [show a - (a - α₁) = α₁ by ring, sub_self]; linarith
    · rw [Cfg.refl_B, Cfg.refl_B, ← hab]; rw [show a - (a - c) = c by ring, sub_zero]; linarith
    · rw [Cfg.refl_B, Cfg.refl_B, ← hab]
      rw [show a - (a - α₁) = α₁ by ring, show a - (a - c) = c by ring]; linarith
    · rw [Cfg.refl_B, Cfg.refl_B, ← hab]; rw [show a - (a - α₁) = α₁ by ring, sub_self]; linarith

end Kept

end BridgePlan.Above
