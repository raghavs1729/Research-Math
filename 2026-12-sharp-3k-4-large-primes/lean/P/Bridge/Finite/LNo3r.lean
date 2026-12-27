import P.Bridge.Finite.LNo3
import P.Bridge.Finite.LReflB
import P.Bridge.Finite.LNo3o

/-!
# Lemma L, no neighbour, step (iii): the reflection and the conclusion

The reflection `x ↦ l − x`, `y ↦ m − y` maps the data of step (iii) to the same data with
`w ↦ l + 1 − w`, preserving the labels; it exchanges the two sides of `w`. Conclusion of step (iii):
the cover, or few runs.
-/

open Finset
open scoped Pointwise

namespace BridgePlan.Finite

open E1P

set_option linter.unusedSectionVars false

namespace N3

variable {l m a b p q w : ℤ} {A B : Finset ℤ} (h : N3 l m a b p q w A B)
include h

theorem rf : N3 l m a b p (l - q) (l + 1 - w) (rf l A) (rf m B) := by
  have hl := h.lpos; have hlm := h.nb.hl
  obtain ⟨hw3, hwl2, -⟩ := h.wf
  have hql : q ≤ l - 1 := by
    have := h.nb.lq.hq2; have := h.nb.lq.q_ne_l; omega
  have hT' := rf_add l m A B
  have hB'' : resid (E1P.rf m B) l = (resid B l).image (fun r => (l + m - r) % l) := by
    rw [resid_rf_eq]
    apply image_congr
    intro r _
    simp only
    rw [show l + m - r = (m - r) + l * 1 by ring, Int.add_mul_emod_self_left]
  refine ⟨⟨h.nb.lq.rf hql, ?_, ?_, hlm⟩, ?_, by omega, by omega, ?_, ?_⟩
  · rw [mem_rf]; simpa [hlm] using h.nb.hm1B
  · rw [mem_rf, show m - (m - 1) = 1 by ring]; exact h.nb.h1B
  · rw [hT', card_resid_rf _ _ (by omega)]; exact h.hbig
  · intro hw'
    rw [hT'] at hw'
    obtain ⟨t, ht, e⟩ := mem_resid.1 hw'
    apply h.hw
    refine mem_resid.2 ⟨l + m - t, mem_rf.1 ht, ?_⟩
    have hd : l ∣ t - (l + 1 - w) := by rw [← e]; exact dvd_sub_emod l t
    exact emod_eq_of_dvd h.hw0 h.hwl (by
      rw [show l + m - t - w = -(t - (l + 1 - w)) + l * 1 by omega]
      exact dvd_add (dvd_neg.2 hd) (dvd_mul_right l 1))
  · rw [hT', hB'', betaR_rf (l + m) l (by omega) (A + B) (resid B l)
      (fun r hr => resid_bd (by omega) hr)]
    exact h.hβ

theorem outer_rf {x : ℤ} : outerW (l + 1 - w) l (E1P.rf l A) (E1P.rf m B) (l - x) ↔ outerW w l A B x := by
  have hlm := h.nb.hl
  unfold outerW
  rw [rf_add, mem_rf, show l + m - (l + 1 - w + l - (l - x)) = w + l - x by omega]

/-- **Step (iii)**: the cover, or few runs. -/
theorem conclude (hCS : CritSplitHyp) (hnf : ¬ FewRuns A B m) :
    ∃ w' : ℤ, ∀ s : ℤ, s % p ∉ resid (A + B) p → ∃ j, 0 ≤ j ∧ j ≤ l - 1 ∧ (w' - j - s) % p = 0 := by
  rcases h.labels hCS with hin | hout
  · exact h.cover_inner hin
  · exfalso
    apply hnf
    rcases h.outer_split hCS hout with hL | hR
    · -- reflect
      have hr := h.rf
      have hl := h.lpos
      obtain ⟨hw3, hwl2, -⟩ := h.wf
      apply fewRuns_rf (l := l)
      apply hr.outer_left
      · intro x' hx' h1 h2
        have hx := mem_rf.1 hx'
        rw [show x' = l - (l - x') by ring, h.outer_rf]
        exact hout _ hx (by omega) (by omega)
      · intro y' hy' h1 h2
        exact hL _ (mem_rf.1 hy') (by omega) (by omega)
    · exact h.outer_left hout hR

end N3

end BridgePlan.Finite
