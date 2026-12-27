import P.Bridge.Finite.LNo41
import P.Bridge.Finite.LNo42b
import P.Bridge.Finite.LNo42c
import P.Bridge.Finite.LNo43

/-!
# Lemma L, no neighbour: step (iv) assembled (w4b l.1190–1229)

The four cases by `2 ∈ B` and `N = l − 1 ∈ B`: both (`case41`); `N ∈ B`, `2 ∉ B` (`case_q`,
`case_q1`); `2 ∈ B`, `N ∉ B` (the reflection `x ↦ l − x`, `y ↦ m − y` swaps `2` and `N` in `B`);
neither: the duplications at `2` and at `N` coincide unless `q ∈ {1, N}`, and `q = 1` reflects to
`q = N` (`case43`).
-/

open Finset
open scoped Pointwise

namespace BridgePlan.Finite

set_option linter.unusedSectionVars false

theorem mem_rf_iff {c z : ℤ} {X : Finset ℤ} : z ∈ E1P.rf c X ↔ c - z ∈ X := by
  unfold E1P.rf
  simp only [mem_image]
  constructor
  · rintro ⟨x, hx, rfl⟩; rwa [show c - (c - x) = x by ring]
  · intro h; exact ⟨c - z, h, by ring⟩

namespace N4

variable {l m a b p q : ℤ} {A B : Finset ℤ} (h : N4 l m a b p q A B)
include h

/-- Step (iv.2) in both orientations. -/
theorem case42 (hNB : l - 1 ∈ B) (h2B : (2 : ℤ) ∉ B) (hnf : ¬ FewRuns A B m) : False := by
  have h' : N42 l m a b p q A B := ⟨h, hNB, h2B⟩
  by_cases hq1 : q = 1
  · exact h'.case_q1 hq1 hnf
  · exact h'.case_q hq1 hnf

/-- Step (iv): no neighbour, `|T mod l| ≥ l − 1`, forces few runs. -/
theorem fewRuns (hK : KneserRes) (hQL : QuotLemmaHyp) : FewRuns A B m := by
  by_contra hnf
  have hl := h.lpos; have hlm := h.nb.hl
  have hr := h.rf
  have hnf' : ¬ FewRuns (E1P.rf l A) (E1P.rf m B) m := fun hf => hnf (fewRuns_rf hf)
  have e2 : (2 : ℤ) ∈ E1P.rf m B ↔ l - 1 ∈ B := by
    rw [mem_rf_iff, show m - 2 = l - 1 by omega]
  have eN : l - 1 ∈ E1P.rf m B ↔ (2 : ℤ) ∈ B := by
    rw [mem_rf_iff, show m - (l - 1) = 2 by omega]
  by_cases h2B : (2 : ℤ) ∈ B <;> by_cases hNB : l - 1 ∈ B
  · exact h.case41 hK hQL h2B hNB hnf
  · exact hr.case42 (eN.2 h2B) (fun h' => hNB (e2.1 h')) hnf'
  · exact h.case42 hNB h2B hnf
  · -- neither
    have hq := h.nb.lq
    by_cases hqN : q = l - 1
    · exact h.case43 hK h2B hNB hqN hnf
    by_cases hq1 : q = 1
    · exact hr.case43 hK (fun h' => hNB (e2.1 h')) (fun h' => h2B (eN.1 h')) (by omega) hnf'
    have hT2 := (h.nb.two_mem h.hbig).1
    have hTp := (h.nb.two_mem h.hbig).2
    have d2 : (2 : ℤ) + l ∈ A + B := by
      rcases h.at2 with ⟨h', -⟩ | ⟨-, h', -⟩ | ⟨-, -, hd⟩
      · exact absurd h' h2B
      · exact absurd h' hq1
      · exact hd
    have dN : l - 1 ∈ A + B := by
      rcases h.atN with ⟨h', -⟩ | ⟨-, h', -⟩ | ⟨-, -, hd⟩
      · exact absurd h' hNB
      · exact absurd h' hqN
      · exact hd
    have := h.dup_unique (s := 2) (s' := l - 1) le_rfl (by omega) h2B hT2 d2 (by omega) le_rfl
      hNB dN (by rw [show l - 1 + l = 2 * l - 1 by ring]; exact hTp)
    omega

end N4

/-- **Step (iv)** of the no-neighbour case, from Kneser and the quotient lemma (the statement of
`NoNbIVHyp`). -/
theorem noNbIV_proof (hK : KneserRes) (hQL : QuotLemmaHyp) :
    ∀ (l m a b p q : ℤ) (A B : Finset ℤ), NB l m a b p q A B →
      l - 1 ≤ ((resid (A + B) l).card : ℤ) →
      (((resid (A + B) l).card : ℤ) = l ∨
        ∃ w, 0 ≤ w ∧ w < l ∧ w ∉ resid (A + B) l ∧ betaR (A + B) l (resid B l) ≠ 0) →
      FewRuns A B m :=
  fun _ _ _ _ _ _ _ _ hnb hbig hcase => (N4.mk hnb hbig hcase).fewRuns hK hQL

end BridgePlan.Finite
