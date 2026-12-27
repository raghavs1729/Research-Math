import P.Bridge.Finite.LCase2
import P.Bridge.Finite.LCase45
import P.Bridge.Finite.LCase3a

/-!
# Lemma L: a neighbour of an endpoint in `B` (w4b l.986–1052)

If `1 ∈ B` or `m − 1 ∈ B`, then `A` or `B` has at most three runs in some step `≤ m`, given that the
reprojection configuration (`Reproj`) itself leads to few runs (proved separately, `LReproj.lean`).
-/

open Finset
open scoped Pointwise

namespace BridgePlan.Finite

set_option linter.unusedSectionVars false

namespace LQ

variable {l m a b p q : ℤ} {A B : Finset ℤ} (h : LQ l m a b p q A B)
include h

/-- The five cases with `1 ∈ B`. -/
theorem nb1 (h1B : 1 ∈ B) (hRP : Reproj l m A B → FewRuns A B m) : FewRuns A B m := by
  by_cases hrp : Reproj l m A B
  · exact hRP hrp
  have hq2 := h.hq2
  by_cases ho1 : outer q m A B 1
  · by_cases hm1B : m - 1 ∈ B
    · exact h.case2 h1B ho1 hm1B
    · obtain ⟨z, hzF, hzB, hz0, hzu⟩ := h.exists_z
      by_cases hUQ : ∃ t, 1 ≤ t ∧ t < m - q ∧ m - t ∈ B
      · exact h.case4 h1B ho1 hm1B hUQ hzF hzu hrp
      · push Not at hUQ
        have hUQ' : ∀ t, 1 ≤ t → t < m - q → m - t ∉ B := fun t h1 h2 => hUQ t h1 h2
        rcases lt_or_gt_of_ne (show z ≠ q from h.ne_q hzF) with hzq | hzq
        · exact (h.case5 h1B hm1B hUQ' hzu hzq hrp).elim
        · have c := h.case3_setup h1B ho1 hm1B hUQ' hzF hzB hzu hzq hrp
          by_cases hex : ∃ y ∈ B, 0 < y ∧ y < q ∧ ¬ outer q m A B y
          · exact c.case3a hex
          · push Not at hex
            exact c.case3b hex
  · exact h.case1 h1B ho1

end LQ

/-- **Neighbour part of Lemma L.** -/
theorem LD.neighbour {l m a b p : ℤ} {A B : Finset ℤ} (h : LD l m a b p A B)
    (hRP : ∀ A' B' : Finset ℤ, LD l m a b p A' B' → Reproj l m A' B' → FewRuns A' B' m)
    (hnb : 1 ∈ B ∨ m - 1 ∈ B) : FewRuns A B m := by
  obtain ⟨q, hq⟩ := h.toLQ
  by_cases h1B : 1 ∈ B
  · exact hq.nb1 h1B (hRP A B h)
  · have hm1B : m - 1 ∈ B := hnb.resolve_left h1B
    have hr := hq.rf (hq.q_lt_l hnb)
    apply fewRuns_rf (l := l)
    exact hr.nb1 (E1P.mem_rf.2 (by simpa using hm1B)) (hRP _ _ hr.ld)

end BridgePlan.Finite
