/-
The small-excess theorem from the finite propositions (TARGET 3, `SmallExcessTarget`):
Conjecture 1.2 of arXiv:2402.15028v1 for excess `r ≤ 3` at every prime, assuming only `FPsmall`
(the primes `p ≤ 29`) and `FP r` for `r ≤ 3` (the primes `p > 29`), see FP.lean.

For `p > 29` the pair form follows from the trio form restricted to `trioR ≤ 3`
(`concl_of_trio`, CheapBridge.lean).  A failure of the trio form gives an extremal failure with
sorted sizes and `0 ≤ trioR ≤ 3` (`exists_extremal`, `Extremal.exists_sorted`,
`Bad.zero_le_trioR`); after labelling and normalisation it satisfies `Q r` (Reduction.lean), and
`FP r` then solves it, a contradiction (`Extremal.false_of_FP`).
-/
import LowDensity.SmallExcess.Reduction

open Finset
open scoped Pointwise

namespace LowDensity.SmallExcess

open LowDensity

/-- TARGET 3 from the finite propositions: Conjecture 1.2 for excess `≤ 3` at every prime. -/
theorem smallExcessTarget_of_FP (hs : FPsmall) (hFP : ∀ r : ℕ, r ≤ 3 → FP r) :
    SmallExcessTarget := by
  intro p _ A B hyp hk
  by_cases hp : p ≤ 29
  · exact hs p hp A B hyp hk
  · refine concl_of_trio (k := 3) (fun A' B' C' hadm hk' => ?_) A B hyp hk
    by_contra hns
    obtain ⟨A₁, B₁, C₁, hext, hle⟩ := exists_extremal (⟨hadm, hns⟩ : Bad A' B' C')
    obtain ⟨A₂, B₂, C₂, hext', hr, h1, h2⟩ := hext.exists_sorted
    exact Extremal.false_of_FP hext' hFP (by omega) h1 h2 (by rw [hr]; exact hle.trans hk')

end LowDensity.SmallExcess

#print axioms LowDensity.SmallExcess.smallExcessTarget_of_FP
