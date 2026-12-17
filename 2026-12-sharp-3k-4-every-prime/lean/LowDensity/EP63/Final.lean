/-
The every-prime theorem at the constant 63/4.

Conjecture 1.2 of D. J. Grynkiewicz, arXiv:2402.15028v1 (with both corrections, as formalised in
`LowDensity/Statement.lean`) holds for every prime `p` and all `A, B ⊆ ZMod p` with
`4p ≥ 63 (r + 3)`, where `r = |A + B| - |A| - |B|`.

Assembly: `conjecture12_EP63_of_small` (`LargePrime/EveryPrime.lean`: low density `p ≥ 230 (r + 3)`,
Theorem E for `r + 3 ≥ 3000`, the banded cells for `16 ≤ r + 3 ≤ 2999`), with its hypothesis, the case
`r ≤ 12`, supplied by `Extremal.ep63_small_false` (`EP63/Small.lean`).
-/
import LowDensity.LargePrime.EveryPrime
import LowDensity.EP63.Small

namespace LowDensity

/-- **The every-prime theorem at 63/4.** For every prime `p` and all `A, B ⊆ ZMod p` satisfying the
hypotheses of Conjecture 1.2 with `63 (r + 3) ≤ 4p`, the conclusion of Conjecture 1.2 holds. -/
theorem conjecture12_EP63 :
    ∀ (p : ℕ) [Fact p.Prime] (A B : Finset (ZMod p)), Hyp A B →
      63 * (excess A B + 3) ≤ 4 * (p : ℤ) → Concl A B :=
  conjecture12_EP63_of_small
    (fun _ _ _ _ _ h hab hbc hr h63 => h.ep63_small_false hab hbc hr h63)

end LowDensity

#print axioms LowDensity.conjecture12_EP63
