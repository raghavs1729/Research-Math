/-
FINAL THEOREMS with Proposition 2.11 proved.

The integer 3k-4 theorem (`Int/Main.lean`, `intThreeKFour`) gives Proposition 2.11, (3) ⇒ (1), of
arXiv:2402.15028v1 for excess r ≥ 0 (`IntThreeKFour.lean`), and Vosper's theorem gives the case
r = -1 (`Vosper.lean`).  Hence Conjecture 1.2 of that paper (both tentative corrections included,
statement in `Statement.lean`) holds whenever p ≥ 230 (r + 3).

This file contains:
* `prop211Published` — Proposition 2.11, (3) ⇒ (1), for r ≥ 0: an unconditional theorem;
* `lowDensity_230_of_excessZero`, `smallSet_230_of_excessZero` — intermediate versions that still
  assume `KnownExcessZero p` (Conjecture 1.2 for r = 0, as asserted on p. 6 of arXiv:2402.15028v1).
  That last assumption is removed in `MainZ.lean` (`lowDensity_230_unconditional`,
  `smallSet_230_unconditional`), which are the final theorems, with no hypotheses.
-/
import LowDensity.Final5
import LowDensity.Int.Main

namespace LowDensity

/-- Proposition 2.11, (3) ⇒ (1), for excess `r ≥ 0`: a theorem. -/
theorem prop211Published (p : ℕ) [Fact p.Prime] : Prop211Published p :=
  prop211Published_of_int intThreeKFour

theorem lowDensity_230_of_excessZero
    (hK : ∀ (p : ℕ) [Fact p.Prime], KnownExcessZero p) : LowDensityTarget 230 :=
  lowDensity_230_vosper (fun p _ => prop211Published p) hK

theorem smallSet_230_of_excessZero
    (hK : ∀ (p : ℕ) [Fact p.Prime], KnownExcessZero p) : SmallSetTarget 230 :=
  smallSet_230_vosper (fun p _ => prop211Published p) hK

end LowDensity

#print axioms LowDensity.intThreeKFour
#print axioms LowDensity.prop211Published
#print axioms LowDensity.lowDensity_230_of_excessZero
#print axioms LowDensity.smallSet_230_of_excessZero
