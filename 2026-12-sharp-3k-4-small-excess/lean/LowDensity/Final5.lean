/-
FINAL THEOREMS with the case r = -1 proved (Vosper's theorem, `Vosper.lean`).

Conjecture 1.2 of D. J. Grynkiewicz, arXiv:2402.15028v1 (both tentative corrections included,
statement in `Statement.lean`) holds whenever p ≥ 230 (r + 3), assuming only:
* `Prop211Published p` — arXiv:2402.15028v1, Proposition 2.11, implication (3) ⇒ (1), for trios
                          of excess r ≥ 0;
* `KnownExcessZero p`  — Conjecture 1.2 for r = 0, as asserted on p. 6 of arXiv:2402.15028v1
                          ("true without restriction for r = 0").
-/
import LowDensity.Final4
import LowDensity.Vosper

namespace LowDensity

theorem lowDensity_230_vosper
    (hP : ∀ (p : ℕ) [Fact p.Prime], Prop211Published p)
    (hK : ∀ (p : ℕ) [Fact p.Prime], KnownExcessZero p) : LowDensityTarget 230 :=
  lowDensity_230 hP (fun p _ => knownSmallExcess_of_excessZero (hK p))

theorem smallSet_230_vosper
    (hP : ∀ (p : ℕ) [Fact p.Prime], Prop211Published p)
    (hK : ∀ (p : ℕ) [Fact p.Prime], KnownExcessZero p) : SmallSetTarget 230 :=
  smallSet_230 hP (fun p _ => knownSmallExcess_of_excessZero (hK p))

end LowDensity

#print axioms LowDensity.lowDensity_230_vosper
#print axioms LowDensity.smallSet_230_vosper
