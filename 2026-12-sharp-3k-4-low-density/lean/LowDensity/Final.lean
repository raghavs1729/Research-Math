/-
FINAL THEOREMS (milestone 1).

Conjecture 1.2 of D. J. Grynkiewicz, arXiv:2402.15028v1 (both tentative corrections included,
statement in `Statement.lean`) holds whenever p ≥ 3000 (r + 3); in particular whenever
|B| ≤ p / 3000.

Assumed, as explicit hypotheses (published results not in mathlib), see `Inputs.lean`, `Density.lean`:
* `Prop211Published p` — arXiv:2402.15028v1, Proposition 2.11, implication (3) ⇒ (1), for trios
                          of excess r ≥ 0;
* `KnownSmallExcess p` — Conjecture 1.2 for r ≤ 0, as asserted on p. 6 of arXiv:2402.15028v1
                          ("Small r": r = -1 by Vosper's theorem; r = 0 "without restriction",
                          derived there from Hamidoune–Rødseth and Grynkiewicz's Theorem 4.1 of
                          the paper's reference on |A+B| = |A|+|B|, with Vosper duality).
Everything else is proved here; the numeric certificate is evaluated in the Lean kernel.
-/
import LowDensity.Main
import LowDensity.Certificate
import LowDensity.Inputs

namespace LowDensity

theorem lowDensity_3000
    (hP : ∀ (p : ℕ) [Fact p.Prime], Prop211Published p)
    (hK : ∀ (p : ℕ) [Fact p.Prime], KnownSmallExcess p) : LowDensityTarget 3000 :=
  lowDensityTarget_3000_of_cert (fun p _ => prop211_of_published (hP p) (hK p)) hK
    Cert.certBasic3000

theorem smallSet_3000
    (hP : ∀ (p : ℕ) [Fact p.Prime], Prop211Published p)
    (hK : ∀ (p : ℕ) [Fact p.Prime], KnownSmallExcess p) : SmallSetTarget 3000 :=
  smallSetTarget_of_lowDensityTarget 3000 (lowDensity_3000 hP hK)

/-- The same at a single prime: only the two inputs at that prime are used. -/
theorem lowDensity_3000_at (p : ℕ) [Fact p.Prime] (P : Prop211Published p)
    (K : KnownSmallExcess p) (A B C : Finset (ZMod p)) (hadm : Admissible A B C)
    (hdense : (3000 : ℤ) * (trioR A B C + 3) ≤ p) : Solved (trioR A B C) A B C :=
  trio_lowDensity (prop211_of_published P K) K Cert.certBasic3000 A B C hadm hdense

end LowDensity

#print axioms LowDensity.lowDensity_3000
#print axioms LowDensity.smallSet_3000
#print axioms LowDensity.lowDensity_3000_at
