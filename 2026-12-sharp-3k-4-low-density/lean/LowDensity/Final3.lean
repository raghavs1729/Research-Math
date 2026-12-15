/-
FINAL THEOREMS (improved constant).

Conjecture 1.2 of D. J. Grynkiewicz, arXiv:2402.15028v1 (both tentative corrections included,
statement in `Statement.lean`) holds whenever p ≥ 570 (r + 3); in particular whenever
|B| ≤ p / 570.

Assumed, as explicit hypotheses (published results not in mathlib), see `Inputs.lean`, `Density.lean`:
* `Prop211Published p` — arXiv:2402.15028v1, Proposition 2.11, implication (3) ⇒ (1), for trios
                          of excess r ≥ 0;
* `KnownSmallExcess p` — Conjecture 1.2 for r ≤ 0, as asserted on p. 6 of arXiv:2402.15028v1.
Everything else is proved here; the numeric certificate is evaluated in the Lean kernel
(`Certificate3.lean`, `decide +kernel`, no `native_decide`).
Compared with `Final2.lean` the only new ingredient is the improved inner-mass bound of
`Filter3.lean`.
-/
import LowDensity.Main3
import LowDensity.Certificate3
import LowDensity.Inputs

namespace LowDensity

theorem lowDensity_570
    (hP : ∀ (p : ℕ) [Fact p.Prime], Prop211Published p)
    (hK : ∀ (p : ℕ) [Fact p.Prime], KnownSmallExcess p) : LowDensityTarget 570 :=
  lowDensityTarget_of_cert3 570 (by norm_num)
    (fun p _ => prop211_of_published (hP p) (hK p)) hK
    (by simpa using Cert.certFor3_570)

theorem smallSet_570
    (hP : ∀ (p : ℕ) [Fact p.Prime], Prop211Published p)
    (hK : ∀ (p : ℕ) [Fact p.Prime], KnownSmallExcess p) : SmallSetTarget 570 :=
  smallSetTarget_of_lowDensityTarget 570 (lowDensity_570 hP hK)

/-- The same at a single prime, in trio form: only the two inputs at that prime are used. -/
theorem lowDensity_570_at (p : ℕ) [Fact p.Prime] (P : Prop211Published p)
    (K : KnownSmallExcess p) (A B C : Finset (ZMod p)) (hadm : Admissible A B C)
    (hdense : (570 : ℤ) * (trioR A B C + 3) ≤ p) : Solved (trioR A B C) A B C :=
  trio_lowDensity3 570 (by norm_num) (prop211_of_published P K) K
    (by simpa using Cert.certFor3_570) A B C hadm (by simpa using hdense)

theorem lowDensity_600
    (hP : ∀ (p : ℕ) [Fact p.Prime], Prop211Published p)
    (hK : ∀ (p : ℕ) [Fact p.Prime], KnownSmallExcess p) : LowDensityTarget 600 :=
  lowDensityTarget_of_cert3 600 (by norm_num)
    (fun p _ => prop211_of_published (hP p) (hK p)) hK
    (by simpa using Cert.certFor3_600)

end LowDensity

#print axioms LowDensity.lowDensity_570
#print axioms LowDensity.smallSet_570
#print axioms LowDensity.lowDensity_570_at
#print axioms LowDensity.lowDensity_600
