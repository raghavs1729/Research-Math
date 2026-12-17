/-
FINAL THEOREMS (milestone 2).

Conjecture 1.2 of D. J. Grynkiewicz, arXiv:2402.15028v1 (both tentative corrections included,
statement in `Statement.lean`) holds whenever p ≥ 1040 (r + 3); in particular whenever
|B| ≤ p / 1040.

Assumed, as explicit hypotheses (published results not in mathlib), see `Inputs.lean`, `Density.lean`:
* `Prop211Published p` — arXiv:2402.15028v1, Proposition 2.11, implication (3) ⇒ (1), for trios
                          of excess r ≥ 0;
* `KnownSmallExcess p` — Conjecture 1.2 for r ≤ 0, as asserted on p. 6 of arXiv:2402.15028v1.
Everything else is proved here; the numeric certificates are evaluated in the Lean kernel
(`Certificate2.lean`, `decide +kernel`, no `native_decide`).
-/
import LowDensity.Main2
import LowDensity.Certificate2
import LowDensity.Inputs

namespace LowDensity

theorem lowDensity_1040
    (hP : ∀ (p : ℕ) [Fact p.Prime], Prop211Published p)
    (hK : ∀ (p : ℕ) [Fact p.Prime], KnownSmallExcess p) : LowDensityTarget 1040 :=
  lowDensityTarget_of_certFull 1040 (by norm_num)
    (fun p _ => prop211_of_published (hP p) (hK p)) hK
    (by simpa [Cert.CertFull1040] using Cert.certFull1040)

theorem smallSet_1040
    (hP : ∀ (p : ℕ) [Fact p.Prime], Prop211Published p)
    (hK : ∀ (p : ℕ) [Fact p.Prime], KnownSmallExcess p) : SmallSetTarget 1040 :=
  smallSetTarget_of_lowDensityTarget 1040 (lowDensity_1040 hP hK)

theorem lowDensity_1200
    (hP : ∀ (p : ℕ) [Fact p.Prime], Prop211Published p)
    (hK : ∀ (p : ℕ) [Fact p.Prime], KnownSmallExcess p) : LowDensityTarget 1200 :=
  lowDensityTarget_of_certFull 1200 (by norm_num)
    (fun p _ => prop211_of_published (hP p) (hK p)) hK
    (by simpa [Cert.CertFull1200] using Cert.certFull1200)

/-- The same at a single prime, in trio form: only the two inputs at that prime are used. -/
theorem lowDensity_1040_at (p : ℕ) [Fact p.Prime] (P : Prop211Published p)
    (K : KnownSmallExcess p) (A B C : Finset (ZMod p)) (hadm : Admissible A B C)
    (hdense : (1040 : ℤ) * (trioR A B C + 3) ≤ p) : Solved (trioR A B C) A B C :=
  trio_lowDensity_full 1040 (by norm_num) (prop211_of_published P K) K
    (by simpa [Cert.CertFull1040] using Cert.certFull1040) A B C hadm (by simpa using hdense)

end LowDensity

#print axioms LowDensity.lowDensity_1040
#print axioms LowDensity.smallSet_1040
#print axioms LowDensity.lowDensity_1200
#print axioms LowDensity.lowDensity_1040_at
