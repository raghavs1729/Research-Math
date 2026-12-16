/-
FINAL THEOREMS (two filters).

Conjecture 1.2 of D. J. Grynkiewicz, arXiv:2402.15028v1 (both tentative corrections included,
statement in `Statement.lean`) holds whenever p ≥ 230 (r + 3); in particular whenever
|B| ≤ p / 230.

Assumed, as explicit hypotheses (published results not in mathlib), see `Inputs.lean`, `Density.lean`:
* `Prop211Published p` — arXiv:2402.15028v1, Proposition 2.11, implication (3) ⇒ (1), for trios
                          of excess r ≥ 0;
* `KnownSmallExcess p` — Conjecture 1.2 for r ≤ 0, as asserted on p. 6 of arXiv:2402.15028v1.
Everything else is proved here; the numeric certificate is evaluated in the Lean kernel
(`Certificate4.lean`, `decide +kernel`, no `native_decide`).
Compared with `Final3.lean` the new ingredient is the degree-3 filter of `Filter4.lean`; the
certificate uses, at each parameter box, either the degree-4 or the degree-3 filter.
-/
import LowDensity.Main4
import LowDensity.Certificate4
import LowDensity.Inputs

namespace LowDensity

theorem lowDensity_230
    (hP : ∀ (p : ℕ) [Fact p.Prime], Prop211Published p)
    (hK : ∀ (p : ℕ) [Fact p.Prime], KnownSmallExcess p) : LowDensityTarget 230 :=
  lowDensityTarget_of_cert4 230 (by norm_num)
    (fun p _ => prop211_of_published (hP p) (hK p)) hK
    (by simpa using Cert.certFor4_230)

theorem smallSet_230
    (hP : ∀ (p : ℕ) [Fact p.Prime], Prop211Published p)
    (hK : ∀ (p : ℕ) [Fact p.Prime], KnownSmallExcess p) : SmallSetTarget 230 :=
  smallSetTarget_of_lowDensityTarget 230 (lowDensity_230 hP hK)

/-- The same at a single prime, in trio form: only the two inputs at that prime are used. -/
theorem lowDensity_230_at (p : ℕ) [Fact p.Prime] (P : Prop211Published p)
    (K : KnownSmallExcess p) (A B C : Finset (ZMod p)) (hadm : Admissible A B C)
    (hdense : (230 : ℤ) * (trioR A B C + 3) ≤ p) : Solved (trioR A B C) A B C :=
  trio_lowDensity4 230 (by norm_num) (prop211_of_published P K) K
    (by simpa using Cert.certFor4_230) A B C hadm (by simpa using hdense)

end LowDensity

#print axioms LowDensity.lowDensity_230
#print axioms LowDensity.smallSet_230
#print axioms LowDensity.lowDensity_230_at
