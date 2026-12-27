import P.Bridge.Finite.W4bDefs

/-!
# Lemma L of w4b.tex (`lem:w4b-L`), integer form (statement only)

Data of input (I5) at loss two with unequal diameters: `A ⊆ [0, l]`, `B ⊆ [0, m]`, `0, l ∈ A`,
`0, m ∈ B`, `m − 2 ≤ l < m`, `|A| = a ≤ |B| = b`, `m = a + b`, `p = 2m − 3`, `|T| = m + a − 1` for
`T = A + B` (eq. `eq:w4b-T`), reduction of `T` modulo `p` loses exactly two points, `T mod m` misses
exactly one residue, and no residue outside `A` has two representatives in `T`. Standing assumptions:
rigidity of `(A, B)` (input (I3)) and four ordinary runs in every step `≤ m`. Conclusion: the third
alternative of the lemma, in normalized coordinates ("all inner" in the source): the residues modulo
`p` missed by `T` lie in a progression `w − [0, l − 1]`.

The source states `r ≥ 4` (`a ≥ 7`); we assume `a ≥ 13` (the range used).
-/

namespace BridgePlan.Finite

open Finset
open scoped Pointwise

/-- **Lemma L** (w4b `lem:w4b-L`), integer form. -/
def LemmaL : Prop :=
  ∀ (l m a b p : ℤ) (A B : Finset ℤ), 13 ≤ a → InIcc A l → InIcc B m →
    0 ∈ A → l ∈ A → 0 ∈ B → m ∈ B → m - 2 ≤ l → l < m →
    (A.card : ℤ) = a → (B.card : ℤ) = b → a ≤ b → m = a + b → p = 2 * m - 3 →
    ((A + B).card : ℤ) = m + a - 1 → ((resid (A + B) p).card : ℤ) + 2 = (A + B).card →
    ((resid (A + B) m).card : ℤ) = m - 1 →
    (∀ s, 0 ≤ s → s < m → s ∉ A → ¬ (s ∈ A + B ∧ s + m ∈ A + B)) →
    (A ∪ B).gcd id = 1 → Rigid A B → ¬ FewRuns A B m →
    ∃ w : ℤ, ∀ s : ℤ, s % p ∉ resid (A + B) p → ∃ j, 0 ≤ j ∧ j ≤ l - 1 ∧ (w - j - s) % p = 0

end BridgePlan.Finite
