import P.Bridge.Finite.W4bDefs

/-!
# Prop E0 of w4b.tex (`prop:w4b-E0`), integer form (statement only)

The equal-diameter situation at loss two: `A, B ⊆ [0, m]`, `0, m ∈ A ∩ B`, `|A| = a ≤ |B| = b ≤ a + 1`,
`b ≤ c`, `|A + B| = 2a + b − 1`, `2m ≥ 2a + b + c − 2` (eq. `eq:w4b-m`), `gcd(A ∪ B) = 1`, `A ≠ B`
(the two sets are not translates), every height on `(A, B)` affine (input (I3)), `a ≥ 13`. Conclusion:
either `A` or `B` has at most three runs in some step `≤ m` with `m ≤ 2a + 2` (excluded by
`lem:w4b-runs` since then `m < p`; in the source these outputs occur after `m ≤ 2w` is shown),
or (a) `|D| = a + b − 2`, `|W| = a + 1`, no residue outside `Λ` with two representatives in `T`, and
(b) `m ≤ 2a`. The source proof uses Kneser's theorem, Kemperman's structure theorem (Grynkiewicz,
KST pp. 5–6), Prop Q, the quotient lemmas, the integer `3k − 4` theorem and the "integer consequence"
stated in THRESHOLD: all to be taken as named hypotheses when this is proved.
-/

namespace BridgePlan.Finite

open Finset
open scoped Pointwise

/-- **Prop E0** (w4b `prop:w4b-E0`), integer form. -/
def PropE0 : Prop :=
  ∀ (m a b c : ℤ) (A B : Finset ℤ), 13 ≤ a → InIcc A m → InIcc B m →
    0 ∈ A → 0 ∈ B → m ∈ A → m ∈ B →
    (A.card : ℤ) = a → (B.card : ℤ) = b → a ≤ b → b ≤ a + 1 → b ≤ c →
    ((A + B).card : ℤ) = 2 * a + b - 1 → 2 * a + b + c - 2 ≤ 2 * m →
    (A ∪ B).gcd id = 1 → A ≠ B → Rigid A B →
    (FewRuns A B m ∧ m ≤ 2 * a + 2) ∨
      (((resid (A + B) m).card : ℤ) = a + b - 2 ∧ ((A ∪ B).card : ℤ) = a + 1 ∧
        (∀ s, 1 ≤ s → s ≤ m - 1 → s ∉ A ∪ B → ¬ (s ∈ A + B ∧ s + m ∈ A + B)) ∧ m ≤ 2 * a)

end BridgePlan.Finite
