import P.Bridge.Finite.W4bDefs

/-!
# The loss-two endgame, equal diameters: integer lemmas of w4b.tex (statements)

Exact transcriptions of Lemmas `lem:w4b-E1`, `lem:w4b-E2`, `lem:w4b-E3` and `lem:w4b-noheight`
(`w4b.tex`), as `Prop`s; proofs in `E1Proof.lean`, `E2Proof.lean`,
`W4bNoHeight.lean`.
-/

open Finset
open scoped Pointwise

namespace BridgePlan.Finite

/-- **Lemma E1** (case (I), smallest diameter). `m` odd, `a = (m+1)/2`, `A, B ⊆ [0, m]`,
`0, m ∈ A ∩ B`, `|A| = |B| = a`, `|A ∪ B| = a + 1`, `1, m − 1 ∈ A ∪ B`; the reduction `D` of
`T = A + B` modulo `m` misses exactly one residue, and no `s ∈ [1, m−1] ∖ (A ∪ B)` has both
`s, s + m ∈ T`. Then `A` or `B` has at most three ordinary `d`-runs for some `1 ≤ d ≤ m`. -/
def LemmaE1 : Prop :=
  ∀ (m : ℤ) (A B : Finset ℤ), 3 ≤ m → m % 2 = 1 → InIcc A m → InIcc B m →
    0 ∈ A → 0 ∈ B → m ∈ A → m ∈ B →
    2 * (A.card : ℤ) = m + 1 → 2 * (B.card : ℤ) = m + 1 → 2 * ((A ∪ B).card : ℤ) = m + 3 →
    1 ∈ A ∪ B → m - 1 ∈ A ∪ B →
    ((resid (A + B) m).card : ℤ) = m - 1 →
    (∀ s, 1 ≤ s → s ≤ m - 1 → s ∉ A ∪ B → ¬ (s ∈ A + B ∧ s + m ∈ A + B)) →
    FewRuns A B m

/-- **Lemma E2** (case (II)). `a ≥ 3`, `m = 2a`, `B ⊆ [0, m]`, `0, 1, m−1, m ∈ B`, `|B| = a + 1`,
`A = B ∖ {α₀}` with `0 < α₀ < m`; `D` misses exactly one residue `q`, and every `s ∈ [1, m−1]`
with `s ∉ B`, `s ≢ q`, has exactly one of `s, s + m` in `T`. Then `ρ₁(B) ≤ 3` or `ρ₄(A) ≤ 3`. -/
def LemmaE2 : Prop :=
  ∀ (a : ℤ) (B : Finset ℤ) (α₀ q : ℤ), 3 ≤ a → InIcc B (2 * a) →
    0 ∈ B → 1 ∈ B → 2 * a - 1 ∈ B → 2 * a ∈ B → (B.card : ℤ) = a + 1 →
    0 < α₀ → α₀ < 2 * a → α₀ ∈ B →
    0 ≤ q → q < 2 * a →
    (∀ s, s ∈ resid (B.erase α₀ + B) (2 * a) ↔ (0 ≤ s ∧ s < 2 * a ∧ s ≠ q)) →
    (∀ s, 1 ≤ s → s ≤ 2 * a - 1 → s ∉ B → s ≠ q →
      (s ∈ B.erase α₀ + B ↔ s + 2 * a ∉ B.erase α₀ + B)) →
    zruns B 1 ≤ 3 ∨ zruns (B.erase α₀) 4 ≤ 3

/-- **Lemma E3** (case (III)). `a ≥ 10`, `m = 2a`, `A, B ⊆ [0, m]`, `0, m ∈ A ∩ B`, `|A| = |B| = a`,
`|A ∪ B| = a + 1`; `D` misses exactly two residues, and no `s ∈ [1, m−1] ∖ (A ∪ B)` has both
`s, s + m ∈ T`. Then `A` or `B` has at most three ordinary runs in some step `≤ m`, or there is a
nonconstant height on `(P, Q)` or on its image in a quotient of `ℤ/m`. -/
def LemmaE3 : Prop :=
  ∀ (a : ℤ) (A B : Finset ℤ), 10 ≤ a → InIcc A (2 * a) → InIcc B (2 * a) →
    0 ∈ A → 0 ∈ B → 2 * a ∈ A → 2 * a ∈ B →
    (A.card : ℤ) = a → (B.card : ℤ) = a → ((A ∪ B).card : ℤ) = a + 1 →
    ((resid (A + B) (2 * a)).card : ℤ) = 2 * a - 2 →
    (∀ s, 1 ≤ s → s ≤ 2 * a - 1 → s ∉ A ∪ B → ¬ (s ∈ A + B ∧ s + 2 * a ∈ A + B)) →
    FewRuns A B (2 * a) ∨ ∃ n : ℕ, n ∣ (2 * a).toNat ∧ HasHeightMod A B n

/-- **Lemma `lem:w4b-noheight`**: if `0, m ∈ A` and every integer height on `(A, B)` is affine,
then there is no nonconstant height on the reductions modulo any `n ∣ m`. -/
def LemmaNoHeight : Prop :=
  ∀ (m : ℤ) (A B : Finset ℤ) (n : ℕ), 0 < m → 0 ∈ A → m ∈ A → (n : ℤ) ∣ m → Rigid A B →
    ¬ HasHeightMod A B n

end BridgePlan.Finite
