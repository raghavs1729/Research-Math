import P.Bridge.Finite.Runs

/-!
# Integer objects of the loss-two endgame (w4b.tex, §`sec:w4b`)

Definitions only. Integer sets are `Finset ℤ`; reduction modulo `m` is `(· % m)` with values in
`[0, m)` (`m > 0`), or the cast to `ZMod n` for heights.
-/

open Finset
open scoped Pointwise

namespace BridgePlan.Finite

/-- `X ⊆ [0, n]`. -/
def InIcc (X : Finset ℤ) (n : ℤ) : Prop := ∀ x ∈ X, 0 ≤ x ∧ x ≤ n

/-- Residues modulo `m` (representatives in `[0, m)`). -/
def resid (X : Finset ℤ) (m : ℤ) : Finset ℤ := X.image (· % m)

/-- Some step `1 ≤ d ≤ m` in which `A` or `B` has at most three ordinary runs (the first
alternative of Lemmas E1, E3, L; excluded by Lemma `lem:w4b-runs`). -/
def FewRuns (A B : Finset ℤ) (m : ℤ) : Prop :=
  ∃ d : ℤ, 1 ≤ d ∧ d ≤ m ∧ (zruns A d ≤ 3 ∨ zruns B d ≤ 3)

/-- A nonconstant rational additive height on the reductions of `A, B` modulo `n`: functions on
`ZMod n` with `f x + g y = f x' + g y'` whenever `x + y ≡ x' + y' (mod n)`, not both constant on the
images. For `n ∣ m` this is a height on the image of `(P, Q)` in a quotient of `ℤ/m` (every quotient of
`ℤ/m` is some `ℤ/n`, `n ∣ m`). -/
def HasHeightMod (A B : Finset ℤ) (n : ℕ) : Prop :=
  ∃ f g : ZMod n → ℚ,
    (∀ x ∈ A, ∀ x' ∈ A, ∀ y ∈ B, ∀ y' ∈ B, ((x + y : ℤ) : ZMod n) = ((x' + y' : ℤ) : ZMod n) →
      f x + g y = f x' + g y') ∧
    ((∃ x ∈ A, ∃ x' ∈ A, f x ≠ f x') ∨ (∃ y ∈ B, ∃ y' ∈ B, g y ≠ g y'))

/-- Every rational additive height on the integer pair `(A, B)` is affine with a common slope
(input (I3), rigidity of a minimizing lift). -/
def Rigid (A B : Finset ℤ) : Prop :=
  ∀ f g : ℤ → ℚ,
    (∀ x ∈ A, ∀ x' ∈ A, ∀ y ∈ B, ∀ y' ∈ B, x + y = x' + y' → f x + g y = f x' + g y') →
    ∃ c μ ν : ℚ, (∀ x ∈ A, f x = c * x + μ) ∧ ∀ y ∈ B, g y = c * y + ν

end BridgePlan.Finite
