/-
Integer 3k-4 theorem: common definitions.

A pair of finite sets of integers is *normalised* when both have minimum `0`, the first has maximum
`ℓ`, the second has maximum `m`, and `m ≤ ℓ` (the first set has the larger diameter).
-/
import Mathlib

open Finset
open scoped Pointwise

namespace LowDensityLib.Int

/-- `Normal A B ℓ m`: `0 = min A = min B`, `ℓ = max A`, `m = max B` and `m ≤ ℓ`. -/
structure Normal (A B : Finset ℤ) (ℓ m : ℤ) : Prop where
  zeroA : 0 ∈ A
  topA : ℓ ∈ A
  subA : A ⊆ Icc 0 ℓ
  zeroB : 0 ∈ B
  topB : m ∈ B
  subB : B ⊆ Icc 0 m
  le : m ≤ ℓ

/-- "`gcd A = 1`" in divisor form. -/
def Primitive (A : Finset ℤ) : Prop := ∀ d : ℤ, (∀ a ∈ A, d ∣ a) → IsUnit d

end LowDensityLib.Int
