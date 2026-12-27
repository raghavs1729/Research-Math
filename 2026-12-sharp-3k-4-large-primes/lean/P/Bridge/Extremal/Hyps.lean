import P.Bridge.Defs

/-!
# Named hypotheses for theorems of lowdensity

The assembly supplies each of these inputs from `LowDensityLib`. Each `Prop` below is the exact statement of a lowdensity theorem (all proved there with standard
axioms only); when the dependency is added, each argument is discharged by the named theorem.

* `T63Hyp` ← `⟨p0T63, fun p _ hp A B C h h63 => trio_T63 hp A B C h h63⟩`
  (`LowDensity/LargePrime/T63.lean`, `trio_T63`).
* `IntThreeKFour` — copied verbatim (definition) from `LowDensity/IntThreeKFour.lean`; discharged by
  `LowDensity.intThreeKFour` (`LowDensity/Int/Main.lean`).
* `VosperHyp` ← `fun p _ A B hA hB h1 h2 => LowDensity.vosper A B hA hB h1 h2`
  (`LowDensity/Vosper.lean`; `IsAP` unfolds to the displayed form).
* `Prop211 p` is already a definition of `Defs.lean` Part 1; it is discharged at every prime by
  `prop211_of_published (prop211Published_of_int intThreeKFour) K` with `K` the small-excess input
  of lowdensity (see `LowDensity/Inputs.lean`, `MainZ.lean`).
-/

open Finset
open scoped Pointwise

namespace BridgePlan

open LowDensity

/-- lowdensity `trio_T63`, with its explicit threshold `p0T63` existentially quantified. -/
def T63Hyp : Prop :=
  ∃ P0 : ℕ, ∀ (p : ℕ) [Fact p.Prime], P0 ≤ p → ∀ A B C : Finset (ZMod p),
    Admissible A B C → 63 * (trioR A B C + 3) ≤ 4 * (p : ℤ) → Solved (trioR A B C) A B C

/-- lowdensity `IntThreeKFour` (verbatim): the integer 3k-4 theorem for two distinct summands. -/
def IntThreeKFour : Prop :=
  ∀ (A B : Finset ℤ), A.Nonempty → B.Nonempty → B.card ≤ A.card →
    ∀ r : ℤ, ((A + B).card : ℤ) = A.card + B.card + r →
      r ≤ (B.card : ℤ) - 3 - (open Classical in if ∃ t : ℤ, A = B.image (fun x => x + t) then 1 else 0) →
      ∃ (g a₀ b₀ c₀ : ℤ) (nA nB nC : ℕ), 0 < g ∧
        (nA : ℤ) ≤ A.card + r + 1 ∧ (nB : ℤ) ≤ B.card + r + 1 ∧
        (A.card : ℤ) + B.card - 1 ≤ nC ∧
        A ⊆ (Finset.range nA).image (fun i : ℕ => a₀ + (i : ℤ) * g) ∧
        B ⊆ (Finset.range nB).image (fun i : ℕ => b₀ + (i : ℤ) * g) ∧
        (Finset.range nC).image (fun i : ℕ => c₀ + (i : ℤ) * g) ⊆ A + B

/-- lowdensity `vosper` (`LowDensity/Vosper.lean`), with `IsAP d A` unfolded:
`∃ a, A = (range |A|).image (a + i d)`. -/
def VosperHyp : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (A B : Finset (ZMod p)), 2 ≤ A.card → 2 ≤ B.card →
    (A + B).card + 1 = A.card + B.card → (A + B).card + 2 ≤ p →
    ∃ d : ZMod p, d ≠ 0 ∧
      (∃ a : ZMod p, A = (Finset.range A.card).image (fun i : ℕ => a + (i : ZMod p) * d)) ∧
      (∃ b : ZMod p, B = (Finset.range B.card).image (fun i : ℕ => b + (i : ZMod p) * d))

/-- `Prop211` at every prime. -/
def Prop211All : Prop := ∀ (p : ℕ) [Fact p.Prime], Prop211 p

end BridgePlan
