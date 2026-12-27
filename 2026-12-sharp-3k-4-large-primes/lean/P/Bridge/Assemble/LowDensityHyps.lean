import P.Bridge.Defs

/-!
# Low-density theorems used by the bridge

The fields of `LowDensityHyps` collect the inputs to the bridge. The theorem `lowDensityHyps`
in `LowDensityProof.lean` supplies all of them using the included library `LowDensityLib`.
File references in the field descriptions are relative to `LowDensity/`.
-/

open Finset
open scoped Pointwise

namespace BridgePlan.Assemble

open LowDensity

/-- `IntThreeKFour.lean`, `def IntThreeKFour` (verbatim; also `Extremal/Hyps.lean`). -/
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

/-- `LargePrime/T63.lean`, `trio_T63` with its threshold `p0T63` existentially quantified (body of
`T63Hyp` in `Extremal/Hyps.lean`). -/
def TrioT63 : Prop :=
  ∃ P0 : ℕ, ∀ (p : ℕ) [Fact p.Prime], P0 ≤ p → ∀ A B C : Finset (ZMod p),
    Admissible A B C → 63 * (trioR A B C + 3) ≤ 4 * (p : ℤ) → Solved (trioR A B C) A B C

/-- `LargePrime/Removal.lean`, `removal_zmod` with `η = 27 · triangleRemovalBound (κ/27)`
existentially quantified (body of `RemovalHyp`, `Limit/Gain.lean`). -/
def RemovalZmod : Prop :=
  ∀ κ : ℝ, 0 < κ → ∃ η : ℝ, 0 < η ∧ ∀ (p : ℕ) [Fact p.Prime] (A₁ A₂ A₃ : Finset (ZMod p)),
    (trip A₁ A₂ A₃ 0 : ℝ) < η * (p : ℝ) ^ 2 →
    ∃ D₁ D₂ D₃ : Finset (ZMod p), D₁ ⊆ A₁ ∧ D₂ ⊆ A₂ ∧ D₃ ⊆ A₃ ∧
      (D₁.card : ℝ) ≤ κ * p ∧ (D₂.card : ℝ) ≤ κ * p ∧ (D₃.card : ℝ) ≤ κ * p ∧
      Avoids (A₁ \ D₁) (A₂ \ D₂) (A₃ \ D₃)

/-- Body of `BalanceCoversHyp` (`Limit/Gain.lean`). **Not the statement of one theorem of the
low-density project**: the size part is `Extremal.finite_criterion` (`LargePrime/Criterion.lean`);
the cover part is proved inside `Extremal.crit43_refined` (three applications of `crit43_step4`, whose
covers have `N = |X| + r + 1 + l_Y + l_Z ≤ |X| + r + 2h + 1` terms) but is not exported there. -/
def BalanceCovers : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (A B C A' B' C' : Finset (ZMod p)) (h : ℕ), Extremal A B C →
    Avoids A' B' C' → (A \ A').card ≤ h → (B \ B').card ≤ h → (C \ C').card ≤ h →
    A.card + 3 * h + 1 ≤ A'.card → B.card + 3 * h + 1 ≤ B'.card → C.card + 3 * h + 1 ≤ C'.card →
    ∃ d : ZMod p, d ≠ 0 ∧
      CoveredBy d (A.card + trioR A B C + 2 * h + 1) A ∧
      CoveredBy d (B.card + trioR A B C + 2 * h + 1) B ∧
      CoveredBy d (C.card + trioR A B C + 2 * h + 1) C ∧
      (A.card : ℤ) ≤ trioR A B C + 4 * h ∧ (B.card : ℤ) ≤ trioR A B C + 4 * h ∧
      (C.card : ℤ) ≤ trioR A B C + 4 * h

/-- `MainZ.lean`, `trio_lowDensity_unconditional` (verbatim; body of `LowDensityHyp`,
`Limit/Gain.lean`). -/
def TrioLowDensity : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (A B C : Finset (ZMod p)), Admissible A B C →
    230 * (trioR A B C + 3) ≤ (p : ℤ) → Solved (trioR A B C) A B C

/-- `LargePrime/Sizes.lean`, `Extremal.small_sides` with its threshold `p0B ε` existentially
quantified (body of `SmallSidesHyp`, `Limit/Base.lean`). -/
def SmallSides : Prop :=
  ∀ ε : ℝ, 0 < ε → ε ≤ 1 → ∃ P : ℕ, ∀ (p : ℕ) [Fact p.Prime], P ≤ p →
    ∀ A B C : Finset (ZMod p), Extremal A B C → A.card ≤ B.card → B.card ≤ C.card →
      (B.card : ℝ) ≤ (1 + ε) * ((trioR A B C : ℝ) + 3)

/-- The low-density theorems used by the assembled bridge. -/
structure LowDensityHyps : Prop where
  /-- `Prop211 p` at every prime (`Defs.lean` Part 1 is a verbatim copy of `Extremal.lean`,
  `def Prop211`). Discharged by
  `fun p _ => prop211_of_published' (prop211Published_of_int intThreeKFour)`
  (`VosperNeg.lean`, `IntThreeKFour.lean`, `Int/Main.lean`). -/
  prop211 : ∀ (p : ℕ) [Fact p.Prime], Prop211 p
  /-- Discharged by `intThreeKFour` (`Int/Main.lean`). -/
  intThreeKFour : IntThreeKFour
  /-- Discharged by `⟨p0T63, fun p _ hp A B C h h63 => trio_T63 hp A B C h h63⟩`. -/
  trioT63 : TrioT63
  /-- Discharged by `fun κ hκ => ⟨27 * triangleRemovalBound (κ/27), _, fun p _ => removal_zmod κ hκ⟩`
  (positivity from `triangleRemovalBound_pos`). -/
  removal : RemovalZmod
  /-- Not one theorem of the low-density project: needs a short export of the cover part of
  `Extremal.crit43_refined` (see `BalanceCovers`). -/
  balanceCovers : BalanceCovers
  /-- Discharged by `fun p _ => trio_lowDensity_unconditional`. -/
  lowDensity : TrioLowDensity
  /-- Discharged by `fun ε h0 h1 => ⟨p0B ε, fun p _ hp A B C h hab hbc =>
  h.small_sides hab hbc ε h0 h1 hp⟩`. -/
  smallSides : SmallSides

end BridgePlan.Assemble
