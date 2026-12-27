import P.Bridge.Interfaces

/-!
# Block `Finite` (2.1–2.3, LARGEPRIMES l.136–205): statements

Fixed-prime statements about an extremal failure. Each statement of
2.3 assumes `10 ≤ r` (so the least size is ≥ 13, the range in which w4b.tex writes the loss-two
endgame in full); ONE/TWO/FOURRUNS are never used. See `P/Bridge/Finite/`.
-/

open Finset
open scoped Pointwise

namespace BridgePlan

open LowDensity

variable {p : ℕ} [Fact p.Prime]

/-- Ordinary `d`-runs of a finite set of integers. -/
def zruns (X : Finset ℤ) (d : ℤ) : ℕ := (X.filter (fun x => x - d ∉ X)).card

/-- **2.1(i)** (l.138–146, RIGID): rational additive heights on a pair of sides of an extremal failure
are constant on each side. Stated for `(B, C)`; other pairs by rotation. -/
abbrev rigid_rationalStatement : Prop :=
  ∀ {p : ℕ} [Fact p.Prime] {A B C : Finset (ZMod p)} (h : Extremal A B C) (hr : 1 ≤ trioR A B C)
    (f g : ZMod p → ℚ)
    (hfg : ∀ x ∈ B, ∀ x' ∈ B, ∀ y ∈ C, ∀ y' ∈ C, x + y = x' + y' → f x + g y = f x' + g y'),
    (∀ x ∈ B, ∀ x' ∈ B, f x = f x') ∧ (∀ y ∈ C, ∀ y' ∈ C, g y = g y')

/-- **2.3b** (l.169–171, WRAP, SPLIT): loss at least two for the two smaller sides. -/
abbrev loss_ge_twoStatement : Prop :=
  ∀ {p : ℕ} [Fact p.Prime] {A B C : Finset (ZMod p)} (h : Extremal A B C) (hab : A.card ≤ B.card)
    (hbc : B.card ≤ C.card) (hr : 10 ≤ trioR A B C) (U' V' : Finset ℤ) (hU : IsLift U' A)
    (hV : IsLift V' B),
    2 ≤ loss U' V' A B

/-- **2.3e** (l.183–191; EQUALCOST, UNEQUAL, LASTHOLE; written in full in w4b.tex for `r ≥ 10`):
loss exactly two is impossible. -/
abbrev loss_ne_twoStatement : Prop :=
  ∀ {p : ℕ} [Fact p.Prime] {A B C : Finset (ZMod p)} (h : Extremal A B C) (hab : A.card ≤ B.card)
    (hbc : B.card ≤ C.card) (hr : 10 ≤ trioR A B C) (U' V' : Finset ℤ) (hU : IsLift U' A)
    (hV : IsLift V' B),
    loss U' V' A B ≠ 2

/-! ### Sanity pass -/

/-- Empty set: zero runs, so `four_runs` is not vacuous (an extremal side is nonempty). -/
example (d : ZMod p) : runs (∅ : Finset (ZMod p)) d = 0 := rfl

/-- Smallest case of `triangle_closure`: a single point has one run and `2 ≤ 1·2`. -/
example : 2 * ({0} : Finset ℤ).card ≤ zruns {0} 1 * (zruns {0} 1 + 1) := by decide

/-- Equal sets, smallest prime: `U = V = {0, 3}` in `Z/5` lifted to `{0, 3}` has loss `0` (`6 ≡ 1`
is a new residue, not a collision), so `loss` counts collisions only. -/
example : letI : Fact (Nat.Prime 5) := ⟨by norm_num⟩
    loss ({0, 3} : Finset ℤ) {0, 3} ({0, 3} : Finset (ZMod 5)) {0, 3} = 0 := by decide

end BridgePlan
