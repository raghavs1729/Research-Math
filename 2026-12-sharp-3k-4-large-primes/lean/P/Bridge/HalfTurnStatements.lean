import P.Bridge.Interfaces

/-!
# The half-turn obstruction

The finite statement and the sequence statement along the fixed ultrafilter `Uf` use
the inputs of `FiniteStatements.lean`. See `HalfA/` and `HalfB/` for the proofs.
-/

open Finset Filter
open scoped Pointwise

namespace BridgePlan

open LowDensity

/-- Three common-direction diameters at most `p/2 + o(p)` along `Uf` (l.128–133). -/
def HalfTurn (F : FailSeq) : Prop :=
  ∃ d : (n : ℕ) → ZMod (F.p n), (∀ᶠ n in Uf, d n ≠ 0) ∧
    ∀ ε > 0, ∀ᶠ n in Uf, ∀ i : Fin 3,
      DiamLE (d n) (F.X i n) ⌊((1 : ℝ) / 2 + ε) * F.p n⌋₊

/-- **2.0F** (finite form): a fixed `κ > 0` beyond `1/2` and a prime bound. -/
def HalfTurnFinite : Prop :=
  ∃ κ > (0 : ℝ), ∃ P : ℕ, ∀ (p : ℕ) [Fact p.Prime], P ≤ p → ∀ A B C : Finset (ZMod p),
    Extremal A B C → ∀ d : ZMod p, d ≠ 0 →
      ¬ (DiamLE d A ⌊((1 : ℝ) / 2 + κ) * p⌋₊ ∧ DiamLE d B ⌊((1 : ℝ) / 2 + κ) * p⌋₊ ∧
         DiamLE d C ⌊((1 : ℝ) / 2 + κ) * p⌋₊)

/-! ### Sanity pass -/

/-- `HalfTurn` is not trivially true: with diameter `0` (`ε` small, `p` large) it would force singletons;
here we only check the shape: `⌊(1/2 + ε) p⌋₊ < p` for `ε < 1/2`, so the covers are proper. -/
example (p : ℕ) (hp : 0 < p) (ε : ℝ) (hε0 : 0 ≤ ε) (hε : ε < 1 / 2) : ⌊((1 : ℝ) / 2 + ε) * p⌋₊ < p := by
  have hp' : (0 : ℝ) < p := by exact_mod_cast hp
  have : ((1 : ℝ) / 2 + ε) * p < p := by nlinarith
  exact (Nat.floor_lt (by positivity)).2 this

end BridgePlan
