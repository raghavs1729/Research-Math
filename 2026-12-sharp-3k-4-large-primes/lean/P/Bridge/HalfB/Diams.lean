import P.Bridge.HalfB.PlanHyps
import P.Bridge.HalfTurnStatements
import P.Bridge.ExtremalStatements
import P.Bridge.HalfB.Symm

/-!
# Block `HalfB`: 2.4 (`halfTurn_diams`)

LARGEPRIMES l.208–210: "Every two diameters total at least `p`, hence all are `p/2 + o(p)`."
Proved here from the statement 1.5(c) `diam_pair` of block B1 (used through its statement only) and
the permutation invariance of `Extremal` (`Symm.lean`).
-/

open Finset Filter
open scoped Pointwise

namespace BridgePlan.HalfB

open LowDensity

/-- 1.5(c) for any ordered pair of distinct sides. -/
theorem diam_pair_any [PlanHyps] {p : ℕ} [Fact p.Prime] (A B C : Finset (ZMod p)) (h : Extremal A B C)
    (d : ZMod p) (hd : d ≠ 0) (i j : Fin 3) (hij : i ≠ j) (n m : ℕ)
    (hi : DiamLE d (side A B C i) n) (hj : DiamLE d (side A B C j) m) : p ≤ n + m :=
  diam_pair _ _ _ (extremal_pair A B C h i j hij) d hd n m hi hj

/-- **2.4** (the specified statement), proved. -/
theorem halfTurn_diams' [PlanHyps] (F : FailSeq) (d : (n : ℕ) → ZMod (F.p n)) (hd : ∀ᶠ n in Uf, d n ≠ 0)
    (h : ∀ ε > 0, ∀ᶠ n in Uf, ∀ i : Fin 3,
      DiamLE (d n) (F.X i n) ⌊((1 : ℝ) / 2 + ε) * F.p n⌋₊) :
    ∀ ε > 0, ∀ᶠ n in Uf, ∀ i : Fin 3, ∀ m : ℕ, DiamLE (d n) (F.X i n) m →
      ((1 : ℝ) / 2 - ε) * F.p n ≤ m := by
  intro ε hε
  filter_upwards [hd, h ε hε] with n hdn hn i m hm
  have := F.fact n
  have hp := diam_pair_any (F.A n) (F.B n) (F.C n) (F.extremal n) (d n) hdn i (i + 1)
    (by fin_cases i <;> decide) m _ hm (hn (i + 1))
  have hfl : (⌊((1 : ℝ) / 2 + ε) * F.p n⌋₊ : ℝ) ≤ ((1 : ℝ) / 2 + ε) * F.p n :=
    Nat.floor_le (by positivity)
  have : (F.p n : ℝ) ≤ m + ⌊((1 : ℝ) / 2 + ε) * F.p n⌋₊ := by exact_mod_cast hp
  have hp0 : (0 : ℝ) ≤ F.p n := by positivity
  nlinarith

end BridgePlan.HalfB
