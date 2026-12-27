import P.Bridge.FiniteStatements
import P.Bridge.ExtremalStatements

/-!
# Hypotheses for the second half of the half-turn argument

The seven fields of `PlanHyps` are supplied in `P/Bridge/Assemble/B3.lean`.
Each field names the prime and its primality instance explicitly.
-/

open Finset Filter
open scoped Pointwise

namespace BridgePlan.HalfB

open LowDensity

/-- The seven input statements used by the second half, verbatim. -/
class PlanHyps : Prop where
  rigid_rational : ∀ (p : ℕ) [Fact p.Prime] {A B C : Finset (ZMod p)} (_h : Extremal A B C)
    (_hr : 1 ≤ trioR A B C) (f g : ZMod p → ℚ)
    (_hfg : ∀ x ∈ B, ∀ x' ∈ B, ∀ y ∈ C, ∀ y' ∈ C, x + y = x' + y' → f x + g y = f x' + g y'),
    (∀ x ∈ B, ∀ x' ∈ B, f x = f x') ∧ (∀ y ∈ C, ∀ y' ∈ C, g y = g y')
  diam_pair : ∀ (p : ℕ) [Fact p.Prime] (A B C : Finset (ZMod p)) (_h : Extremal A B C) (d : ZMod p)
    (_hd : d ≠ 0) (n m : ℕ) (_hB : DiamLE d B n) (_hC : DiamLE d C m), p ≤ n + m
  loss_ge_two : ∀ (p : ℕ) [Fact p.Prime] {A B C : Finset (ZMod p)} (_h : Extremal A B C)
    (_hab : A.card ≤ B.card) (_hbc : B.card ≤ C.card) (_hr : 10 ≤ trioR A B C) (U' V' : Finset ℤ)
    (_hU : IsLift U' A) (_hV : IsLift V' B), 2 ≤ loss U' V' A B
  loss_ne_two : ∀ (p : ℕ) [Fact p.Prime] {A B C : Finset (ZMod p)} (_h : Extremal A B C)
    (_hab : A.card ≤ B.card) (_hbc : B.card ≤ C.card) (_hr : 10 ≤ trioR A B C) (U' V' : Finset ℤ)
    (_hU : IsLift U' A) (_hV : IsLift V' B), loss U' V' A B ≠ 2
  four_runs : ∀ (p : ℕ) [Fact p.Prime] {A B C : Finset (ZMod p)} (_h : Extremal A B C)
    (_hr : 10 ≤ trioR A B C) (d : ZMod p) (_hd : d ≠ 0), 4 ≤ runs A d
  no_earlier_containing_two : ∀ (p : ℕ) [Fact p.Prime] {A B C A' B' C' : Finset (ZMod p)}
    (_h : Extremal A B C) (_h' : Admissible A' B' C') (_hr : trioR A' B' C' < trioR A B C)
    (_hB : B ⊆ B') (_hC : C ⊆ C'), False
  density_window : ∀ (F : FailSeq),
    (∀ n, 4 * (F.r n + 3) - 3 ≤ (F.p n : ℤ)) ∧
    (∀ᶠ n in Uf, 4 * (F.p n : ℤ) < 63 * (F.r n + 3)) ∧
    Tendsto (fun n => F.r n) Uf atTop

section

variable [PlanHyps] {p : ℕ} [Fact p.Prime]

theorem rigid_rational {A B C : Finset (ZMod p)} (h : Extremal A B C) (hr : 1 ≤ trioR A B C)
    (f g : ZMod p → ℚ)
    (hfg : ∀ x ∈ B, ∀ x' ∈ B, ∀ y ∈ C, ∀ y' ∈ C, x + y = x' + y' → f x + g y = f x' + g y') :
    (∀ x ∈ B, ∀ x' ∈ B, f x = f x') ∧ (∀ y ∈ C, ∀ y' ∈ C, g y = g y') :=
  PlanHyps.rigid_rational p h hr f g hfg

theorem diam_pair (A B C : Finset (ZMod p)) (h : Extremal A B C) (d : ZMod p) (hd : d ≠ 0)
    (n m : ℕ) (hB : DiamLE d B n) (hC : DiamLE d C m) : p ≤ n + m :=
  PlanHyps.diam_pair p A B C h d hd n m hB hC

theorem four_runs {A B C : Finset (ZMod p)} (h : Extremal A B C) (hr : 10 ≤ trioR A B C) (d : ZMod p)
    (hd : d ≠ 0) : 4 ≤ runs A d :=
  PlanHyps.four_runs p h hr d hd

theorem no_earlier_containing_two {A B C A' B' C' : Finset (ZMod p)} (h : Extremal A B C)
    (h' : Admissible A' B' C') (hr : trioR A' B' C' < trioR A B C) (hB : B ⊆ B') (hC : C ⊆ C') :
    False :=
  PlanHyps.no_earlier_containing_two p h h' hr hB hC

/-- **2.3** from 2.3b and 2.3e (the proof of `loss_ge_three`). -/
theorem loss_ge_three {A B C : Finset (ZMod p)} (h : Extremal A B C) (hab : A.card ≤ B.card)
    (hbc : B.card ≤ C.card) (hr : 10 ≤ trioR A B C) (U' V' : Finset ℤ) (hU : IsLift U' A)
    (hV : IsLift V' B) : 3 ≤ loss U' V' A B := by
  have h2 := PlanHyps.loss_ge_two p h hab hbc hr U' V' hU hV
  have h2' := PlanHyps.loss_ne_two p h hab hbc hr U' V' hU hV
  omega

end

theorem density_window [PlanHyps] (F : FailSeq) :
    (∀ n, 4 * (F.r n + 3) - 3 ≤ (F.p n : ℤ)) ∧
    (∀ᶠ n in Uf, 4 * (F.p n : ℤ) < 63 * (F.r n + 3)) ∧
    Tendsto (fun n => F.r n) Uf atTop :=
  PlanHyps.density_window F

end BridgePlan.HalfB
