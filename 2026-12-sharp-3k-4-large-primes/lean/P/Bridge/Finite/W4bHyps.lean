import P.Bridge.Finite.W4bTransfer

/-!
# Named inputs of the loss-two endgame (w4b.tex §`sec:w4b-inputs`), as `Prop`s

Definitions only (kept in a shallow file: the build log grows with the import depth).
-/

open Finset
open scoped Pointwise

namespace BridgePlan.Finite

open LowDensity

set_option linter.unusedSectionVars false

variable {p : ℕ} [Fact p.Prime]

/-- A normalized lift (input (I2)): `A ⊆ [0, l]`, `B ⊆ [0, m]` with both endpoints, `l ≤ m`,
`gcd(A ∪ B) = 1`, lifting `u⁻¹(X − t)`, `u⁻¹(Y − t')`, of loss `e`. -/
def IsNormLift (X Y : Finset (ZMod p)) (e : ℤ) (A B : Finset ℤ) (l m : ℤ) (u t t' : ZMod p) : Prop :=
  u ≠ 0 ∧ InIcc A l ∧ InIcc B m ∧ 0 ∈ A ∧ l ∈ A ∧ 0 ∈ B ∧ m ∈ B ∧ l ≤ m ∧ (A ∪ B).gcd id = 1 ∧
    IsLift A (X.image (aff u t)) ∧ IsLift B (Y.image (aff u t')) ∧
    ((A + B).card : ℤ) - (X + Y).card = e

variable (p) in
/-- Part (i) of `prop:loss` (auxiliary `loss_ge_two`). -/
def LossGeTwoHyp : Prop :=
  ∀ A B C : Finset (ZMod p), Extremal A B C → A.card ≤ B.card → B.card ≤ C.card →
    10 ≤ trioR A B C → ∀ U' V', IsLift U' A → IsLift V' B → 2 ≤ loss U' V' A B

variable (p) in
/-- Part (ii) of `prop:loss` (auxiliary `loss_ge_threshold`; THRESHOLD). -/
def ThresholdHyp : Prop :=
  ∀ A B C : Finset (ZMod p), Extremal A B C → A.card ≤ B.card → B.card ≤ C.card →
    10 ≤ trioR A B C → ∀ U' V', IsLift U' A → IsLift V' B →
      (A.card : ℤ) - trioR A B C - 1 ≤ loss U' V' A B

variable (p) in
/-- Prop. `fourruns` for the two smaller sides (auxiliary `four_runs` with symmetry of `Extremal`). -/
def FourRunsHyp : Prop :=
  ∀ A B C : Finset (ZMod p), Extremal A B C → ∀ d : ZMod p, d ≠ 0 → 4 ≤ runs A d ∧ 4 ≤ runs B d

variable (p) in
/-- Saturation (lowdensity `Extremal.saturated`): `|A + B| = p − |C|`. -/
def SaturatedHyp : Prop :=
  ∀ A B C : Finset (ZMod p), Extremal A B C → ((A + B).card : ℤ) = p - C.card

variable (p) in
/-- (I2)–(I4) at loss two (MINIMUM): a lift of loss two gives a normalized lift of loss two, all of
whose heights are affine, with the size bound `≤ r + 4` when the diameters are equal. -/
def NormLiftHyp : Prop :=
  ∀ X Y Z : Finset (ZMod p), Extremal X Y Z → X.card ≤ Y.card → Y.card ≤ Z.card →
    10 ≤ trioR X Y Z → (∃ U' V', IsLift U' X ∧ IsLift V' Y ∧ loss U' V' X Y = 2) →
    ∃ (A B : Finset ℤ) (l m : ℤ) (u t t' : ZMod p),
      (IsNormLift X Y 2 A B l m u t t' ∨ IsNormLift Y X 2 A B l m u t t') ∧ Rigid A B ∧
        (l = m → (A.card : ℤ) ≤ trioR X Y Z + 4 ∧ (B.card : ℤ) ≤ trioR X Y Z + 4)

variable (p) in
/-- The unequal-diameter case at loss two is impossible ((I5), Lemma `lem:w4b-L`, exclusions). -/
def UnequalHyp : Prop :=
  ∀ X Y Z : Finset (ZMod p), Extremal X Y Z → X.card ≤ Y.card → Y.card ≤ Z.card →
    10 ≤ trioR X Y Z →
    ∀ (A B : Finset ℤ) (l m : ℤ) (u t t' : ZMod p),
      (IsNormLift X Y 2 A B l m u t t' ∨ IsNormLift Y X 2 A B l m u t t') → Rigid A B → l < m →
        False

end BridgePlan.Finite
