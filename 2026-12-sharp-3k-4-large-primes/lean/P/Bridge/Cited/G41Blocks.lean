import P.Bridge.Cited.G41T3

/-!
# Grynkiewicz's Theorem 4.1: the blocks of the proof of `G41Core3` (statements only)

Definitions shared by the blocks and the exact statements of the blocks, as propositions quantified over
a finite abelian group `G : Type`. Each block is proved (in its own `G41*` file) as a theorem whose type is
the block's statement, with the statements of the blocks it uses as hypotheses. Source: arXiv:0710.1041v1.

* `Core A B`: `|A + B| = |A| + |B|`, `A + B` aperiodic, `(A, B)` non-extendible, `A` generating and not
  quasi-periodic, `d⊆(A + B, P) ≥ 3`.
* `Adm A B`: `|A|, |B|, |(A + B)ᶜ| ≥ 3` with at most one of them equal to 3.
* `eB e A B = (e + B) ∩ A`, `eA e A B = (e + B) ∪ A` (the e-transform `B(e)`, `A(e)`), `MaxE A B e`: `e`
  maximizes `|(e + B) ∩ A|` subject to `|(e + B) ∩ A| < |B|`.
* `NU A B a = |N₁ᵃ(B, A)|`: the number of `b ∈ B` with `a + b` uniquely represented in `A + B`.
-/

open Finset
open scoped Pointwise

namespace BridgePlan.Cited.G41

open Trio

set_option linter.unusedSectionVars false

variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]

/-- The core hypotheses (no sizes). -/
def Core (A B : Finset G) : Prop :=
  (A + B).card = A.card + B.card ∧ Ape (A + B) ∧ NonExt A B ∧ NonExt B A ∧ Gen A ∧ ¬ QP A ∧
    DP3 (A + B)

/-- Admissible sizes: `|A|, |B|, |(A + B)ᶜ| ≥ 3`, at most one of them equal to 3. -/
def Adm (A B : Finset G) : Prop :=
  3 ≤ A.card ∧ 3 ≤ B.card ∧ 3 ≤ (A + B)ᶜ.card ∧ ¬ (A.card = 3 ∧ B.card = 3) ∧
    ¬ (A.card = 3 ∧ (A + B)ᶜ.card = 3) ∧ ¬ (B.card = 3 ∧ (A + B)ᶜ.card = 3)

/-- `B(e) = (e + B) ∩ A`. -/
def eB (e : G) (A B : Finset G) : Finset G := (e +ᵥ B) ∩ A

/-- `A(e) = (e + B) ∪ A`. -/
def eA (e : G) (A B : Finset G) : Finset G := (e +ᵥ B) ∪ A

/-- `e` maximizes `|(e + B) ∩ A|` subject to `|(e + B) ∩ A| < |B|`. -/
def MaxE (A B : Finset G) (e : G) : Prop :=
  (eB e A B).card < B.card ∧ ∀ e' : G, (eB e' A B).card < B.card → (eB e' A B).card ≤ (eB e A B).card

/-- `|N₁ᵃ(B, A)|`. -/
def NU (A B : Finset G) (a : G) : ℕ :=
  (B.filter (fun b => ∀ a' ∈ A, ∀ b' ∈ B, a' + b' = a + b → a' = a)).card

/-! ### Block statements -/

/-- **Lemma 4.10** (with Proposition 4.9): `A` = nonempty `H`-periodic part plus at most two partial
`H`-cosets ⇒ (16), and `A`, `B` near-structured. -/
def L410Stmt : Prop :=
  ∀ (G : Type) [AddCommGroup G] [Fintype G] [DecidableEq G] (A B P : Finset G) (H : AddSubgroup G)
    (a1 a2 : G), Core A B → 3 ≤ A.card → 3 ≤ B.card → H ≠ ⊥ → P.Nonempty → P ⊆ A →
    (∀ x ∈ P, ∀ h ∈ H, x + h ∈ P) → (∀ x ∈ A, x ∉ P → x - a1 ∈ H ∨ x - a2 ∈ H) →
    E16 A B ∧ NS A ∧ NS B

/-- Lemma 4.10, complement of the sum: under the hypotheses of `L410Stmt`, `NS (A + B)ᶜ`. -/
def L410CStmt : Prop :=
  ∀ (G : Type) [AddCommGroup G] [Fintype G] [DecidableEq G] (A B P : Finset G) (H : AddSubgroup G)
    (a1 a2 : G), Core A B → 3 ≤ A.card → 3 ≤ B.card → H ≠ ⊥ → P.Nonempty → P ⊆ A →
    (∀ x ∈ P, ∀ h ∈ H, x + h ∈ P) → (∀ x ∈ A, x ∉ P → x - a1 ∈ H ∨ x - a2 ∈ H) →
    NS (A + B)ᶜ

/-- **Lemma 4.11**: `d⊆(A, QP) = 1` ⇒ (16) and `NS B`. -/
def L411Stmt : Prop :=
  ∀ (G : Type) [AddCommGroup G] [Fintype G] [DecidableEq G] (A B : Finset G) (x : G),
    Core A B → 3 ≤ A.card → 3 ≤ B.card → (4 ≤ A.card ∨ 4 ≤ B.card) → QP (insert x A) →
    E16 A B ∧ NS B

/-- **Lemma 4.12**: `A` an arithmetic progression (generating difference) ⇒ (16) and `NS B`. -/
def L412Stmt : Prop :=
  ∀ (G : Type) [AddCommGroup G] [Fintype G] [DecidableEq G] (A B : Finset G),
    Core A B → 3 ≤ A.card → 3 ≤ B.card → IsAP A → E16 A B ∧ NS B

/-- **Lemma 4.13**: `c_d(A) = 2` ⇒ `c_d(B), c_d(A + B) ≤ 2`, or (16) and `NS B`. -/
def L413Stmt : Prop :=
  ∀ (G : Type) [AddCommGroup G] [Fintype G] [DecidableEq G] (A B : Finset G) (d : G),
    Core A B → 4 ≤ A.card → 3 ≤ B.card → d ≠ 0 → (A + {0, d}).card = A.card + 2 →
    ((B + {0, d}).card ≤ B.card + 2 ∧ (A + B + {0, d}).card ≤ (A + B).card + 2) ∨
      (E16 A B ∧ NS B)

/-- **Lemma 4.14**: `d⊆(A, AP) = 1` ⇒ (16) and `NS B`. -/
def L414Stmt : Prop :=
  ∀ (G : Type) [AddCommGroup G] [Fintype G] [DecidableEq G] (A B : Finset G) (x : G),
    Core A B → Adm A B → x ∉ A → IsAP (insert x A) → E16 A B ∧ NS B

/-- **L\*** (transfer): `NS A` ⇒ (16) and `NS B`. -/
def LstarStmt : Prop :=
  ∀ (G : Type) [AddCommGroup G] [Fintype G] [DecidableEq G] (A B : Finset G),
    Core A B → Adm A B → NS A → E16 A B ∧ NS B

/-- **The case `|A| = 3`** (pp. 32–34: `|A| = |B| = 3`, Lemma 4.15, induction on `|B|`). -/
def Small3Stmt : Prop :=
  ∀ (G : Type) [AddCommGroup G] [Fintype G] [DecidableEq G] [IsAddCyclic G] (A B : Finset G),
    Core A B → A.card = 3 → 4 ≤ B.card → 4 ≤ (A + B)ᶜ.card → E16 A B

/-- **Case 1** of the e-transform step (`A(e) + B(e)` periodic, pp. 34–36). -/
def Case1Stmt : Prop :=
  ∀ (G : Type) [AddCommGroup G] [Fintype G] [DecidableEq G] (A B : Finset G) (e : G),
    Core A B → 4 ≤ B.card → B.card ≤ A.card → 4 ≤ (A + B)ᶜ.card → MaxE A B e →
    (eB e A B).Nonempty → ¬ Ape (eA e A B + eB e A B) → E16 A B

/-- **Case 3** of the e-transform step (`|B(e)| = 1`, p. 37, via Theorem 3.1 with `k = 1`). -/
def Case3Stmt : Prop :=
  ∀ (G : Type) [AddCommGroup G] [Fintype G] [DecidableEq G] (A B : Finset G),
    Core A B → 4 ≤ B.card → B.card ≤ A.card → 4 ≤ (A + B)ᶜ.card → (∀ x, ¬ QP (insert x A)) →
    ¬ QP (A + B) → (∀ a ∈ A, NU A B a ≤ 1) →
    (∀ e : G, (eB e A B).card < B.card → (eB e A B).card ≤ 1) → E16 A B

/-- **The final case** (p. 39): `|A| = |B| = 4`, `c_d(A) = c_d(B) = c_d(A + B) = 2`. -/
def FinalStmt : Prop :=
  ∀ (G : Type) [AddCommGroup G] [Fintype G] [DecidableEq G] [IsAddCyclic G] (A B : Finset G) (d : G),
    Core A B → Adm A B → A.card = 4 → B.card = 4 → d ≠ 0 → (A + {0, d}).card = A.card + 2 →
    (B + {0, d}).card = B.card + 2 → (A + B + {0, d}).card = (A + B).card + 2 → E16 A B

end BridgePlan.Cited.G41
