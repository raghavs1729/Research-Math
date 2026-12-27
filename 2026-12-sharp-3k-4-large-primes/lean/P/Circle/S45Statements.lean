import P.Circle.S4Defs
import P.Circle.S3Statements
import Mathlib.RingTheory.MvPolynomial.Homogeneous

/-!
# Circle/S45Statements — statements of PROOF.md §4–§5 (BLUEPRINT-35 B4.13–B4.18, B5.1–B5.9)

The intermediate §4 items B4.1–B4.12 (triangularization,
active leaves, logarithmic equations, mixed norm, field of the eigenform) are not stated here; their
combined output is `cover_factorization`. §5's upper bound (B5.4–B5.9) uses only §3 and claim (1)
(BLUEPRINT-35, dependency notes), so `upper_width` takes only the §3 data.

Every statement takes the projected equations `f` of B3.8 for a focal chart, with their defining
properties as hypotheses.
-/

open MvPolynomial

noncomputable section

namespace Circle

variable {m₁ m₂ m₃ : ℕ}

/-- the §3 data a §4–§5 statement starts from -/
structure S3Data (T : Trio m₁ m₂ m₃) where
  Rsp : SeparatedResponse m₁ m₂ m₃
  hR : IsLineResponse T Rsp
  G : FocalChart m₁ m₂ m₃
  hG : IsFocalChart T Rsp G
  f : Fin 3 → MvPolynomial (ZX m₁ m₂ m₃) ℂ
  hf : ∀ l, IsProjEq (G.graphPoints T) l (f l) ∧ Irreducible (f l) ∧ LaurentPrimitive (f l) ∧
    HomogX (f l)

/-- **(6)**, corrected (the cover argument argument, findings 1): `F(1,x) = u_l(x) · C · ∏ D_j(1,x)^{e_j}` with
distinct primitive irreducible homogeneous single-list factors `D_j(w,x)` **in `(w, x)`**, `u_l ∣ F(1,x)`,
and the bound `P` on the scaled width `𝒲(∏ D_j)` **before** `w = 1` (setting `w = 1` can increase the
width: `S45.width_atOne_can_increase`). With `P = (· < a)` this is the argument's
`S45.Eq6 T a d l F`. -/
def Eq6With (T : Trio m₁ m₂ m₃) (d : ℕ) (l : Fin 3) (F : MvPolynomial (ZX m₁ m₂ m₃) ℂ)
    (P : ℝ → Prop) : Prop :=
  ∃ (n : ℕ) (D : Fin n → MvPolynomial (ZX m₁ m₂ m₃) ℂ) (e : Fin n → ℤ) (c : ℂ), c ≠ 0 ∧
    (∀ j, OnlyList l (D j) ∧ Irreducible (D j) ∧ LaurentPrimitive (D j) ∧ HomogX (D j)) ∧
    (∀ j j', j ≠ j' → ¬ Associated (D j) (D j')) ∧
    uPoly l ∣ atOne F ∧
    atOne F * ∏ j, atOne (D j) ^ (-e j).toNat = uPoly l * C c * ∏ j, atOne (D j) ^ (e j).toNat ∧
    P (width T d (∏ j, D j))

end Circle
