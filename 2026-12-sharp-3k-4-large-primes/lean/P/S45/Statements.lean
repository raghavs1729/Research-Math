import P.S45.Width
import P.Circle.S45Statements

/-!
# S45/Statements — corrected statement of (6) and the input record for B4.16–B4.18, B5.2

**Finding on `cover_factorization` / `reduced_width` (`Circle/S45Statements.lean`).** In (6) outline
takes the factors `D_j` as polynomials in `x` alone and bounds `width_x d (∏ D_j) < a`. The source
(PROOF.md l.300–308, activesplit.md (1), reducedwidth.md l.33–43) bounds `𝒲(∏ D_j(w, x))` *before*
specialization to `w = 1`. The powers of `w` compensate the endpoints, so the width of `D(1, x)` can be
larger than `𝒲(D)` (`width_atOne_can_increase` in `S45/WidthExample.lean`): bound does not
follow from the source's argument. Also the source uses that `B = F(1,x)/u` is a polynomial
(`u ∣ F(1,x)`), which is not in (6) and, once `D_j` depends on `w`, is needed by the reduced-width lemma.

`Eq6` is the corrected (6). `CoverData` is exactly what B4.13–B4.15 have to deliver for a list of
projected equations `f`; `cover_factorization_of` (`S45/Cover.lean`) derives B4.16–B4.18 from it.
-/

open MvPolynomial

noncomputable section

namespace Circle

namespace S45

variable {m₁ m₂ m₃ : ℕ}

/-- the rotation `w ↦ e^{2πi j/d} w` of (7) -/
def zetaPow (d j : ℕ) : ℂ := Complex.exp (2 * Real.pi * Complex.I * j / d)

/-- **(6), corrected**: `F(1,x) = u_l(x) · C · ∏ D_j(1,x)^{e_j}` with distinct primitive irreducible
single-list factors `D_j(w,x)`, `u_l ∣ F(1,x)`, and `𝒲(∏ D_j) < a`. -/
def Eq6 (T : Trio m₁ m₂ m₃) (a : ℝ) (d : ℕ) (l : Fin 3) (F : Pwx m₁ m₂ m₃) : Prop :=
  ∃ (n : ℕ) (D : Fin n → Pwx m₁ m₂ m₃) (e : Fin n → ℤ) (c : ℂ), c ≠ 0 ∧
    (∀ j, OnlyList l (D j) ∧ Irreducible (D j) ∧ LaurentPrimitive (D j) ∧ HomogX (D j)) ∧
    (∀ j j', j ≠ j' → ¬ Associated (D j) (D j')) ∧
    uPoly l ∣ atOne F ∧
    atOne F * ∏ j, atOne (D j) ^ (-e j).toNat = uPoly l * C c * ∏ j, atOne (D j) ^ (e j).toNat ∧
    width T d (∏ j, D j) < a

/-- the conclusion of `cover_factorization` for one cover degree `d`, with (6) corrected -/
def CoverConclusion (T : Trio m₁ m₂ m₃) (a : ℝ) (f : Fin 3 → Pwx m₁ m₂ m₃) (d : ℕ) : Prop :=
  0 < d ∧ ∀ l : Fin 3, ∃ F : Pwx m₁ m₂ m₃,
    OnlyList l F ∧ Irreducible F ∧ LaurentPrimitive F ∧ HomogX F ∧
    (∃ c : ℂ, c ≠ 0 ∧ coverSubst d (f l) = C c * ∏ j : Fin d, rot (zetaPow d j) F) ∧
    width T d F = width T 1 (f l) ∧ Eq6 T a d l F

/-- **What B4.13–B4.15 deliver** (activesplit.md l.134–310): the scalar of the distinguished branch is
`S = p(w) · F₀F₁F₂ · ∏ D_j^{e_j}` over `ℂ(w, x)`, with `S(1, x) = u₀u₁u₂`. -/
structure CoverData (T : Trio m₁ m₂ m₃) (a : ℝ) (f : Fin 3 → Pwx m₁ m₂ m₃) where
  d : ℕ
  hd : 0 < d
  /-- the distinguished factors (B4.14 (ii)) -/
  F : Fin 3 → Pwx m₁ m₂ m₃
  F_list : ∀ l, OnlyList l (F l)
  F_irr : ∀ l, Irreducible (F l)
  F_prim : ∀ l, LaurentPrimitive (F l)
  F_hom : ∀ l, HomogX (F l)
  /-- `F_l` divides `f_l(w^d, x)` -/
  F_dvd : ∀ l, F l ∣ coverSubst d (f l)
  /-- the conjugates are pairwise distinct (activesplit.md l.362–369) -/
  F_conj : ∀ l, ∀ i < d, ∀ j < d, i ≠ j →
    ¬ Associated (rot (zetaPow d i) (F l)) (rot (zetaPow d j) (F l))
  /-- the graph lies on `u_l = 0` at `w = 1` -/
  F_graph : ∀ l, uPoly l ∣ atOne (F l)
  /-- the other factors of `S`, once each, with their exponents (B4.15) -/
  n : ℕ
  D : Fin n → Pwx m₁ m₂ m₃
  e : Fin n → ℤ
  e_ne : ∀ j, e j ≠ 0
  D_irr : ∀ j, Irreducible (D j)
  D_prim : ∀ j, LaurentPrimitive (D j)
  D_hom : ∀ j, HomogX (D j)
  D_ne : ∀ j j', j ≠ j' → ¬ Associated (D j) (D j')
  /-- `S(1, x) = u₀u₁u₂` (B4.14 (iii)), negative exponents moved to the right -/
  spec : ∃ c : ℂ, c ≠ 0 ∧ (∏ l, atOne (F l)) * ∏ j, atOne (D j) ^ (e j).toNat =
    C c * (∏ l, uPoly l) * ∏ j, atOne (D j) ^ (-e j).toNat
  /-- `𝒲(D) < a` (B4.15 (v)) -/
  D_width : width T d (∏ j, D j) < a

end S45

end Circle
