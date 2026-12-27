import P.Circle.S3Defs

/-!
# Circle/S4Defs — widths, power cover, rotations (PROOF.md §4–§5)

Definitions only. Conventions:
* Polynomials in `(w, x)` or `(z, x)` are `MvPolynomial (ZX m₁ m₂ m₃) ℂ`, variable `none` = `w` or `z`.
  Laurent factors `w^r`, `r ∈ ℤ`, are written by multiplying both sides by powers of `w`.
* **Width** (PROOF.md l.294–297, 321–324): for lifted starts `b` and ends `e` and a scale `d`,
  `width d f = max (r + d β·e) − min (r + d β·b)` over the terms `w^r x^β` of `f` (zero for `f = 0`).
  Ordinary width `w(f)` is `width 1`; the scaled width `𝒲` on the cover `z = w^d` is `width d`.
* `coverSubst d f = f(w^d, x)`, `rot ζ f = f(ζ w, x)`.
* `width_x d g` is the width of a polynomial in `x` only (used for the factors `D_j` in (6)).
-/

open MvPolynomial

noncomputable section

namespace Circle

variable {m₁ m₂ m₃ : ℕ}

/-- lifted ends of the arcs -/
def Trio.endOf (T : Trio m₁ m₂ m₃) : Idx m₁ m₂ m₃ → ℝ
  | Sum.inl i => T.A.e i
  | Sum.inr (Sum.inl j) => T.B.e j
  | Sum.inr (Sum.inr k) => T.C.e k

/-- weight of a monomial `w^r x^β` with endpoint vector `p` and scale `d` -/
def monoWeight (p : Idx m₁ m₂ m₃ → ℝ) (d : ℕ) (c : ZX m₁ m₂ m₃ →₀ ℕ) : ℝ :=
  (c none : ℝ) + d * ∑ a, (c (some a) : ℝ) * p a

open Classical in
/-- `width d f` -/
def width (T : Trio m₁ m₂ m₃) (d : ℕ) (f : MvPolynomial (ZX m₁ m₂ m₃) ℂ) : ℝ :=
  if h : f.support.Nonempty then
    f.support.sup' h (monoWeight T.endOf d) - f.support.inf' h (monoWeight T.startOf d)
  else 0

/-- width of a polynomial in `x` only -/
def width_x (T : Trio m₁ m₂ m₃) (d : ℕ) (g : MvPolynomial (Idx m₁ m₂ m₃) ℂ) : ℝ :=
  width T d (rename some g)

/-- `f(w^d, x)` -/
def coverSubst (d : ℕ) (f : MvPolynomial (ZX m₁ m₂ m₃) ℂ) : MvPolynomial (ZX m₁ m₂ m₃) ℂ :=
  aeval (fun o => Option.elim o (X none ^ d) (fun a => X (some a))) f

/-- `f(ζ w, x)` -/
def rot (ζ : ℂ) (f : MvPolynomial (ZX m₁ m₂ m₃) ℂ) : MvPolynomial (ZX m₁ m₂ m₃) ℂ :=
  aeval (fun o => Option.elim o (C ζ * X none) (fun a => X (some a))) f

/-- `f(1, x)` -/
def atOne (f : MvPolynomial (ZX m₁ m₂ m₃) ℂ) : MvPolynomial (Idx m₁ m₂ m₃) ℂ :=
  aeval (fun o => Option.elim o 1 X) f

/-- the list-sum polynomial `u_l(x)` -/
def uPoly (l : Fin 3) : MvPolynomial (Idx m₁ m₂ m₃) ℂ :=
  ∑ a ∈ Finset.univ.filter (fun a : Idx m₁ m₂ m₃ => listOf a = l), X a

/-- the arcs of list `l` as a subset of `𝕋` -/
def Trio.listSet (T : Trio m₁ m₂ m₃) : Fin 3 → Set 𝕋
  | 0 => T.A.toSet
  | 1 => T.B.toSet
  | 2 => T.C.toSet

end Circle
