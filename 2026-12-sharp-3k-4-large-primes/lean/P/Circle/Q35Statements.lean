import P.Circle.QActiveStatements
import Mathlib.Algebra.Polynomial.Laurent

/-!
# Circle/Q35Statements — QUARTER Q35: injectivity of `J_X` with full digits (quarter/roots.md l.30–89)

One list `l`, closed digits `D_v = [⌈Q b_v⌉, ⌊Q e_v⌋]` for `v` on `l`.
* Generic inputs: `X_v(T) = Σ_{u ∈ D_v} c_{v,u} T^u` with independent indeterminates `c`
  (field `Kc = ℂ(c)`, `genInput`).
* `J_X(Y)(T) = Σ_{v ∈ l} (∂_v f)(T^Q, X(T)) · Y_v(T)` for tuples `Y_v ∈ Kc[T, T⁻¹]` supported on `D_v`.
-/

open MvPolynomial LaurentPolynomial

noncomputable section

namespace Circle

variable {m₁ m₂ m₃ : ℕ}

/-- indeterminates `c_{v,u}`: an arc and an integer exponent -/
abbrev CI (m₁ m₂ m₃ : ℕ) := Idx m₁ m₂ m₃ × ℤ
abbrev Kc (m₁ m₂ m₃ : ℕ) := FractionRing (MvPolynomial (CI m₁ m₂ m₃) ℂ)

/-- the generic input `X_v(T)` on list `l` (zero off the list) -/
def genInput (T : Trio m₁ m₂ m₃) (Q : ℕ) (l : Fin 3) (v : Idx m₁ m₂ m₃) :
    LaurentPolynomial (Kc m₁ m₂ m₃) :=
  if listOf v = l then
    ∑ u ∈ Finset.Icc ⌈(Q : ℝ) * T.startOf v⌉ ⌊(Q : ℝ) * T.endOf v⌋,
      LaurentPolynomial.C (algebraMap _ (Kc m₁ m₂ m₃)
        (MvPolynomial.X (v, u) : MvPolynomial (CI m₁ m₂ m₃) ℂ)) * LaurentPolynomial.T u
  else 0

/-- `g(T^Q, X(T))` -/
def evalGen (T : Trio m₁ m₂ m₃) (Q : ℕ) (l : Fin 3) (g : MvPolynomial (ZX m₁ m₂ m₃) ℂ) :
    LaurentPolynomial (Kc m₁ m₂ m₃) :=
  aeval (fun o => Option.elim o (LaurentPolynomial.T (Q : ℤ)) (genInput T Q l)) g

/-- digits `[⌈Q b_v⌉, ⌊Q e_v⌋]` of arc `v` -/
def fullDigits (T : Trio m₁ m₂ m₃) (Q : ℕ) (v : Idx m₁ m₂ m₃) : Finset ℤ :=
  Finset.Icc ⌈(Q : ℝ) * T.startOf v⌉ ⌊(Q : ℝ) * T.endOf v⌋

/-- `X_v(t) = Σ_{u ∈ D_v} x v u · t^u` -/
def evalArr (T : Trio m₁ m₂ m₃) (Q : ℕ) (x : Idx m₁ m₂ m₃ → ℤ → ℂ) (t : ℂ) : Idx m₁ m₂ m₃ → ℂ :=
  fun v => ∑ u ∈ fullDigits T Q v, x v u * t ^ u

/-- `g(t^Q, X(t))` -/
def evalAt (T : Trio m₁ m₂ m₃) (Q : ℕ) (x : Idx m₁ m₂ m₃ → ℤ → ℂ) (t : ℂ)
    (g : MvPolynomial (ZX m₁ m₂ m₃) ℂ) : ℂ :=
  MvPolynomial.eval (fun o => Option.elim o (t ^ Q) (evalArr T Q x t)) g

end Circle
