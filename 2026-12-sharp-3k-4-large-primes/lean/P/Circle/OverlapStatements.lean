import P.Circle.Overlap
import P.Circle.B2Statements
import Mathlib.RingTheory.MvPolynomial.Homogeneous

/-!
# Circle/OverlapStatements — statements of BLUEPRINT B2.7–B2.12 and (8)

Conventions: `Overlap.lean`. Inputs are given by **digit
coefficients** `a l : ZMod Q → ℂ` supported on the digit set `X0 l`; the frequency-side input is
`transformOf (a l)`, and "vanishing on the run" is the condition defining `W_l`.

B2.11 (the overlap identity (6) and polynomial (7), gradientoverlap.md l.186–239) is used only
through its consequence (2) of minimuminputs.md l.108–122 inside the proof of B2.12; it is not stated
separately here because its formulation needs the gradients `α_X = ∇F_X − c·b_X` of the functions of
`lineStructure`, which are only determined up to the choices recorded there. It will be stated once
`lineStructure` is proved and fixes `F_X`.
-/

open Matrix Module

noncomputable section

namespace Circle

variable {m₁ m₂ m₃ : ℕ}

/-- Fourier transform of a digit-coefficient vector -/
def transformOf (Q : ℕ) [NeZero Q] (a : ZMod Q → ℂ) : ZMod Q → ℂ :=
  fun s => ∑ u : ZMod Q, a u * zeta Q ^ (s.val * u.val)

/-- digit representatives of the arcs of a list (closed or open digits) -/
def arcReps (Q : ℕ) {m : ℕ} (X : ArcList m) (closed : Bool) (i : Fin m) : Finset ℤ :=
  if closed then Finset.Icc ⌈(Q : ℝ) * X.b i⌉ ⌊(Q : ℝ) * X.e i⌋
  else Finset.Ioo ⌊(Q : ℝ) * X.b i⌋ ⌈(Q : ℝ) * X.e i⌉

/-- assemble per-list vectors into a vector on `Idx` -/
def assemble (vA : Fin m₁ → ℂ) (vB : Fin m₂ → ℂ) (vC : Fin m₃ → ℂ) : Idx m₁ m₂ m₃ → ℂ :=
  Sum.elim vA (Sum.elim vB vC)

/-- the projection of a vector to `E` (subtract list means) -/
def projE (x : Idx m₁ m₂ m₃ → ℂ) : Idx m₁ m₂ m₃ → ℂ := fun v =>
  x v - (∑ w ∈ Finset.univ.filter (fun w => listOf w = listOf v), x w) /
    ((Finset.univ.filter (fun w : Idx m₁ m₂ m₃ => listOf w = listOf v)).card : ℂ)

end Circle
