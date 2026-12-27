import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.LinearIndependent.Defs
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Column-reduced polynomial bases (MISSING M6, first half; kernelvariation.md l.177–189)

Columns `Y_j ∈ F[T]^s`, a shift `W : Fin s → ℤ`, integers `c_j`. `Y` is bounded by `c` if
`deg (Y_j)_v ≤ W_v + c_j` for all `v, j` (a negative bound means the entry is `0`). The leading matrix
`L_{vj}` is the coefficient of `T^{W_v + c_j}` in `(Y_j)_v` (zero for a negative exponent). `Y` is
`W`-column-reduced with column degrees `c` if it is bounded by `c` and `L` has independent columns.

`exists_reduced` (in `P/Bases/Exists.lean`): if the columns of `Y` are `F[T]`-independent, a unimodular column change `Y U`
is `W`-column-reduced for some `c` — the text's argument: minimize `∑ c_j`; a dependence of the leading
columns lets one lower the largest participating `c_j`.
-/

open Polynomial

namespace PolyBasis

variable {F : Type*} [Field F]

/-- coefficient at an integer exponent (`0` below zero) -/
def icoeff (p : F[X]) (k : ℤ) : F := if 0 ≤ k then p.coeff k.toNat else 0

/-- `deg (Y_j)_v ≤ W_v + c_j` for all `v, j` -/
def Bounded {s h : ℕ} (Y : Matrix (Fin s) (Fin h) F[X]) (W : Fin s → ℤ) (c : Fin h → ℤ) : Prop :=
  ∀ v j (n : ℕ), W v + c j < n → (Y v j).coeff n = 0

/-- the leading matrix for the shift `W` and column degrees `c` -/
def lead {s h : ℕ} (Y : Matrix (Fin s) (Fin h) F[X]) (W : Fin s → ℤ) (c : Fin h → ℤ) :
    Matrix (Fin s) (Fin h) F :=
  Matrix.of fun v j => icoeff (Y v j) (W v + c j)

/-- `W`-column-reduced with column degrees `c` -/
def IsReduced {s h : ℕ} (Y : Matrix (Fin s) (Fin h) F[X]) (W : Fin s → ℤ) (c : Fin h → ℤ) : Prop :=
  Bounded Y W c ∧ LinearIndependent F (lead Y W c).col

end PolyBasis
