import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Fintype.Pi

/-!
# QA/PcovBase — the auxiliary space `ℂ^ν = (ℂ²)^{⊗ n₀}` and the operators `P_j`, `Q_j`
-/

namespace Fuchs

variable {n₀ : ℕ}

/-- the auxiliary space `ℂ^ν`, `ν = 2^{n₀}` -/
abbrev Ax (n₀ : ℕ) := Fin n₀ → Fin 2

/-- `P_j = e₁₂` on the `j`-th factor -/
def PjM {R : Type*} [Zero R] [One R] (j : Fin n₀) : Matrix (Ax n₀) (Ax n₀) R :=
  fun e e' => if e j = 0 ∧ e' = Function.update e j 1 then 1 else 0

/-- `Q_j = e₂₁` on the `j`-th factor -/
def QjM {R : Type*} [Zero R] [One R] (j : Fin n₀) : Matrix (Ax n₀) (Ax n₀) R :=
  fun e e' => if e j = 1 ∧ e' = Function.update e j 0 then 1 else 0

end Fuchs
