import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.GroupTheory.Perm.Sign

/-!
# Circle/Pf — a Pfaffian for the statements (definition only)

`pfDef A = (1 / (2ⁿ n!)) Σ_{σ ∈ S_{2n}} sgn σ ∏_{i<n} A_{σ(2i), σ(2i+1)}` for a `2n × 2n` matrix over a
field of characteristic zero. This is only used to *state* B5.6; the Pfaffian library proved on
(`Matrix.pf`, `pf_sq`, …) should be bridged to it (`pfDef = Matrix.pf` on
alternating matrices) when B5.6 is proved.
-/

open Equiv

noncomputable section

namespace Circle

/-- the Pfaffian by the permutation-sum formula -/
def pfDef {F : Type*} [Field F] (n : ℕ) (A : Matrix (Fin (2 * n)) (Fin (2 * n)) F) : F :=
  (1 / ((2 : F) ^ n * (n.factorial : F))) *
    ∑ σ : Perm (Fin (2 * n)), (Perm.sign σ : ℤ) •
      ∏ i : Fin n, A (σ ⟨2 * i, by omega⟩) (σ ⟨2 * i + 1, by omega⟩)

end Circle
