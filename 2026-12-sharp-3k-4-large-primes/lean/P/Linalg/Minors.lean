import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Dimension.Constructions

/-!
# Linalg/Minors — rank and nonvanishing minors

`Matrix.exists_submatrix_det_ne_zero`: a matrix of rank `ρ` over a field has a nonzero `ρ × ρ` minor
(not found in mathlib at this commit: grep `submatrix.*det.*ne_zero`, `minor` in
`LinearAlgebra/Matrix`). With `Matrix.rank_submatrix_le` and `Matrix.rank_of_det_ne_zero` this gives
"rank `≥ k` iff some `k`-minor is nonzero", used for ranks under specialization (B2.2) and for the
bordered minors of B2.16.
-/

open Matrix Module

namespace Matrix

variable {F : Type*} [Field F] {m n : Type*} [Fintype m] [Fintype n]

theorem exists_rows_linearIndependent (A : Matrix m n F) {k : ℕ} (hk : k ≤ A.rank) :
    ∃ r : Fin k → m, LinearIndependent F (fun i => A (r i)) := by
  obtain ⟨κ, a, ha, hspan, hli⟩ := exists_linearIndependent' F A.row
  have : Finite κ := Finite.of_injective a ha
  have := Fintype.ofFinite κ
  have hcard : Fintype.card κ = A.rank := by
    rw [← finrank_span_eq_card hli, hspan, finrank_span_range_row]
  let e : Fin k ↪ κ := (Fin.castLEEmb (hcard ▸ hk)).trans (Fintype.equivFin κ).symm.toEmbedding
  exact ⟨a ∘ e, hli.comp e e.injective⟩

theorem exists_submatrix_det_ne_zero (A : Matrix m n F) :
    ∃ (r : Fin A.rank → m) (c : Fin A.rank → n), (A.submatrix r c).det ≠ 0 := by
  obtain ⟨r, hr⟩ := exists_rows_linearIndependent A le_rfl
  set A' : Matrix (Fin A.rank) n F := A.submatrix r id
  have hA' : A'ᵀ.rank = A.rank := by
    rw [rank_transpose]
    have : LinearIndependent F A'.row := hr
    rw [this.rank_matrix, Fintype.card_fin]
  obtain ⟨c, hc⟩ := exists_rows_linearIndependent A'ᵀ hA'.ge
  refine ⟨r, c, fun h0 => ?_⟩
  have hu : IsUnit (A.submatrix r c)ᵀ := by
    rw [← linearIndependent_row_iff_isUnit]
    exact hc
  rw [isUnit_iff_isUnit_det, det_transpose, h0] at hu
  exact not_isUnit_zero hu

omit [Fintype m] in
theorem le_rank_of_submatrix_det_ne_zero (A : Matrix m n F) {k : ℕ} (r : Fin k → m)
    (c : Fin k → n) (h : (A.submatrix r c).det ≠ 0) : k ≤ A.rank := by
  have := rank_submatrix_le A r c
  rw [rank_of_det_ne_zero h, Fintype.card_fin] at this
  exact this

end Matrix
