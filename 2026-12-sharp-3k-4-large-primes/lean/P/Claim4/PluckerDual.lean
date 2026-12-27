import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.Data.Matrix.ColumnRowPartitioned

/-!
# Plücker duality between a column space and its orthogonal complement (paper Lemma plucker (b))

For `U : ι × q` and `Y : ι × κ` with `Yᵀ U = 0`, `|ι| = q + κ`, the maximal minors of `U` and the complementary
maximal minors of `Y` are proportional (with a sign depending only on the positions). Formal version without
complements: square matrices are formed through an equivalence `e : Fin q ⊕ Fin κ ≃ ι` (`sqMat e U Z` is
`[U | Z]` with rows ordered by `e`).

* `dual_identity`: `det [U|Z] · det(Yᵀ Z₀) = det [U|Z₀] · det(Yᵀ Z)` whenever `[U|Z₀]` is invertible
  (write `Z = U N₁ + Z₀ N₂`; both sides scale by `det N₂`).
* `sqMat_unit`: with `Z = e_I` the unit columns at positions `e ∘ inr`, `det [U | e_I]` (rows ordered by `e`) is the
  maximal minor of `U` on the complementary positions `e ∘ inl`, and `Yᵀ e_I` is the minor of `Y` on `e ∘ inr`.
* `plucker_dual`: for all `e`, `sign · det U_{e∘inl} · det Y_{e₁∘inr} = det U_{e₁∘inl} · det Y_{e∘inr}`.
-/

open Matrix Equiv

namespace Claim4

variable {R : Type*} [CommRing R] {ι : Type*} [Fintype ι] [DecidableEq ι] {q κ : ℕ}

/-- `[U | Z]` with rows ordered by `e` -/
def sqMat (e : Fin q ⊕ Fin κ ≃ ι) (U : Matrix ι (Fin q) R) (Z : Matrix ι (Fin κ) R) :
    Matrix (Fin q ⊕ Fin κ) (Fin q ⊕ Fin κ) R :=
  (fromCols U Z).submatrix e id

/-- **the duality identity** -/
theorem dual_identity (e : Fin q ⊕ Fin κ ≃ ι) (U : Matrix ι (Fin q) R) (Y : Matrix ι (Fin κ) R)
    (hYU : Yᵀ * U = 0) (Z Z₀ : Matrix ι (Fin κ) R) (h : IsUnit (sqMat e U Z₀).det) :
    (sqMat e U Z).det * (Yᵀ * Z₀).det = (sqMat e U Z₀).det * (Yᵀ * Z).det := by
  set S := sqMat e U Z₀
  set N : Matrix (Fin q ⊕ Fin κ) (Fin κ) R := S⁻¹ * Z.submatrix e id
  have hSN : S * N = Z.submatrix e id := by
    simp only [N, ← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ h, Matrix.one_mul]
  have hZ : Z = U * N.toRows₁ + Z₀ * N.toRows₂ := by
    rw [← fromCols_mul_fromRows, fromRows_toRows]
    ext i j
    have := congrFun (congrFun hSN (e.symm i)) j
    simp only [S, sqMat, submatrix_apply, Equiv.apply_symm_apply, id] at this
    rw [← this]
    simp only [Matrix.mul_apply, submatrix_apply, Equiv.apply_symm_apply, id]
  set B : Matrix (Fin q ⊕ Fin κ) (Fin q ⊕ Fin κ) R := fromBlocks 1 N.toRows₁ 0 N.toRows₂
  have hcols : fromCols U Z = fromCols U Z₀ * B := by
    rw [fromCols_mul_fromBlocks, hZ]; simp
  have hdet : (sqMat e U Z).det = S.det * N.toRows₂.det := by
    have : sqMat e U Z = S * B := by
      simp only [sqMat, S, hcols]
      rw [Matrix.submatrix_mul _ _ e id id Function.bijective_id]; rfl
    rw [this, det_mul, det_fromBlocks_zero₂₁, det_one, one_mul]
  have hY : Yᵀ * Z = (Yᵀ * Z₀) * N.toRows₂ := by
    rw [hZ, Matrix.mul_add, ← Matrix.mul_assoc, hYU, Matrix.zero_mul, zero_add, Matrix.mul_assoc]
  rw [hdet, hY, det_mul]; ring

/-- unit columns at the positions `e ∘ inr` -/
def unitCols (e : Fin q ⊕ Fin κ ≃ ι) : Matrix ι (Fin κ) R := fun v j => if v = e (Sum.inr j) then 1 else 0

theorem det_sqMat_unitCols (e : Fin q ⊕ Fin κ ≃ ι) (U : Matrix ι (Fin q) R) :
    (sqMat e U (unitCols e)).det = (U.submatrix (e ∘ Sum.inl) id).det := by
  have : sqMat e U (unitCols e) = fromBlocks (U.submatrix (e ∘ Sum.inl) id) 0
      (U.submatrix (e ∘ Sum.inr) id) 1 := by
    ext (a | a) (b | b) <;>
      simp [sqMat, unitCols, fromBlocks, fromCols, Matrix.one_apply]
  rw [this, det_fromBlocks_zero₁₂, det_one, mul_one]

theorem transpose_mul_unitCols (e : Fin q ⊕ Fin κ ≃ ι) (Y : Matrix ι (Fin κ) R) :
    Yᵀ * unitCols e = (Y.submatrix (e ∘ Sum.inr) id)ᵀ := by
  ext i j
  simp [Matrix.mul_apply, unitCols, transpose_apply]

/-- changing the row order changes `det [U|Z]` by a sign -/
theorem det_sqMat_change (e e' : Fin q ⊕ Fin κ ≃ ι) (U : Matrix ι (Fin q) R) (Z : Matrix ι (Fin κ) R) :
    (sqMat e U Z).det = Perm.sign (e.trans e'.symm) * (sqMat e' U Z).det := by
  have : sqMat e U Z = (sqMat e' U Z).submatrix (e.trans e'.symm) id := by
    ext a b; simp [sqMat]
  rw [this, det_permute]

/-- **Plücker duality**: maximal minors of `U` and complementary maximal minors of `Y` are proportional -/
theorem plucker_dual (U : Matrix ι (Fin q) R) (Y : Matrix ι (Fin κ) R) (hYU : Yᵀ * U = 0)
    (e₁ : Fin q ⊕ Fin κ ≃ ι) (h₁ : IsUnit (U.submatrix (e₁ ∘ Sum.inl) id).det)
    (e : Fin q ⊕ Fin κ ≃ ι) :
    (Perm.sign (e.trans e₁.symm) : R) * (U.submatrix (e ∘ Sum.inl) id).det *
        (Y.submatrix (e₁ ∘ Sum.inr) id).det =
      (U.submatrix (e₁ ∘ Sum.inl) id).det * (Y.submatrix (e ∘ Sum.inr) id).det := by
  have hid := dual_identity e₁ U Y hYU (unitCols e) (unitCols e₁)
    (by rw [det_sqMat_unitCols]; exact h₁)
  rw [det_sqMat_unitCols, transpose_mul_unitCols, transpose_mul_unitCols, det_transpose, det_transpose]
    at hid
  have hc := det_sqMat_change e e₁ U (unitCols e)
  rw [det_sqMat_unitCols] at hc
  -- `det [U|e_e]` in the order `e₁` is `sign · det U_{e∘inl}`
  have hs : (Perm.sign (e.trans e₁.symm) : R) * (Perm.sign (e.trans e₁.symm) : R) = 1 := by
    rw [← Int.cast_mul, ← Units.val_mul, Int.units_mul_self, Units.val_one, Int.cast_one]
  have h2 : (sqMat e₁ U (unitCols e)).det =
      (Perm.sign (e.trans e₁.symm) : R) * (U.submatrix (e ∘ Sum.inl) id).det := by
    rw [hc, ← mul_assoc, hs, one_mul]
  rw [h2] at hid
  exact hid

end Claim4
