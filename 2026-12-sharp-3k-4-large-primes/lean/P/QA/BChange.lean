import P.QA.SchurTensor
import P.QA.Pcov

/-!
# QA/BChange — `ℒ(δ)` in an adapted basis is `Lten` (`prop:w3-bounded`, the change of basis)

For a basis `Θ` (with a right inverse) in which `ι_x Φ` is `diag(0, A)` and each `ι_{y_α} Φ` is `[[0, β_α], [γ_α, a_α]]`,
the compressed minor `det (Uᵀ ℒ W)` equals `det (U'ᵀ Lten W')` with `U' = (Θ⁻¹ ⊗ I) U`, `W' = (Θ⁻¹ ⊗ I) W`
(`det_Lmat_change`).
-/

open Matrix Polynomial Circle

open scoped Kronecker

noncomputable section

namespace QA

open Fuchs (Ax PjM QjM)

variable {m₁ m₂ m₃ n₀ q : ℕ} {O : Type*} [CommRing O]

theorem kron_one_mapC {a : Type*} (R : Matrix (Idx m₁ m₂ m₃) a O) :
    (R ⊗ₖ (1 : Matrix (Ax n₀) (Ax n₀) O)).map C = R.map C ⊗ₖ (1 : Matrix (Ax n₀) (Ax n₀) O[X]) := by
  ext i j; simp [kroneckerMap_apply, Matrix.one_apply]; split_ifs <;> simp

theorem kron_conj' {a b : Type*} [Fintype a] [Fintype b] (P : Matrix (Idx m₁ m₂ m₃) a O)
    (M : Matrix (Idx m₁ m₂ m₃) (Idx m₁ m₂ m₃) O) (Q : Matrix (Idx m₁ m₂ m₃) b O) (Xm : Matrix (Ax n₀) (Ax n₀) O[X]) :
    ((P ⊗ₖ (1 : Matrix (Ax n₀) (Ax n₀) O)).map C)ᵀ * (M.map C ⊗ₖ Xm) * (Q ⊗ₖ (1 : Matrix (Ax n₀) (Ax n₀) O)).map C =
      (Pᵀ * M * Q).map C ⊗ₖ Xm := by
  rw [kron_one_mapC, kron_one_mapC, ← kroneckerMap_transpose, transpose_one, ← mul_kronecker_mul, ← mul_kronecker_mul, Matrix.one_mul,
    Matrix.mul_one, Matrix.map_mul, Matrix.map_mul, transpose_map]

theorem kron_one_mul_one {a : Type*} [Fintype a] [DecidableEq a] (P : Matrix (Idx m₁ m₂ m₃) a O)
    (Pi : Matrix a (Idx m₁ m₂ m₃) O) (h : P * Pi = 1) :
    ((P ⊗ₖ (1 : Matrix (Ax n₀) (Ax n₀) O)).map C) * (Pi ⊗ₖ (1 : Matrix (Ax n₀) (Ax n₀) O)).map C = 1 := by
  rw [← Matrix.map_mul, ← mul_kronecker_mul, h, Matrix.one_mul, one_kronecker_one]
  exact Matrix.map_one _ (map_zero _) (map_one _)

variable {L : Type*} [Field L] [CharZero L] {R Y : Type*} [Fintype R] [DecidableEq R] [Fintype Y] [DecidableEq Y]

open scoped PowerSeries

/-- **the change of basis** -/
theorem det_Lmat_change (il : Fin n₀ → Fin 3) (Φ : Idx m₁ m₂ m₃ → Idx m₁ m₂ m₃ → Idx m₁ m₂ m₃ → L⟦X⟧)
    (k : Fuchs.PIn n₀ q → Idx m₁ m₂ m₃ → L⟦X⟧) (Θ : Matrix (Idx m₁ m₂ m₃) (R ⊕ Y) L⟦X⟧)
    (Θi : Matrix (R ⊕ Y) (Idx m₁ m₂ m₃) L⟦X⟧) (hΘ : Θ * Θi = 1) (A : Matrix Y Y L⟦X⟧)
    (β : Fin n₀ × Fin 2 → Matrix R Y L⟦X⟧) (γ : Fin n₀ × Fin 2 → Matrix Y R L⟦X⟧)
    (a : Fin n₀ × Fin 2 → Matrix Y Y L⟦X⟧)
    (hG : Θᵀ * Fuchs.ctrS Φ (k (Sum.inl ())) * Θ = fromBlocks 0 0 0 A)
    (hN : ∀ α : Fin n₀ × Fin 2, Θᵀ * Fuchs.ctrS Φ (Fuchs.prjV (il α.1) (k (Sum.inr (Sum.inl α)))) * Θ =
      fromBlocks 0 (β α) (γ α) (a α)) :
    (((Fuchs.Umat 0 k).map C)ᵀ * Fuchs.Lmat il Φ k * (Fuchs.Umat 1 k).map C).det =
      ((((Θi ⊗ₖ (1 : Matrix (Ax n₀) (Ax n₀) L⟦X⟧)) * Fuchs.Umat 0 k).map C)ᵀ * Lten A β γ a *
        (((Θi ⊗ₖ (1 : Matrix (Ax n₀) (Ax n₀) L⟦X⟧)) * Fuchs.Umat 1 k).map C)).det := by
  set E := (Θ ⊗ₖ (1 : Matrix (Ax n₀) (Ax n₀) L⟦X⟧)).map C
  set Ei := (Θi ⊗ₖ (1 : Matrix (Ax n₀) (Ax n₀) L⟦X⟧)).map C
  have hEE : E * Ei = 1 := kron_one_mul_one Θ Θi hΘ
  have h1 : Eᵀ * Fuchs.Lmat il Φ k * E = Lten A β γ a := by
    simp only [Fuchs.Lmat, Lten, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_sum,
      Matrix.sum_mul, E, kron_conj', hG]
    congr 2
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Fin.sum_univ_two, hN (j, 0), hN (j, 1)]
    simp [XopR]
  have h2 : Fuchs.Lmat il Φ k = Eiᵀ * Lten A β γ a * Ei := by
    rw [← h1]
    have : Eiᵀ * (Eᵀ * Fuchs.Lmat il Φ k * E) * Ei = (E * Ei)ᵀ * Fuchs.Lmat il Φ k * (E * Ei) := by
      rw [transpose_mul]; simp only [Matrix.mul_assoc]
    rw [this, hEE, transpose_one, Matrix.one_mul, Matrix.mul_one]
  rw [h2, Matrix.map_mul, Matrix.map_mul, transpose_mul]
  simp only [Matrix.mul_assoc]
  rfl

end QA
