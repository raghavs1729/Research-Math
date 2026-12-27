import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.LinearAlgebra.Matrix.Polynomial

/-!
# QA/LeadMinor — the leading coefficient of a compressed minor (`lem:leadminor`, algebraic part)

w1-second.tex l.127–149. For `ℒ(δ) = L₀ + δ L₁` and columns `U = [U₁ | U'], W = [W₁ | W']` with
`U₁ᵀ L₀ W₁ = A` invertible, `U'ᵀ L₀ = 0`, `L₀ W' = 0` (the primed columns lie in the radicals of `L₀`) and
`U'ᵀ L₁ W' = 0` (`lem:schur2` (a)), the matrix `Uᵀ ℒ(δ) W` is `[[A + δa, δβ], [δγ, 0]]`, hence `δ^{2s}` divides its
determinant (`s` = number of primed columns) and the coefficient of `δ^{2s}` is `det A · det (−γ A⁻¹ β)`: the
compressed minor of the Schur matrix `Γ = −γ A⁻¹ β` (`lem:schur2` (c)). In particular it is nonzero as soon as
`γ A⁻¹ β` is nonsingular.

(Remark on the source: the identification of the whole array of `δ^{2βν}` coefficients with the minors of `ℒ_*`
needs `rk Γ ≤ βν`, which holds where it is used since `b_D` is the largest rank; the nonvanishing used here does not.)
-/

open Matrix Polynomial

noncomputable section

namespace QA

variable {K : Type*} [Field K] {ρ σ : Type} [Fintype ρ] [DecidableEq ρ] [Fintype σ] [DecidableEq σ]

/-- `det [[A + δa, δβ], [δγ, 0]] = δ^{2s} det [[A + δa, β], [γ, 0]]` and its value at `δ = 0` -/
theorem coeff_det_block (A a : Matrix ρ ρ K) (β : Matrix ρ σ K)
    (γ : Matrix σ ρ K) [Invertible A] :
    (det (fromBlocks (A.map C + (X : K[X]) • a.map C) ((X : K[X]) • β.map C) ((X : K[X]) • γ.map C) 0)).coeff
      (2 * Fintype.card σ) = det A * det (-(γ * A⁻¹ * β)) := by
  set D : Matrix (ρ ⊕ σ) (ρ ⊕ σ) K[X] := fromBlocks 1 0 0 ((X : K[X]) • 1)
  have hM : fromBlocks (A.map C + (X : K[X]) • a.map C) ((X : K[X]) • β.map C) ((X : K[X]) • γ.map C) 0 =
      D * fromBlocks (A.map C + (X : K[X]) • a.map C) (β.map C) (γ.map C) 0 * D := by
    simp only [D, fromBlocks_multiply, Matrix.one_mul, Matrix.zero_mul, add_zero, zero_add, Matrix.mul_one,
      Matrix.mul_zero, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one, smul_zero]
  have hD : det D = X ^ Fintype.card σ := by
    simp [D, det_fromBlocks_zero₂₁, det_smul]
  rw [hM, det_mul, det_mul, hD, mul_comm _ ((X : K[X]) ^ Fintype.card σ), ← mul_assoc, ← pow_add,
    show Fintype.card σ + Fintype.card σ = 2 * Fintype.card σ by ring,
    coeff_X_pow_mul',
    if_pos le_rfl, Nat.sub_self, coeff_zero_eq_eval_zero, ← coe_evalRingHom, RingHom.map_det,
    RingHom.mapMatrix_apply]
  have e : (fromBlocks (A.map C + (X : K[X]) • a.map C) (β.map C) (γ.map C) 0).map (evalRingHom 0) =
      fromBlocks A β γ 0 := by
    ext i j
    rcases i with i | i <;> rcases j with j | j <;> simp
  rw [e, det_fromBlocks₁₁, zero_sub, Matrix.invOf_eq_nonsing_inv]

/-- **the leading coefficient of a compressed minor** -/
theorem coeff_det_compress {n : Type*} [Fintype n] [DecidableEq n] (L₀ L₁ : Matrix n n K)
    (U₁ W₁ : Matrix n ρ K) (U' W' : Matrix n σ K) (hA : IsUnit (U₁ᵀ * L₀ * W₁).det)
    (hU : U'ᵀ * L₀ = 0) (hW : L₀ * W' = 0) (h11 : U'ᵀ * L₁ * W' = 0) :
    (det (((fromCols U₁ U').map C)ᵀ * (L₀.map C + (X : K[X]) • L₁.map C) * (fromCols W₁ W').map C)).coeff
        (2 * Fintype.card σ) =
      det (U₁ᵀ * L₀ * W₁) * det (-((U'ᵀ * L₁ * W₁) * (U₁ᵀ * L₀ * W₁)⁻¹ * (U₁ᵀ * L₁ * W'))) := by
  have := Matrix.invertibleOfIsUnitDet _ hA
  rw [← coeff_det_block (U₁ᵀ * L₀ * W₁) (U₁ᵀ * L₁ * W₁) (U₁ᵀ * L₁ * W') (U'ᵀ * L₁ * W₁)]
  congr 2
  have hgen : ∀ {a b : Type} [Fintype a] [Fintype b] (P : Matrix n a K) (Q : Matrix n b K),
      (P.map C)ᵀ * (L₀.map C + (X : K[X]) • L₁.map C) * Q.map C =
        (Pᵀ * L₀ * Q).map C + (X : K[X]) • (Pᵀ * L₁ * Q).map C := by
    intro a b _ _ P Q
    rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, ← transpose_map, ← Matrix.map_mul,
      ← Matrix.map_mul, ← Matrix.map_mul, ← Matrix.map_mul]
  have z1 : U₁ᵀ * L₀ * W' = 0 := by rw [Matrix.mul_assoc, hW, Matrix.mul_zero]
  have z2 : U'ᵀ * L₀ * W₁ = 0 := by rw [hU, Matrix.zero_mul]
  have z3 : U'ᵀ * L₀ * W' = 0 := by rw [hU, Matrix.zero_mul]
  rw [fromCols_map, fromCols_map, transpose_fromCols, fromRows_mul, fromRows_mul_fromCols, hgen, hgen, hgen, hgen,
    z1, z2, z3, h11]
  simp

end QA
