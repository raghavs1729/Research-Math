import P.QA.LeadMinor
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Algebra.Polynomial.Roots

/-!
# QA/SchurA — `lem:schur2` (a): a direction that does not raise the rank vanishes on the radical

w1-second.tex l.26–41. If `rank (M₀ + ε M) ≤ r` for every scalar `ε`, and `M₀` has an invertible `r × r` compression
`U₁ᵀ M₀ W₁`, then `uᵀ M v = 0` for `u` in the left and `v` in the right radical of `M₀`. Proof: the compression of
`M₀ + εM` to `[U₁ | u] × [W₁ | v]` is `[[A + εa, εβ], [εγ, ε uᵀMv]]`, whose determinant has `ε`-coefficient
`det A · uᵀMv`; if this is nonzero, some `ε` gives a compression of rank `r + 1`.
-/

open Matrix Polynomial

noncomputable section

namespace QA

variable {K : Type*} [Field K] {r s : ℕ}

/-- `det [[A + δa, δβ], [δγ, δd]]` has `δ^s`-coefficient `det A · det d` -/
theorem coeff_det_block' (A a : Matrix (Fin r) (Fin r) K) (β : Matrix (Fin r) (Fin s) K)
    (γ : Matrix (Fin s) (Fin r) K) (d : Matrix (Fin s) (Fin s) K) :
    (det (fromBlocks (A.map C + (X : K[X]) • a.map C) ((X : K[X]) • β.map C) ((X : K[X]) • γ.map C)
      ((X : K[X]) • d.map C))).coeff s = det A * det d := by
  set D : Matrix (Fin r ⊕ Fin s) (Fin r ⊕ Fin s) K[X] := fromBlocks 1 0 0 ((X : K[X]) • 1)
  have hM : fromBlocks (A.map C + (X : K[X]) • a.map C) ((X : K[X]) • β.map C) ((X : K[X]) • γ.map C)
      ((X : K[X]) • d.map C) = fromBlocks (A.map C + (X : K[X]) • a.map C) (β.map C) ((X : K[X]) • γ.map C)
        (d.map C) * D := by
    simp only [D, fromBlocks_multiply, Matrix.mul_one, Matrix.mul_zero, add_zero, zero_add, Matrix.mul_smul,
      Matrix.mul_one]
  have hD : det D = X ^ s := by
    simp [D, det_fromBlocks_zero₂₁, det_smul]
  rw [hM, det_mul, hD, mul_comm, coeff_X_pow_mul', if_pos le_rfl, Nat.sub_self, coeff_zero_eq_eval_zero,
    ← coe_evalRingHom, RingHom.map_det, RingHom.mapMatrix_apply]
  have e : (fromBlocks (A.map C + (X : K[X]) • a.map C) (β.map C) ((X : K[X]) • γ.map C) (d.map C)).map
      (evalRingHom 0) = fromBlocks A β 0 d := by
    ext i j
    rcases i with i | i <;> rcases j with j | j <;> simp
  rw [e, det_fromBlocks_zero₂₁]

/-- **`lem:schur2` (a)** -/
theorem schur_a [Infinite K] {n : Type*} [Fintype n] [DecidableEq n] (M₀ M : Matrix n n K)
    (U₁ W₁ : Matrix n (Fin r) K) (hA : IsUnit (U₁ᵀ * M₀ * W₁).det)
    (hrk : ∀ ε : K, (M₀ + ε • M).rank ≤ r) {u v : n → K} (hu : u ᵥ* M₀ = 0) (hv : M₀ *ᵥ v = 0) :
    u ⬝ᵥ (M *ᵥ v) = 0 := by
  by_contra hd
  set U' : Matrix n (Fin 1) K := Matrix.of fun i _ => u i
  set W' : Matrix n (Fin 1) K := Matrix.of fun i _ => v i
  have hMW : M₀ * W' = 0 := by
    ext i j; simpa [W', Matrix.mul_apply, mulVec, dotProduct] using congrFun hv i
  have hUM : U'ᵀ * M₀ = 0 := by
    ext i j; simpa [U', Matrix.mul_apply, vecMul, dotProduct] using congrFun hu j
  set p : K[X] := det (((fromCols U₁ U').map C)ᵀ * (M₀.map C + (X : K[X]) • M.map C) * (fromCols W₁ W').map C)
  have hgen : ∀ {a b : Type} [Fintype a] [Fintype b] (P : Matrix n a K) (Q : Matrix n b K),
      (P.map C)ᵀ * (M₀.map C + (X : K[X]) • M.map C) * Q.map C =
        (Pᵀ * M₀ * Q).map C + (X : K[X]) • (Pᵀ * M * Q).map C := by
    intro a b _ _ P Q
    rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, ← transpose_map, ← Matrix.map_mul,
      ← Matrix.map_mul, ← Matrix.map_mul, ← Matrix.map_mul]
  have z1 : U₁ᵀ * M₀ * W' = 0 := by rw [Matrix.mul_assoc, hMW, Matrix.mul_zero]
  have z2 : U'ᵀ * M₀ * W₁ = 0 := by rw [hUM, Matrix.zero_mul]
  have z3 : U'ᵀ * M₀ * W' = 0 := by rw [hUM, Matrix.zero_mul]
  have hp : p.coeff 1 = det (U₁ᵀ * M₀ * W₁) * det (U'ᵀ * M * W') := by
    rw [← coeff_det_block' (U₁ᵀ * M₀ * W₁) (U₁ᵀ * M * W₁) (U₁ᵀ * M * W') (U'ᵀ * M * W₁) (U'ᵀ * M * W')]
    simp only [p]
    congr 2
    rw [fromCols_map, fromCols_map, transpose_fromCols, fromRows_mul, fromRows_mul_fromCols, hgen, hgen, hgen,
      hgen, z1, z2, z3]
    simp
  have hd1 : det (U'ᵀ * M * W') = u ⬝ᵥ (M *ᵥ v) := by
    rw [det_unique]
    simp only [U', W', Matrix.mul_apply, transpose_apply, Matrix.of_apply, mulVec, dotProduct, Finset.sum_mul,
      Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  have hp0 : p ≠ 0 := by
    intro h0
    have := hp
    rw [h0, coeff_zero, hd1] at this
    exact mul_ne_zero hA.ne_zero hd this.symm
  obtain ⟨ε, hε⟩ : ∃ ε : K, p.eval ε ≠ 0 := by
    by_contra hall
    push_neg at hall
    exact hp0 (Polynomial.funext fun ε => by simp [hall ε])
  have hev : p.eval ε = det ((fromCols U₁ U')ᵀ * (M₀ + ε • M) * fromCols W₁ W') := by
    simp only [p]
    rw [← coe_evalRingHom, RingHom.map_det, RingHom.mapMatrix_apply]
    congr 1
    rw [Matrix.map_mul, Matrix.map_mul, transpose_map]
    simp only [Matrix.map_map]
    congr 2 <;> ext <;> simp <;> ring
  rw [hev] at hε
  have hrank : ((fromCols U₁ U')ᵀ * (M₀ + ε • M) * fromCols W₁ W').rank = r + 1 := by
    rw [rank_of_isUnit _ ((isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hε))]
    simp
  have hle := (rank_mul_le_left ((fromCols U₁ U')ᵀ * (M₀ + ε • M)) (fromCols W₁ W')).trans
    (rank_mul_le_right ((fromCols U₁ U')ᵀ) (M₀ + ε • M))
  rw [hrank] at hle
  exact absurd (hle.trans (hrk ε)) (by omega)

end QA
