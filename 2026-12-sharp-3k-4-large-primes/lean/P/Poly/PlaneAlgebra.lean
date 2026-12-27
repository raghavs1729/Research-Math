import P.Poly.SuInduction

/-!
# M12 Step 3: algebra of `su(P)` for a plane `P = span(v, w)` (`v, w` orthonormal)

`X1 = skw v w`, `X2 = skw (i v) w`, `X3 = i(vv* − ww*)`. `planeExpand`: a matrix `Y` with `Pr Y Pr = Y`
(`Pr = vv* + ww*`), `Yᴴ = −Y` and `tr Y = 0` is a real combination of `X1, X2, X3`.
-/

open Matrix

namespace CirclePlan.Poly

variable {b : ℕ}

theorem sandwich (a c d e : Fin b → ℂ) (Y : Matrix (Fin b) (Fin b) ℂ) :
    vecMulVec a (star c) * Y * vecMulVec d (star e) = (star c ⬝ᵥ (Y *ᵥ d)) • vecMulVec a (star e) := by
  ext i j
  simp only [Matrix.mul_apply, vecMulVec_apply, Matrix.smul_apply, smul_eq_mul, dotProduct, mulVec,
    Pi.star_apply]
  simp_rw [Finset.sum_mul, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
  ring

/-- the orthogonal projection onto `span(v, w)` -/
def prPlane (v w : Fin b → ℂ) : Matrix (Fin b) (Fin b) ℂ :=
  vecMulVec v (star v) + vecMulVec w (star w)

/-- `i (v v* − w w*)` -/
def x3 (v w : Fin b → ℂ) : Matrix (Fin b) (Fin b) ℂ :=
  Complex.I • (vecMulVec v (star v) - vecMulVec w (star w))

theorem skw_I_smul (v w : Fin b → ℂ) :
    skw (Complex.I • v) w = Complex.I • (vecMulVec v (star w) + vecMulVec w (star v)) := by
  simp only [skw, star_smul, smul_vecMulVec, Complex.star_def, Complex.conj_I,
    neg_smul, vecMulVec_neg, vecMulVec_smul, sub_neg_eq_add, smul_add]

theorem planeExpand (v w : Fin b → ℂ) (Y : Matrix (Fin b) (Fin b) ℂ)
    (hvv : star v ⬝ᵥ v = 1) (hww : star w ⬝ᵥ w = 1) (hvw : star v ⬝ᵥ w = 0) (hwv : star w ⬝ᵥ v = 0)
    (hY : prPlane v w * Y * prPlane v w = Y) (hsk : Yᴴ = -Y) (htr : Y.trace = 0) :
    ∃ a c d : ℝ, Y = a • skw v w + c • skw (Complex.I • v) w + d • x3 v w := by
  set m : (Fin b → ℂ) → (Fin b → ℂ) → ℂ := fun x y => star x ⬝ᵥ (Y *ᵥ y)
  have hexp : Y = m v v • vecMulVec v (star v) + m v w • vecMulVec v (star w) +
      m w v • vecMulVec w (star v) + m w w • vecMulVec w (star w) := by
    conv_lhs => rw [← hY]
    simp only [prPlane, add_mul, mul_add, sandwich, m]
    abel
  have hskew : ∀ x y, star (m x y) = -m y x := by
    intro x y
    simp only [m]
    rw [star_dotProduct, star_star, star_mulVec, hsk, vecMul_neg, neg_dotProduct,
      ← dotProduct_mulVec]
  have htr' : m v v + m w w = 0 := by
    rw [hexp] at htr
    simp only [trace_add, trace_smul, trace_vecMulVec, smul_eq_mul] at htr
    rw [dotProduct_comm v, dotProduct_comm v, dotProduct_comm w, dotProduct_comm w, hvv, hww, hvw,
      hwv] at htr
    simpa using htr
  have h11 : m v v = ((m v v).im : ℂ) * Complex.I := by
    have h := hskew v v
    apply Complex.ext
    · have := congrArg Complex.re h
      simp at this ⊢; linarith
    · simp
  have h21 : m w v = -((m v w).re : ℂ) + ((m v w).im : ℂ) * Complex.I := by
    have h : m w v = -star (m v w) := by rw [hskew v w, neg_neg]
    rw [h]
    apply Complex.ext <;> simp
  have h12 : m v w = ((m v w).re : ℂ) + ((m v w).im : ℂ) * Complex.I := (Complex.re_add_im _).symm
  have h22 : m w w = -(((m v v).im : ℂ) * Complex.I) := by
    rw [← h11]; linear_combination htr'
  refine ⟨(m v w).re, (m v w).im, (m v v).im, ?_⟩
  rw [RCLike.real_smul_eq_coe_smul (K := ℂ), RCLike.real_smul_eq_coe_smul (K := ℂ),
    RCLike.real_smul_eq_coe_smul (K := ℂ)]
  conv_lhs => rw [hexp]
  generalize (m v v).im = d at h11 h22 ⊢
  generalize (m v w).re = a at h12 h21 ⊢
  generalize (m v w).im = c at h12 h21 ⊢
  rw [h11, h12, h21, h22]
  simp only [skw, x3, star_smul, smul_vecMulVec, Complex.star_def, Complex.conj_I, neg_smul,
    vecMulVec_neg, vecMulVec_smul]
  module

end CirclePlan.Poly
