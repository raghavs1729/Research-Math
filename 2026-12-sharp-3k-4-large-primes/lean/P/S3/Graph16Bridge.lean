import P.S3.Graph16Eval
import P.S3.RankBound

/-!
# S3/Graph16Bridge — exponential and full coordinates

With `z = e^t`, `x = Z_t u`: `L_t(u) = D ι_x τ_z D` (`Lt_eq_conj`, `D = diag e^{t b}`), so
`ker L_t(u) = Z_t⁻¹ ker ω(z, x)` (`Lt_ker_iff`) and the ranks agree (`rank_Lt_eq`). A principal minor larger than the
rank vanishes (`det_eq_zero_of_rank_lt`).
-/

open Matrix MvPolynomial Circle

noncomputable section

namespace S3.G16

variable {m₁ m₂ m₃ : ℕ}

theorem Zt_eq_shift (T : Trio m₁ m₂ m₃) (t : ℂ) (u : Idx m₁ m₂ m₃ → ℂ) :
    Zt T t u = fun a => S3.shift T t a * u a := rfl

theorem diag_mulVec (T : Trio m₁ m₂ m₃) (t : ℂ) (g : Idx m₁ m₂ m₃ → ℂ) :
    diagonal (S3.shift T t) *ᵥ g = Zt T t g := by
  funext a; simp [mulVec_diagonal, Zt, S3.shift]

/-- `Z_t⁻¹` -/
def ZtInv (T : Trio m₁ m₂ m₃) (t : ℂ) (h : Idx m₁ m₂ m₃ → ℂ) : Idx m₁ m₂ m₃ → ℂ :=
  fun a => Complex.exp (-(t * (T.startOf a : ℂ))) * h a

theorem Zt_ZtInv (T : Trio m₁ m₂ m₃) (t : ℂ) (h : Idx m₁ m₂ m₃ → ℂ) : Zt T t (ZtInv T t h) = h := by
  funext a; simp only [Zt, ZtInv, ← mul_assoc, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero, one_mul]

theorem ZtInv_Zt (T : Trio m₁ m₂ m₃) (t : ℂ) (h : Idx m₁ m₂ m₃ → ℂ) : ZtInv T t (Zt T t h) = h := by
  funext a; simp only [Zt, ZtInv, ← mul_assoc, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero, one_mul]

theorem Zt_add (T : Trio m₁ m₂ m₃) (t : ℂ) (g h : Idx m₁ m₂ m₃ → ℂ) : Zt T t (g + h) = Zt T t g + Zt T t h := by
  funext a; simp [Zt, mul_add]

theorem Zt_smul (T : Trio m₁ m₂ m₃) (t c : ℂ) (h : Idx m₁ m₂ m₃ → ℂ) : Zt T t (c • h) = c • Zt T t h := by
  funext a; simp [Zt]; ring

theorem Zt_sub (T : Trio m₁ m₂ m₃) (t : ℂ) (g h : Idx m₁ m₂ m₃ → ℂ) : Zt T t (g - h) = Zt T t g - Zt T t h := by
  funext a; simp [Zt, mul_sub]

/-- **kernels through the diagonal change** -/
theorem Lt_ker_iff (T : Trio m₁ m₂ m₃) (t : ℂ) (u g : Idx m₁ m₂ m₃ → ℂ) :
    T.Lt t u *ᵥ g = 0 ↔ contract (T.tauZ (Complex.exp t)) (Zt T t u) *ᵥ Zt T t g = 0 := by
  rw [S3.Lt_eq_conj, ← mulVec_mulVec, ← mulVec_mulVec, diag_mulVec, diag_mulVec, ← Zt_eq_shift]
  constructor
  · intro h
    have h2 := congrArg (ZtInv T t) h
    rwa [ZtInv_Zt, show ZtInv T t 0 = 0 by funext a; simp [ZtInv]] at h2
  · intro h; rw [h]; funext a; simp [Zt]

/-- **ranks through the diagonal change** -/
theorem rank_Lt_eq (T : Trio m₁ m₂ m₃) (t : ℂ) (u : Idx m₁ m₂ m₃ → ℂ) :
    (T.Lt t u).rank = (contract (T.tauZ (Complex.exp t)) (Zt T t u)).rank := by
  rw [S3.Lt_eq_conj, rank_mul_eq_left_of_isUnit_det _ _ (S3.isUnit_det_shift T t),
    rank_mul_eq_right_of_isUnit_det _ _ (S3.isUnit_det_shift T t), ← Zt_eq_shift]

/-- a principal minor larger than the rank vanishes -/
theorem det_eq_zero_of_rank_lt {ι : Type*} [Fintype ι] [DecidableEq ι] (M : Matrix ι ι ℂ) (J : Finset ι)
    (h : M.rank < J.card) : (M.submatrix (Subtype.val : J → ι) Subtype.val).det = 0 := by
  by_contra hne
  have h2 := rank_submatrix_le M (Subtype.val : J → ι) (Subtype.val : J → ι)
  rw [rank_of_det_ne_zero hne, Fintype.card_coe] at h2
  omega

/-- the rank of a matrix with a large kernel -/
theorem rank_le_of_ker {ι : Type*} [Fintype ι] [DecidableEq ι] (M : Matrix ι ι ℂ)
    (W : Submodule ℂ (ι → ℂ)) (hW : ∀ k ∈ W, M *ᵥ k = 0) :
    M.rank + Module.finrank ℂ W ≤ Fintype.card ι := by
  have h1 := LinearMap.finrank_range_add_finrank_ker M.mulVecLin
  rw [Module.finrank_fintype_fun_eq_card] at h1
  have h2 : W ≤ LinearMap.ker M.mulVecLin := fun k hk => hW k hk
  have h3 := Submodule.finrank_mono h2
  rw [← Matrix.finrank_range_mulVecLin]
  omega

end S3.G16
