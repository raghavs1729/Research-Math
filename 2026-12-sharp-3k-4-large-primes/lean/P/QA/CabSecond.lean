import P.QA.SchurB

/-!
# QA/CabSecond — the compressed second form is the source's second form (towards `B' = B`, input 2)

For `M₀` of rank `r` with an invertible compression `A = U₁ᵀ M₀ W₁` of size `r`:
* `M₀ W₁ A⁻¹ U₁ᵀ M₀ = M₀` (`ginv_eq`): the compression gives a generalized inverse (an entry of the difference is,
  up to `det A`, an `(r+1)`-minor of `M₀`);
* if `M₀ w' = M l` and `M'` vanishes on the radical in the sense `hᵀ M' k = 0` for `M₀ k = 0`, then
  `hᵀ M' w' = hᵀ M' W₁ A⁻¹ U₁ᵀ M l` (`second_eq`): the value `M₀(w, w') = hᵀ M' w'` of the second form in the
  coordinate-free definition (`Circle.IsSecond`, with `L ξ₀ w = L ξ h` and `L ξ₀ w' = L η l`, `M₀` alternating) does
  not depend on the choice of `w'` and equals the compressed form `C = hᵀ M' W₁ A⁻¹ U₁ᵀ M l` used in `QA/GammaSigns.lean`.
-/

open Matrix Polynomial

noncomputable section

namespace QA

variable {K : Type*} [Field K] {n : Type*} [Fintype n] [DecidableEq n] {r : ℕ}

/-- **the compression is a generalized inverse** -/
theorem ginv_eq (M₀ : Matrix n n K) (U₁ W₁ : Matrix n (Fin r) K) (hA : IsUnit (U₁ᵀ * M₀ * W₁).det)
    (hrk : M₀.rank ≤ r) : M₀ * W₁ * (U₁ᵀ * M₀ * W₁)⁻¹ * (U₁ᵀ * M₀) = M₀ := by
  have := Matrix.invertibleOfIsUnitDet _ hA
  set A := U₁ᵀ * M₀ * W₁
  by_contra hne
  obtain ⟨i, j, hij⟩ : ∃ i j, (M₀ - M₀ * W₁ * A⁻¹ * (U₁ᵀ * M₀)) i j ≠ 0 := by
    by_contra hall
    push_neg at hall
    exact hne (sub_eq_zero.mp (by ext i j; exact hall i j)).symm
  set ei : Matrix n (Fin 1) K := Matrix.of fun k _ => if k = i then 1 else 0
  set ej : Matrix n (Fin 1) K := Matrix.of fun k _ => if k = j then 1 else 0
  set N := (fromCols U₁ ei)ᵀ * M₀ * fromCols W₁ ej
  have hN : N = fromBlocks A (U₁ᵀ * M₀ * ej) (eiᵀ * M₀ * W₁) (eiᵀ * M₀ * ej) := by
    simp only [N]
    rw [transpose_fromCols, fromRows_mul, fromRows_mul_fromCols]
  have hsel : ∀ X : Matrix n n K, (eiᵀ * X * ej) 0 0 = X i j := by
    intro X; simp [ei, ej, Matrix.mul_apply]
  have hdet : N.det = A.det * (M₀ - M₀ * W₁ * A⁻¹ * (U₁ᵀ * M₀)) i j := by
    rw [hN, det_fromBlocks₁₁, invOf_eq_nonsing_inv, det_fin_one]
    congr 1
    rw [← hsel (M₀ - M₀ * W₁ * A⁻¹ * (U₁ᵀ * M₀))]
    congr 1
    simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]
  have hNr : N.rank = r + 1 := by
    rw [rank_of_isUnit _ ((isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr
      (by rw [hdet]; exact mul_ne_zero hA.ne_zero hij)))]
    simp
  have hle : N.rank ≤ M₀.rank := (rank_mul_le_left ((fromCols U₁ ei)ᵀ * M₀) (fromCols W₁ ej)).trans
    (rank_mul_le_right ((fromCols U₁ ei)ᵀ) M₀)
  rw [hNr] at hle
  omega

/-- **the value of the second form does not depend on the choice of `w'`** -/
theorem second_eq (M₀ M M' : Matrix n n K) (U₁ W₁ : Matrix n (Fin r) K) (hA : IsUnit (U₁ᵀ * M₀ * W₁).det)
    (hrk : M₀.rank ≤ r) (h l w' : n → K) (hw' : M₀ *ᵥ w' = M *ᵥ l)
    (hrad : ∀ k : n → K, M₀ *ᵥ k = 0 → h ⬝ᵥ (M' *ᵥ k) = 0) :
    h ⬝ᵥ (M' *ᵥ w') = h ⬝ᵥ (M' *ᵥ (W₁ *ᵥ ((U₁ᵀ * M₀ * W₁)⁻¹ *ᵥ (U₁ᵀ *ᵥ (M *ᵥ l))))) := by
  have hg := ginv_eq M₀ U₁ W₁ hA hrk
  set w'' := W₁ *ᵥ ((U₁ᵀ * M₀ * W₁)⁻¹ *ᵥ (U₁ᵀ *ᵥ (M *ᵥ l)))
  have hk : M₀ *ᵥ (w' - w'') = 0 := by
    rw [mulVec_sub, hw']
    have : M₀ *ᵥ w'' = M₀ *ᵥ w' := by
      calc M₀ *ᵥ w'' = M₀ *ᵥ (W₁ *ᵥ ((U₁ᵀ * M₀ * W₁)⁻¹ *ᵥ (U₁ᵀ *ᵥ (M₀ *ᵥ w')))) := by rw [hw']
        _ = (M₀ * W₁ * (U₁ᵀ * M₀ * W₁)⁻¹ * (U₁ᵀ * M₀)) *ᵥ w' := by simp only [mulVec_mulVec, Matrix.mul_assoc]
        _ = M₀ *ᵥ w' := by rw [hg]
    rw [this, hw', sub_self]
  have := hrad _ hk
  rw [mulVec_sub, dotProduct_sub, sub_eq_zero] at this
  exact this

end QA
