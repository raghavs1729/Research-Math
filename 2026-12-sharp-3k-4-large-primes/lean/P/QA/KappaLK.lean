import P.QA.SignBound
import P.QA.CovConst

/-!
# QA/KappaLK — the left kernel of the constant covariant (step K4a of `lem:w3-kappa`)

For a polynomial `C` in the inputs, fix the base `x` and directions `y` and put
`LK = {Y : C(x, y, U, W) = 0 whenever Y is a column of U}`.
**`lk_of_rep`**: if `C(x, y, ·, ·) ≢ 0` and `C(x, y, U, W) = 𝒫(σ_z)(N·(x, y, U, W))` for an invertible `N` with
`N x` of maximal rank for `τ_z`, then `LK` is the left kernel of a matrix of rank `q` (so it is a subspace of
dimension `Mν − q`), and every `Y ∈ LK` has all slices `Y(·, e)` in the left radical of `ι_x (τ_z ∘ N)`.
-/

open Matrix Circle Module

open scoped Kronecker

noncomputable section

namespace QA

variable {m₁ m₂ m₃ : ℕ} (T : Trio m₁ m₂ m₃)

theorem contract_transform (τ : Idx m₁ m₂ m₃ → Idx m₁ m₂ m₃ → Idx m₁ m₂ m₃ → ℂ) (N : Matrix (Idx m₁ m₂ m₃) (Idx m₁ m₂ m₃) ℂ)
    (x : Idx m₁ m₂ m₃ → ℂ) : contract (Fuchs.transform τ N) x = Nᵀ * contract τ (N *ᵥ x) * N := by
  ext b c
  simp only [contract, Fuchs.transform, Matrix.mul_apply, transpose_apply, mulVec, dotProduct, Finset.mul_sum,
    Finset.sum_mul]
  rw [Fuchs.sum4_rev]
  refine Finset.sum_congr rfl fun w _ => Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun u _ =>
    Finset.sum_congr rfl fun a _ => by ring

theorem actK_kOf {n₀ q : ℕ} (N : Matrix (Idx m₁ m₂ m₃) (Idx m₁ m₂ m₃) ℂ) (x : Idx m₁ m₂ m₃ → ℂ)
    (y : Fin n₀ × Fin 2 → Idx m₁ m₂ m₃ → ℂ) (U W : Matrix (Idx m₁ m₂ m₃ × Fuchs.Ax n₀) (Fin q) ℂ) :
    Fuchs.actK N (Fuchs.kOf x y U W) = Fuchs.kOf (N *ᵥ x) (fun t => N *ᵥ y t)
      ((N ⊗ₖ (1 : Matrix (Fuchs.Ax n₀) (Fuchs.Ax n₀) ℂ)) * U) ((N ⊗ₖ (1 : Matrix (Fuchs.Ax n₀) (Fuchs.Ax n₀) ℂ)) * W) := by
  funext c a
  rcases c with _ | t | ⟨σ, s, e⟩
  · rfl
  · rfl
  · simp only [Fuchs.actK, Fuchs.kOf, mulVec, dotProduct, Matrix.mul_apply, Fintype.sum_prod_type,
      kroneckerMap_apply, Matrix.one_apply, mul_ite, mul_one, mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq,
      Finset.mem_univ, if_true]
    split_ifs <;> rfl

set_option maxHeartbeats 1000000 in
/-- **the left kernel of the constant, at one representation** -/
theorem lk_of_rep {n₀ q : ℕ} (il : Fin n₀ → Fin 3) (hq : q = twoR T * 2 ^ n₀ + bDs T * 2 ^ n₀)
    (C : (Fuchs.PIn n₀ q → Idx m₁ m₂ m₃ → ℂ) → ℂ) (x : Idx m₁ m₂ m₃ → ℂ) (y : Fin n₀ × Fin 2 → Idx m₁ m₂ m₃ → ℂ)
    (hne : ∃ U W, C (Fuchs.kOf x y U W) ≠ 0) {z : ℂ} (hz : 0 < z.im) (N : Matrix (Idx m₁ m₂ m₃) (Idx m₁ m₂ m₃) ℂ)
    (hN : IsUnit N.det)
    (hCN : ∀ U W, C (Fuchs.kOf x y U W) =
      Fuchs.Pval il (2 * (bDs T * 2 ^ n₀)) (Fuchs.sig T z) (Fuchs.actK N (Fuchs.kOf x y U W)))
    (hmax : (contract (T.tauZ z) (N *ᵥ x)).rank = twoR T) :
    ∃ B' : Matrix (Idx m₁ m₂ m₃ × Fuchs.Ax n₀) (Idx m₁ m₂ m₃ × Fuchs.Ax n₀) ℂ, B'.rank = q ∧
      (∀ Y, (∀ (U W : Matrix (Idx m₁ m₂ m₃ × Fuchs.Ax n₀) (Fin q) ℂ) (j : Fin q), (fun i => U i j) = Y →
        C (Fuchs.kOf x y U W) = 0) ↔ B'ᵀ *ᵥ Y = 0) ∧
      ∀ Y, B'ᵀ *ᵥ Y = 0 → ∀ e, (fun a => Y (a, e)) ᵥ* contract (Fuchs.transform (T.tauZ z) N) x = 0 := by
  classical
  set NK := N ⊗ₖ (1 : Matrix (Fuchs.Ax n₀) (Fuchs.Ax n₀) ℂ)
  obtain ⟨B, hB, hker, hdet⟩ := maxRank_det T hz hmax il hq (fun t => N *ᵥ y t)
  have hC : ∀ U W, C (Fuchs.kOf x y U W) = (Uᵀ * (NKᵀ * B * NK) * W).det := by
    intro U W
    rw [hCN, actK_kOf, hdet, transpose_mul]
    simp only [Matrix.mul_assoc]
    rfl
  have hNK : IsUnit NK.det := by
    rw [det_kronecker, det_one, one_pow, mul_one]; exact hN.pow _
  have hrank : (NKᵀ * B * NK).rank = q := by
    refine le_antisymm ((rank_mul_le_left _ _).trans ((rank_mul_le_right _ _).trans hB)) ?_
    obtain ⟨U, W, h⟩ := hne
    rw [hC] at h
    have h1 := rank_of_det_ne_zero h
    rw [Fintype.card_fin] at h1
    rw [← h1]
    exact (rank_mul_le_left _ _).trans (rank_mul_le_right _ _)
  refine ⟨NKᵀ * B * NK, hrank, fun Y => ?_, fun Y hY e => ?_⟩
  · simp only [hC]; exact LK_iff _ hrank Y
  · have h1 : Bᵀ *ᵥ (NK *ᵥ Y) = 0 := by
      have hNt : IsUnit NKᵀ.det := by rw [det_transpose]; exact hNK
      have e1 : (NKᵀ * B * NK)ᵀ *ᵥ Y = NKᵀ *ᵥ (Bᵀ *ᵥ (NK *ᵥ Y)) := by
        rw [transpose_mul, transpose_mul, transpose_transpose, mulVec_mulVec, mulVec_mulVec, Matrix.mul_assoc]
      rw [e1] at hY
      have hinv : ∀ v, NKᵀ⁻¹ *ᵥ (NKᵀ *ᵥ v) = v := fun v => by
        rw [mulVec_mulVec, nonsing_inv_mul _ hNt, one_mulVec]
      rw [← hinv (Bᵀ *ᵥ (NK *ᵥ Y)), hY, mulVec_zero]
    have h2 := hker _ h1 e
    have e2 : (fun a => (NK *ᵥ Y) (a, e)) = N *ᵥ fun a => Y (a, e) := by
      funext a
      simp only [NK, mulVec, dotProduct, Fintype.sum_prod_type, kroneckerMap_apply, Matrix.one_apply, mul_ite,
        mul_one, mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true]
    rw [e2] at h2
    rw [contract_transform, Matrix.mul_assoc, ← vecMul_vecMul, ← vecMul_vecMul, vecMul_transpose, h2, zero_vecMul]

end QA
