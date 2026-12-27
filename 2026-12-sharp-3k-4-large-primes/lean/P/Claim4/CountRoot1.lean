import P.Claim4.R1Alg
import P.Claim4.R2Root
import P.Claim4.CountEval

/-!
# `count`, step (d), helpers

* `Claim4.gMat_diag_conj_eq`: `gMat` under a diagonal congruence (the identity inside `rank_gMat_diag_conj`), and the
  kernel version `gMat_diag_conj_ker`;
* `Claim4.radSpace_of_NB`: `NB N M v = 0` puts `v` in the radical space of `(N, M)` (through the explicit adapted
  basis, `lstar_adaptedBlock`, `mulVec_lstar_eq_zero_iff`);
* `Claim4.radSpace_of_reindex`: the radical space under reindexing.
-/

open Matrix

noncomputable section

namespace Claim4

section diag

variable {K : Type*} [Field K] {n k m : Type*} [Fintype n] [DecidableEq n] [Fintype k] [DecidableEq k]
  [Fintype m] (Δ : n → K) (hΔ : ∀ v, Δ v ≠ 0) (M : Matrix n n K) (r c : k → n)

include hΔ in
theorem gMat_diag_conj_eq (coef : m → K) (Φ Ψ : m → Matrix n n K) :
    gMat (diagonal Δ * M * diagonal Δ) r c coef (fun a => diagonal Δ * Φ a * diagonal Δ)
      (fun a => diagonal Δ * Ψ a * diagonal Δ) =
      (((∏ i, Δ (c i)) * ∏ i, Δ (r i)) * ((∏ i, Δ (c i)) * ∏ i, Δ (r i)) * ((∏ i, Δ (c i)) * ∏ i, Δ (r i))) •
        (diagonal Δ * gMat M r c coef Φ Ψ * diagonal Δ) := by
  set e := (∏ i, Δ (c i)) * ∏ i, Δ (r i)
  have hDt : (diagonal Δ)ᵀ = diagonal Δ := diagonal_transpose _
  have hDit : (diagonal fun v => (Δ v)⁻¹)ᵀ = diagonal fun v => (Δ v)⁻¹ := diagonal_transpose _
  have hDiD' : ∀ X : Matrix n n K, (diagonal fun v => (Δ v)⁻¹) * (diagonal Δ * X) = X := fun X => by
    rw [← Matrix.mul_assoc, diag_inv_mul Δ hΔ, Matrix.one_mul]
  have hDDi' : ∀ X : Matrix n n K, diagonal Δ * ((diagonal fun v => (Δ v)⁻¹) * X) = X := fun X => by
    rw [← Matrix.mul_assoc, diag_mul_inv Δ hΔ, Matrix.one_mul]
  rw [gMat, gMat, blkA_diag_conj Δ hΔ M r c, blkK_diag_conj Δ hΔ M r c]
  simp only [Matrix.transpose_smul, Matrix.transpose_mul, hDt, hDit, Matrix.smul_mul, Matrix.mul_smul,
    Finset.smul_sum, Matrix.sum_mul, Matrix.mul_sum, smul_smul, Matrix.mul_assoc, hDiD', hDDi',
    Matrix.neg_mul, Matrix.mul_neg, smul_neg]
  congr 1
  refine Finset.sum_congr rfl fun a _ => ?_
  congr 1
  ring

include hΔ in
/-- **kernels under a diagonal congruence** -/
theorem gMat_diag_conj_ker (coef : m → K) (Φ Ψ : m → Matrix n n K) (w : n → K)
    (hw : gMat (diagonal Δ * M * diagonal Δ) r c coef (fun a => diagonal Δ * Φ a * diagonal Δ)
      (fun a => diagonal Δ * Ψ a * diagonal Δ) *ᵥ w = 0) :
    gMat M r c coef Φ Ψ *ᵥ (diagonal Δ *ᵥ w) = 0 := by
  have he : (∏ i, Δ (c i)) * ∏ i, Δ (r i) ≠ 0 := mul_ne_zero (Finset.prod_ne_zero_iff.2 fun i _ => hΔ _)
    (Finset.prod_ne_zero_iff.2 fun i _ => hΔ _)
  rw [gMat_diag_conj_eq Δ hΔ, Matrix.smul_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec] at hw
  have h1 := smul_eq_zero.1 hw
  rcases h1 with h | h
  · exact absurd h (mul_ne_zero (mul_ne_zero he he) he)
  · have h2 := congrArg (fun z => diagonal (fun v => (Δ v)⁻¹) *ᵥ z) h
    simp only [Matrix.mulVec_mulVec, Matrix.mulVec_zero] at h2
    rw [← Matrix.mul_assoc, diag_inv_mul Δ hΔ, Matrix.one_mul, ← Matrix.mulVec_mulVec] at h2
    exact h2

end diag

section rad

variable {K : Type*} [Field K]

/-- **`NB v = 0` puts `v` in the radical space** -/
theorem radSpace_of_NB {m s : ℕ} {N : Matrix (Fin m ⊕ Fin s) (Fin m ⊕ Fin s) K}
    (M : Matrix (Fin m ⊕ Fin s) (Fin m ⊕ Fin s) K) (hN : Nᵀ = -N) (hA : IsUnit N.toBlocks₁₁.det)
    (hrank : N.rank ≤ m) (hfirst : ∀ z z', N *ᵥ z = 0 → N *ᵥ z' = 0 → z ⬝ᵥ (M *ᵥ z') = 0)
    (v : Fin m ⊕ Fin s → K) (hv : NB N M *ᵥ v = 0) : v ∈ Circle.radSpace N M := by
  set D := adaptedBlock M hN hA hrank hfirst
  rw [← D.mulVec_lstar_eq_zero_iff]
  have h := lstar_adaptedBlock M hN hA hrank hfirst
  rw [← h, Matrix.smul_mulVec] at hv
  exact (smul_eq_zero.1 hv).resolve_left (pow_ne_zero _ hA.ne_zero)

/-- the radical space under reindexing -/
theorem radSpace_of_reindex {ι ι' : Type*} [Fintype ι] [Fintype ι'] (σ : ι' ≃ ι) {N M : Matrix ι ι K}
    (v : ι → K) (hv : v ∘ σ ∈ Circle.radSpace (N.submatrix σ σ) (M.submatrix σ σ)) :
    v ∈ Circle.radSpace N M := by
  have e : ∀ (P : Matrix ι ι K) (w : ι → K), P.submatrix σ σ *ᵥ (w ∘ σ) = (P *ᵥ w) ∘ σ := fun P w => by
    funext i
    simp only [Matrix.mulVec, dotProduct, Matrix.submatrix_apply, Function.comp_apply]
    exact Equiv.sum_comp σ (fun k => P (σ i) k * w k)
  obtain ⟨h0, W, hW, hZ⟩ := hv
  rw [e] at h0
  refine ⟨funext fun i => by simpa using congrFun h0 (σ.symm i), W ∘ σ.symm, ?_, fun Z hz => ?_⟩
  · have hWW : (W ∘ σ.symm) ∘ σ = W := by funext; simp
    have hW' : (N *ᵥ (W ∘ σ.symm)) ∘ σ = (M *ᵥ v) ∘ σ := by
      rw [← e, ← e, hWW]; exact hW
    funext i; simpa using congrFun hW' (σ.symm i)
  · have h1 := hZ (Z ∘ σ) (by rw [e, hz]; rfl)
    rw [show W = (W ∘ σ.symm) ∘ σ by funext; simp, e] at h1
    rw [← h1]
    simp only [dotProduct, Function.comp_apply]
    exact (Equiv.sum_comp σ (fun i => Z i * (M *ᵥ (W ∘ σ.symm)) i)).symm

end rad

end Claim4
