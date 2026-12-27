import P.QA.GammaBlocks
import P.QA.LeftKer
import P.QA.SchurTensor
import P.QA.BRank

/-!
# QA/PvalDet — `𝒫(τ)(x, y, U, W) = det(Uᵀ B W)` at a point of maximal rank (step K3 of `lem:w3-kappa`)

At a complex form `τ` and a base input `x` of maximal rank `r₀` (compression `A₀ = V₁ᵀ ι_xτ Z₁` invertible), with
bases `[H_L | V₁]`, `[H_R | Z₁]` adapted to the radicals, and directions `y` whose sign blocks `Γ_e` have rank `≤ b`,
**`pval_eq_det`**: there is one matrix `B` of rank `≤ q = r₀ν + bν` with left kernel inside `H_L ⊗ ℂ^ν` and
`𝒫(τ)(x, y, U, W) = det(Uᵀ B W)` for **all** `U, W` (`QA.coeff_minor_eq` in the adapted basis).
-/

open Matrix Polynomial Circle

open scoped Kronecker

noncomputable section

namespace Fuchs

variable {m₁ m₂ m₃ n₀ : ℕ}

theorem rank_fromBlocks_diag_le {F m n : Type*} [Field F] [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    (G : Matrix m m F) (A : Matrix n n F) : (fromBlocks G 0 0 A).rank ≤ G.rank + Fintype.card n := by
  have e : fromBlocks G 0 0 A = fromBlocks G 0 0 0 + fromRows (0 : Matrix m n F) (1 : Matrix n n F) * A *
      fromCols (0 : Matrix n m F) (1 : Matrix n n F) := by
    ext i j; rcases i with i | i <;> rcases j with j | j <;>
      simp [Matrix.mul_apply, Matrix.one_apply, Fintype.sum_sum_type]
  rw [e]
  refine (QA.rank_add_le' _ _).trans (add_le_add (QA.rank_fromBlocks_zero G) ?_)
  exact (rank_mul_le_left _ _).trans ((rank_mul_le_right _ _).trans (rank_le_card_width _))

/-- the Kronecker lift of a basis `[H | V]` -/
def kc {h r₀ : ℕ} (H : Matrix (Idx m₁ m₂ m₃) (Fin h) ℂ) (V : Matrix (Idx m₁ m₂ m₃) (Fin r₀) ℂ) :
    Matrix (Idx m₁ m₂ m₃ × Ax n₀) ((Fin h × Ax n₀) ⊕ (Fin r₀ × Ax n₀)) ℂ :=
  fromCols (H ⊗ₖ (1 : Matrix (Ax n₀) (Ax n₀) ℂ)) (V ⊗ₖ (1 : Matrix (Ax n₀) (Ax n₀) ℂ))

/-- the Kronecker lift of an inverse -/
def kr {h r₀ : ℕ} (P' : Matrix (Fin h ⊕ Fin r₀) (Idx m₁ m₂ m₃) ℂ) :
    Matrix ((Fin h × Ax n₀) ⊕ (Fin r₀ × Ax n₀)) (Idx m₁ m₂ m₃ × Ax n₀) ℂ :=
  fromRows (P'.toRows₁ ⊗ₖ (1 : Matrix (Ax n₀) (Ax n₀) ℂ)) (P'.toRows₂ ⊗ₖ (1 : Matrix (Ax n₀) (Ax n₀) ℂ))

theorem kc_kr {h r₀ : ℕ} (H : Matrix (Idx m₁ m₂ m₃) (Fin h) ℂ) (V : Matrix (Idx m₁ m₂ m₃) (Fin r₀) ℂ)
    (P' : Matrix (Fin h ⊕ Fin r₀) (Idx m₁ m₂ m₃) ℂ) (hP : fromCols H V * P' = 1) :
    kc (n₀ := n₀) H V * kr (n₀ := n₀) P' = (1 : Matrix (Idx m₁ m₂ m₃ × Ax n₀) (Idx m₁ m₂ m₃ × Ax n₀) ℂ) := by
  have e : fromCols H V * P' = H * P'.toRows₁ + V * P'.toRows₂ := by
    conv_lhs => rw [← fromRows_toRows P']
    rw [fromCols_mul_fromRows]
  rw [kc, kr, fromCols_mul_fromRows, ← mul_kronecker_mul, ← mul_kronecker_mul, Matrix.one_mul,
    ← add_kronecker, ← e, hP, one_kronecker_one]

theorem kr_kc {h r₀ : ℕ} (H : Matrix (Idx m₁ m₂ m₃) (Fin h) ℂ) (V : Matrix (Idx m₁ m₂ m₃) (Fin r₀) ℂ)
    (P' : Matrix (Fin h ⊕ Fin r₀) (Idx m₁ m₂ m₃) ℂ) (hP : P' * fromCols H V = 1) :
    kr (n₀ := n₀) P' * kc (n₀ := n₀) H V = (1 : Matrix ((Fin h × Ax n₀) ⊕ (Fin r₀ × Ax n₀)) ((Fin h × Ax n₀) ⊕ (Fin r₀ × Ax n₀)) ℂ) := by
  have e := hP
  rw [← fromRows_toRows P', fromRows_mul_fromCols, ← fromBlocks_one] at e
  obtain ⟨e1, e2, e3, e4⟩ := fromBlocks_inj.mp e
  rw [kc, kr, fromRows_mul_fromCols, ← mul_kronecker_mul, ← mul_kronecker_mul, ← mul_kronecker_mul,
    ← mul_kronecker_mul, Matrix.one_mul, e1, e2, e3, e4, one_kronecker_one, zero_kronecker, zero_kronecker,
    one_kronecker_one, ← fromBlocks_one]

set_option maxHeartbeats 1000000 in
/-- **`𝒫(τ)(x, y, ·, ·)` is a compressed determinant** -/
theorem pval_eq_det {r₀ h b : ℕ} (il : Fin n₀ → Fin 3) (τ : Idx m₁ m₂ m₃ → Idx m₁ m₂ m₃ → Idx m₁ m₂ m₃ → ℂ)
    (x : Idx m₁ m₂ m₃ → ℂ) (y : Fin n₀ × Fin 2 → Idx m₁ m₂ m₃ → ℂ)
    (V₁ Z₁ : Matrix (Idx m₁ m₂ m₃) (Fin r₀) ℂ) (hV : IsUnit (V₁ᵀ * ctrS τ x * Z₁).det)
    (hmax : ∀ x' : Idx m₁ m₂ m₃ → ℂ, (ctrS τ x').rank ≤ r₀)
    (HL HR : Matrix (Idx m₁ m₂ m₃) (Fin h) ℂ) (hL : HLᵀ * ctrS τ x = 0) (hR : ctrS τ x * HR = 0)
    (PL' PR' : Matrix (Fin h ⊕ Fin r₀) (Idx m₁ m₂ m₃) ℂ)
    (hPL : fromCols HL V₁ * PL' = 1) (hPL' : PL' * fromCols HL V₁ = 1)
    (hPR : fromCols HR Z₁ * PR' = 1) (hPR' : PR' * fromCols HR Z₁ = 1)
    (hblk : ∀ e, (Gsign il τ x y V₁ Z₁ HL HR e).rank ≤ b) {q : ℕ} (hq : q = r₀ * 2 ^ n₀ + b * 2 ^ n₀) :
    ∃ B : Matrix (Idx m₁ m₂ m₃ × Ax n₀) (Idx m₁ m₂ m₃ × Ax n₀) ℂ, B.rank ≤ q ∧
      (∀ Y, Bᵀ *ᵥ Y = 0 → ∃ v, Y = (HL ⊗ₖ (1 : Matrix (Ax n₀) (Ax n₀) ℂ)) *ᵥ v) ∧
      ∀ U W : Matrix (Idx m₁ m₂ m₃ × Ax n₀) (Fin q) ℂ,
        Pval il (2 * (b * 2 ^ n₀)) τ (kOf x y U W) = (Uᵀ * B * W).det := by
  classical
  set I : Matrix (Ax n₀) (Ax n₀) ℂ := 1
  set P := kc (n₀ := n₀) HL V₁
  set P' := kr (n₀ := n₀) PL'
  set Q := kc (n₀ := n₀) HR Z₁
  set Q' := kr (n₀ := n₀) PR'
  set L0 := L0m (n₀ := n₀) τ x
  set L1 := L1m il τ y
  set A₀ := V₁ᵀ * ctrS τ x * Z₁
  set A : Matrix (Fin r₀ × Ax n₀) (Fin r₀ × Ax n₀) ℂ := A₀ ⊗ₖ I
  set β := (HL ⊗ₖ I)ᵀ * L1 * (Z₁ ⊗ₖ I)
  set γ := (V₁ ⊗ₖ I)ᵀ * L1 * (HR ⊗ₖ I)
  set a := (V₁ ⊗ₖ I)ᵀ * L1 * (Z₁ ⊗ₖ I)
  have hA : IsUnit A.det := by
    rw [det_kronecker, det_one, one_pow, mul_one]; exact hV.pow _
  set t := A⁻¹ * γ
  have ht : A * t = γ := Matrix.mul_nonsing_inv_cancel_left _ _ hA
  -- the blocks
  have hrad : ∀ p : Idx m₁ m₂ m₃ → ℂ, ∀ u v : Idx m₁ m₂ m₃ → ℂ, u ᵥ* ctrS τ x = 0 → ctrS τ x *ᵥ v = 0 →
      u ⬝ᵥ (ctrS τ p *ᵥ v) = 0 := fun p u v hu hv =>
    QA.schur_a (ctrS τ x) (ctrS τ p) V₁ Z₁ hV (fun ε => by rw [ctrS_add_smul]; exact hmax _) hu hv
  have hLk : (HL ⊗ₖ I)ᵀ * (ctrS τ x ⊗ₖ I) = 0 := by
    rw [← kroneckerMap_transpose, transpose_one, ← mul_kronecker_mul, hL, zero_kronecker]
  have hRk : (ctrS τ x ⊗ₖ I) * (HR ⊗ₖ I) = 0 := by
    rw [← mul_kronecker_mul, hR, zero_kronecker]
  have h11 : (HL ⊗ₖ I)ᵀ * L1 * (HR ⊗ₖ I) = 0 := by
    simp only [L1, L1m, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_add, Matrix.add_mul]
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [kron_rad _ _ _ (hrad _) _ _ hLk hRk, kron_rad _ _ _ (hrad _) _ _ hLk hRk, add_zero]
  have f1 : Pᵀ * L0 * Q = fromBlocks 0 0 0 A := by
    simp only [P, Q, kc]
    rw [transpose_fromCols, fromRows_mul, fromRows_mul_fromCols]
    simp only [L0, L0m]
    rw [kron_one_sandwich, kron_one_sandwich, kron_one_sandwich, kron_one_sandwich, hL, Matrix.zero_mul,
      Matrix.zero_mul, Matrix.mul_assoc V₁ᵀ, hR, Matrix.mul_zero, zero_kronecker, zero_kronecker, zero_kronecker]
  have f2 : Pᵀ * L1 * Q = fromBlocks 0 β γ a := by
    simp only [P, Q, kc]
    rw [transpose_fromCols, fromRows_mul, fromRows_mul_fromCols, h11]
  have hLmat : ∀ U W : Matrix (Idx m₁ m₂ m₃ × Ax n₀) (Fin q) ℂ,
      (P.map C)ᵀ * Lmat il τ (kOf x y U W) * Q.map C = QA.Lbl β γ A a := by
    intro U W
    rw [Lmat_eq]
    have e1 : (fun t => kOf x y U W (Sum.inr (Sum.inl t))) = y := rfl
    rw [e1]
    have e2 : (P.map C)ᵀ * ((L0m τ (kOf x y U W (Sum.inl ()))).map C + (X : ℂ[X]) • (L1m il τ y).map C) * Q.map C =
        (Pᵀ * L0 * Q).map C + (X : ℂ[X]) • (Pᵀ * L1 * Q).map C := by
      rw [← transpose_map, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, ← Matrix.map_mul,
        ← Matrix.map_mul, ← Matrix.map_mul, ← Matrix.map_mul]
      rfl
    rw [e2, f1, f2]
    refine Matrix.ext fun i j => ?_
    rcases i with i | i <;> rcases j with j | j <;> simp [QA.Lbl]
  have hrk : (β * t).rank ≤ b * 2 ^ n₀ := by
    have e : β * t = Ghat il τ x y V₁ Z₁ HL HR := by
      simp only [t, A, β, γ, I, A₀, L1, Ghat, inv_kronecker, inv_one, Matrix.mul_assoc]
    rw [e, Ghat_blockDiagonal il τ x y V₁ Z₁ HL HR (Cab_antisymm il τ x y V₁ Z₁ hV hmax HL HR hL hR)]
    have := QA.rank_blockDiagonal_le _ hblk
    rwa [show Fintype.card (Ax n₀) = 2 ^ n₀ by simp] at this
  have hq' : q = Fintype.card (Fin r₀ × Ax n₀) + b * 2 ^ n₀ := by simp [hq]
  have hPP : P * P' = 1 := kc_kr HL V₁ PL' hPL
  have hP'P : P' * P = 1 := kr_kc HL V₁ PL' hPL'
  have hQQ : Q * Q' = 1 := kc_kr HR Z₁ PR' hPR
  have hQ'Q : Q' * Q = 1 := kr_kc HR Z₁ PR' hPR'
  set Ls := fromBlocks (-(β * t)) 0 0 A
  refine ⟨P'ᵀ * Ls * Q', ?_, ?_, ?_⟩
  · refine (rank_mul_le_left _ _).trans ((rank_mul_le_right _ _).trans ?_)
    refine (rank_fromBlocks_diag_le _ _).trans ?_
    rw [QA.rank_neg']
    omega
  · intro Y hY
    set w := P' *ᵥ Y
    have h1 : Lsᵀ *ᵥ w = 0 := by
      have : Qᵀ *ᵥ ((P'ᵀ * Ls * Q')ᵀ *ᵥ Y) = Lsᵀ *ᵥ w := by
        rw [transpose_mul, transpose_mul, transpose_transpose, mulVec_mulVec, mulVec_mulVec, ← Matrix.mul_assoc,
          ← Matrix.mul_assoc, ← transpose_mul, hQ'Q, transpose_one, Matrix.one_mul]
      rw [← this, hY, mulVec_zero]
    have h2 : (w ∘ Sum.inr) = 0 := by
      have e := congrFun h1
      have h3 : Aᵀ *ᵥ (w ∘ Sum.inr) = 0 := by
        funext j
        have := e (Sum.inr j)
        simpa [Ls, fromBlocks_transpose, fromBlocks_mulVec] using this
      have hAt : IsUnit Aᵀ.det := by rw [det_transpose]; exact hA
      calc (w ∘ Sum.inr) = (Aᵀ)⁻¹ *ᵥ (Aᵀ *ᵥ w ∘ Sum.inr) := by
            rw [mulVec_mulVec, nonsing_inv_mul _ hAt, one_mulVec]
        _ = 0 := by rw [h3, mulVec_zero]
    refine ⟨w ∘ Sum.inl, ?_⟩
    have h4 : Y = P *ᵥ w := by rw [mulVec_mulVec, hPP, one_mulVec]
    rw [h4]
    simp only [P, kc]
    rw [fromCols_mulVec, h2, mulVec_zero, add_zero]
  · intro U W
    have hU : U.map C = P.map C * (P' * U).map C := by
      rw [← Matrix.map_mul, ← Matrix.mul_assoc, hPP, Matrix.one_mul]
    have hW : W.map C = Q.map C * (Q' * W).map C := by
      rw [← Matrix.map_mul, ← Matrix.mul_assoc, hQQ, Matrix.one_mul]
    rw [Pval, (Umat_kOf x y U W).1, (Umat_kOf x y U W).2]
    have e3 : (U.map C)ᵀ * Lmat il τ (kOf x y U W) * W.map C =
        ((P' * U).map C)ᵀ * QA.Lbl β γ A a * (Q' * W).map C := by
      rw [← hLmat U W]
      conv_lhs => rw [hU, hW]
      rw [transpose_mul]
      simp only [Matrix.mul_assoc]
    rw [e3, QA.coeff_minor_eq hq' β γ A a t ht hrk]
    congr 1
    rw [transpose_mul]
    simp only [Matrix.mul_assoc]
    rfl

end Fuchs
