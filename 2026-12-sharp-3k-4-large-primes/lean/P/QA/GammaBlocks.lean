import P.QA.GammaSigns
import Mathlib.Data.Matrix.Block
import P.Linalg.Minors

/-!
# QA/GammaBlocks — nonvanishing of `𝒫` from the sign blocks of `Γ` (`lem:leadminor` with `eq:Gammasigns`)

`Γ̂ = Σ_j C_j ⊗ D_j` (`Ghat_eq`) with `D_j` diagonal, entry `+1` at `e` if `e j = 0` and `−1` otherwise, so `Γ̂` is block
diagonal over the sign patterns `e ∈ Ax n₀ = {0,1}^{n₀}`, with block `Γ_e = Σ_j ±C_j` (`Ghat_blockDiagonal`). If every
block has a nonsingular `b × b` compression, then so does `Γ̂` (size `b ν`), and `𝒫` with `q = (r₀ + b)ν`, `b_𝒫 = 2bν`
does not vanish (`pcov_ne_zero_of_signs`). In the source, `r₀ = 2r` and `b = b_D` (every sign pattern attains the
largest rank for generic directions, as `ε_j B'_{M,M'} = B'_{ε_j M, M'}`).
-/

open Matrix Polynomial Circle

noncomputable section

namespace Fuchs

variable {m₁ m₂ m₃ n₀ : ℕ}

open scoped Kronecker

theorem Dj_apply (j : Fin n₀) (e e' : Ax n₀) :
    (Dj j : Matrix (Ax n₀) (Ax n₀) ℂ) e e' = if e = e' then (if e j = 0 then 1 else -1) else 0 := by
  simp only [Dj, Ej, Matrix.sub_apply]
  have h2 : ∀ t : Fin 2, t = 0 ∨ t = 1 := fun t => by fin_cases t <;> simp
  rcases h2 (e j) with h | h
  · have : Function.update e j 0 = e := by rw [← h, Function.update_eq_self]
    simp [h, this, eq_comm]
  · have : Function.update e j 1 = e := by rw [← h, Function.update_eq_self]
    simp [h, this, eq_comm]
    split_ifs <;> simp

/-- the sign block `Γ_e` -/
def Gsign {r₀ h : ℕ} (il : Fin n₀ → Fin 3) (τ : Idx m₁ m₂ m₃ → Idx m₁ m₂ m₃ → Idx m₁ m₂ m₃ → ℂ)
    (x : Idx m₁ m₂ m₃ → ℂ) (y : Fin n₀ × Fin 2 → Idx m₁ m₂ m₃ → ℂ) (V₁ Z₁ : Matrix (Idx m₁ m₂ m₃) (Fin r₀) ℂ)
    (HL HR : Matrix (Idx m₁ m₂ m₃) (Fin h) ℂ) (e : Ax n₀) : Matrix (Fin h) (Fin h) ℂ :=
  ∑ j, (if e j = 0 then (1 : ℂ) else -1) • Cab il τ x y V₁ Z₁ HL HR (j, 0) (j, 1)

theorem Ghat_blockDiagonal {r₀ h : ℕ} (il : Fin n₀ → Fin 3) (τ : Idx m₁ m₂ m₃ → Idx m₁ m₂ m₃ → Idx m₁ m₂ m₃ → ℂ)
    (x : Idx m₁ m₂ m₃ → ℂ) (y : Fin n₀ × Fin 2 → Idx m₁ m₂ m₃ → ℂ) (V₁ Z₁ : Matrix (Idx m₁ m₂ m₃) (Fin r₀) ℂ)
    (HL HR : Matrix (Idx m₁ m₂ m₃) (Fin h) ℂ)
    (hanti : ∀ α β, Cab il τ x y V₁ Z₁ HL HR α β = -Cab il τ x y V₁ Z₁ HL HR β α) :
    Ghat il τ x y V₁ Z₁ HL HR = blockDiagonal (Gsign il τ x y V₁ Z₁ HL HR) := by
  rw [Ghat_eq il τ x y V₁ Z₁ HL HR hanti]
  ext ⟨i, e⟩ ⟨l, e'⟩
  simp only [Matrix.sum_apply, kroneckerMap_apply, Dj_apply, blockDiagonal_apply, Gsign]
  split_ifs with he
  · subst he
    simp [Matrix.sum_apply, Matrix.smul_apply, mul_comm]
  · simp

/-- **nonvanishing of `𝒫` from the sign blocks** -/
theorem pcov_ne_zero_of_signs {r₀ h b : ℕ} (il : Fin n₀ → Fin 3)
    (τ : Idx m₁ m₂ m₃ → Idx m₁ m₂ m₃ → Idx m₁ m₂ m₃ → ℂ) (x : Idx m₁ m₂ m₃ → ℂ)
    (y : Fin n₀ × Fin 2 → Idx m₁ m₂ m₃ → ℂ)
    (V₁ Z₁ : Matrix (Idx m₁ m₂ m₃) (Fin r₀) ℂ) (hV : IsUnit (V₁ᵀ * ctrS τ x * Z₁).det)
    (hmax : ∀ x' : Idx m₁ m₂ m₃ → ℂ, (ctrS τ x').rank ≤ r₀)
    (HL HR : Matrix (Idx m₁ m₂ m₃) (Fin h) ℂ) (hL : HLᵀ * ctrS τ x = 0) (hR : ctrS τ x * HR = 0)
    (Se Te : Ax n₀ → Matrix (Fin h) (Fin b) ℂ)
    (hblk : ∀ e, IsUnit ((Se e)ᵀ * Gsign il τ x y V₁ Z₁ HL HR e * Te e).det) :
    ∃ k, Ev (Pcov m₁ m₂ m₃ il (r₀ * 2 ^ n₀ + b * 2 ^ n₀) (2 * (b * 2 ^ n₀))) τ k ≠ 0 := by
  have hanti := Cab_antisymm il τ x y V₁ Z₁ hV hmax HL HR hL hR
  set e : Fin (b * 2 ^ n₀) ≃ Fin b × Ax n₀ :=
    (Fintype.equivFinOfCardEq (by simp [Fintype.card_prod, Fintype.card_fun])).symm
  set S := (blockDiagonal Se).submatrix id e
  set T := (blockDiagonal Te).submatrix id e
  refine pcov_ne_zero_of_Ghat il τ x y V₁ Z₁ hV hmax HL HR hL hR S T ?_
  have hblock : Sᵀ * Ghat il τ x y V₁ Z₁ HL HR * T =
      (blockDiagonal fun e => (Se e)ᵀ * Gsign il τ x y V₁ Z₁ HL HR e * Te e).submatrix e e := by
    rw [Ghat_blockDiagonal il τ x y V₁ Z₁ HL HR hanti]
    have hsub : ∀ (P : Matrix (Fin b × Ax n₀) (Fin h × Ax n₀) ℂ) (Q : Matrix (Fin h × Ax n₀) (Fin h × Ax n₀) ℂ)
        (R : Matrix (Fin h × Ax n₀) (Fin b × Ax n₀) ℂ), P.submatrix e id * Q * R.submatrix id e =
          (P * Q * R).submatrix e e := by
      intro P Q R; ext i j; simp [Matrix.mul_apply]
    simp only [S, T, transpose_submatrix]
    rw [hsub, blockDiagonal_transpose, ← blockDiagonal_mul, ← blockDiagonal_mul]
  rw [hblock, det_submatrix_equiv_self, det_blockDiagonal]
  exact isUnit_iff_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr fun i _ => (hblk i).ne_zero)

/-- the selection matrix of a family of indices -/
def selM {h b : ℕ} (r : Fin b → Fin h) : Matrix (Fin h) (Fin b) ℂ := fun i a => if i = r a then 1 else 0

theorem selM_conj {h b : ℕ} (G : Matrix (Fin h) (Fin h) ℂ) (r c : Fin b → Fin h) :
    (selM r)ᵀ * G * selM c = G.submatrix r c := by
  ext a a'
  simp only [Matrix.mul_apply, transpose_apply, selM, ite_mul, one_mul, zero_mul, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, if_true, submatrix_apply]

/-- **nonvanishing of `𝒫` from the ranks of the sign blocks** -/
theorem pcov_ne_zero_of_ranks {r₀ h b : ℕ} (il : Fin n₀ → Fin 3)
    (τ : Idx m₁ m₂ m₃ → Idx m₁ m₂ m₃ → Idx m₁ m₂ m₃ → ℂ) (x : Idx m₁ m₂ m₃ → ℂ)
    (y : Fin n₀ × Fin 2 → Idx m₁ m₂ m₃ → ℂ)
    (V₁ Z₁ : Matrix (Idx m₁ m₂ m₃) (Fin r₀) ℂ) (hV : IsUnit (V₁ᵀ * ctrS τ x * Z₁).det)
    (hmax : ∀ x' : Idx m₁ m₂ m₃ → ℂ, (ctrS τ x').rank ≤ r₀)
    (HL HR : Matrix (Idx m₁ m₂ m₃) (Fin h) ℂ) (hL : HLᵀ * ctrS τ x = 0) (hR : ctrS τ x * HR = 0)
    (hblk : ∀ e, (Gsign il τ x y V₁ Z₁ HL HR e).rank = b) :
    ∃ k, Ev (Pcov m₁ m₂ m₃ il (r₀ * 2 ^ n₀ + b * 2 ^ n₀) (2 * (b * 2 ^ n₀))) τ k ≠ 0 := by
  have hmin : ∀ e, ∃ r c : Fin b → Fin h, ((Gsign il τ x y V₁ Z₁ HL HR e).submatrix r c).det ≠ 0 := by
    intro e
    have := Matrix.exists_submatrix_det_ne_zero (Gsign il τ x y V₁ Z₁ HL HR e)
    rw [hblk e] at this
    exact this
  choose r c hrc using hmin
  refine pcov_ne_zero_of_signs il τ x y V₁ Z₁ hV hmax HL HR hL hR (fun e => selM (r e)) (fun e => selM (c e))
    fun e => ?_
  rw [selM_conj]
  exact isUnit_iff_ne_zero.mpr (hrc e)

end Fuchs
