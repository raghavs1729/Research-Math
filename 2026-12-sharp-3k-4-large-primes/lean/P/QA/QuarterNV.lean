import P.QA.GammaBlocks
import P.QA.MaxRankPt

/-!
# QA/QuarterNV — input 2 of `QA.QuarterPInput` at a point of maximal rank

For the quarter form `sig T z = (z − 1)⁻¹ τ_z`: there is `z` with `Im z > 0` and a base input `x` such that
`ι_x (sig T z)` has an invertible `twoR T × twoR T` compression and every `ι_{x'} (sig T z)` has rank at most
`twoR T` (`maxRank_data`, from `Fuchs.exists_maxRank_point`). With radical columns and directions whose sign blocks
have rank `b`, `𝒫` with `q = (twoR T + b)ν` and `b_𝒫 = 2bν` does not vanish at `sig T z` (`quarter_pcov_ne_zero`).
What remains for input 2: data at one point whose sign blocks have rank `b = b_D` (`bDs T`); `maxRank_data` shows
the base-input part is attainable.
-/

open Matrix Circle

noncomputable section

namespace Fuchs

variable {m₁ m₂ m₃ n₀ : ℕ}

theorem ctrS_eq_contract (τ : Idx m₁ m₂ m₃ → Idx m₁ m₂ m₃ → Idx m₁ m₂ m₃ → ℂ) (x : Idx m₁ m₂ m₃ → ℂ) :
    ctrS τ x = contract τ x := rfl

theorem ctrS_smul (c : ℂ) (τ : Idx m₁ m₂ m₃ → Idx m₁ m₂ m₃ → Idx m₁ m₂ m₃ → ℂ) (x : Idx m₁ m₂ m₃ → ℂ) :
    ctrS (c • τ) x = c • ctrS τ x := by
  ext v w
  simp only [ctrS, Pi.smul_apply, smul_eq_mul, Matrix.smul_apply, Finset.mul_sum]
  exact Finset.sum_congr rfl fun u _ => by ring

/-- selection matrices on `Idx` -/
def selI {r : ℕ} (f : Fin r → Idx m₁ m₂ m₃) : Matrix (Idx m₁ m₂ m₃) (Fin r) ℂ :=
  fun i a => if i = f a then 1 else 0

theorem selI_conj {r : ℕ} (G : Matrix (Idx m₁ m₂ m₃) (Idx m₁ m₂ m₃) ℂ) (f g : Fin r → Idx m₁ m₂ m₃) :
    (selI f)ᵀ * G * selI g = G.submatrix f g := by
  ext a a'
  simp only [Matrix.mul_apply, transpose_apply, selI, ite_mul, one_mul, zero_mul, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, if_true, submatrix_apply]

/-- **the base input at a point of maximal rank** -/
theorem maxRank_data (T : Trio m₁ m₂ m₃) :
    ∃ z : ℂ, 0 < z.im ∧ ∃ (x : Idx m₁ m₂ m₃ → ℂ) (V₁ Z₁ : Matrix (Idx m₁ m₂ m₃) (Fin (twoR T)) ℂ),
      IsUnit (V₁ᵀ * ctrS (sig T z) x * Z₁).det ∧
      ∀ x' : Idx m₁ m₂ m₃ → ℂ, (ctrS (sig T z) x').rank ≤ twoR T := by
  obtain ⟨z, hz, x, hx, hmax⟩ := exists_maxRank_point T
  have hz1 : (z - 1)⁻¹ ≠ 0 := inv_ne_zero (sub_ne_zero.mpr fun h => by simp [h] at hz)
  have hrk : ∀ x', (ctrS (sig T z) x').rank = (contract (T.tauZ z) x').rank := by
    intro x'
    rw [sig, ctrS_smul, ctrS_eq_contract, rank_smul_ne_zero hz1]
  obtain ⟨f, g, hfg⟩ : ∃ f g : Fin (twoR T) → Idx m₁ m₂ m₃,
      ((ctrS (sig T z) x).submatrix f g).det ≠ 0 := by
    have := Matrix.exists_submatrix_det_ne_zero (ctrS (sig T z) x)
    rw [hrk, hx] at this
    exact this
  refine ⟨z, hz, x, selI f, selI g, ?_, fun x' => (hrk x').le.trans (hmax x')⟩
  rw [selI_conj]
  exact isUnit_iff_ne_zero.mpr hfg

theorem rank_sig_le_twoR (T : Trio m₁ m₂ m₃) {z : ℂ} (hz : 0 < z.im) (x' : Idx m₁ m₂ m₃ → ℂ) :
    (ctrS (sig T z) x').rank ≤ twoR T := by
  have hz0 : z ≠ 0 := fun h => by simp [h] at hz
  have hz1 : (z - 1)⁻¹ ≠ 0 := inv_ne_zero (sub_ne_zero.mpr fun h => by simp [h] at hz)
  rw [sig, ctrS_smul, ctrS_eq_contract, rank_smul_ne_zero hz1]
  exact rank_contract_le_twoR T hz0 x'

/-- **input 2 from data at one point**: a base input with an invertible `twoR T` compression, radical columns, and
directions whose sign blocks have rank `b` (in the source: generic `z`, `x`, directions, and `b = b_D`) -/
theorem quarter_pcov_ne_zero (T : Trio m₁ m₂ m₃) (il : Fin n₀ → Fin 3) {b h : ℕ}
    (hdata : ∃ z : ℂ, 0 < z.im ∧ ∃ (x : Idx m₁ m₂ m₃ → ℂ) (V₁ Z₁ : Matrix (Idx m₁ m₂ m₃) (Fin (twoR T)) ℂ)
      (HL HR : Matrix (Idx m₁ m₂ m₃) (Fin h) ℂ) (y : Fin n₀ × Fin 2 → Idx m₁ m₂ m₃ → ℂ),
      IsUnit (V₁ᵀ * ctrS (sig T z) x * Z₁).det ∧ HLᵀ * ctrS (sig T z) x = 0 ∧ ctrS (sig T z) x * HR = 0 ∧
        ∀ e, (Gsign il (sig T z) x y V₁ Z₁ HL HR e).rank = b) :
    ∃ z : ℂ, 0 < z.im ∧ ∃ k,
      Ev (Pcov m₁ m₂ m₃ il (twoR T * 2 ^ n₀ + b * 2 ^ n₀) (2 * (b * 2 ^ n₀))) (sig T z) k ≠ 0 := by
  obtain ⟨z, hz, x, V₁, Z₁, HL, HR, y, hV, hL, hR, hblk⟩ := hdata
  exact ⟨z, hz, pcov_ne_zero_of_ranks il (sig T z) x y V₁ Z₁ hV (rank_sig_le_twoR T hz) HL HR hL hR hblk⟩

end Fuchs
