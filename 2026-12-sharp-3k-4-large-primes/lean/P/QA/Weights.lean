import P.QA.Implement
import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# QA/Weights — the invariance step of `lem:w3-weights` (w3-second.tex l.349–380)

* `hθ m θ w = e^{−iθ}(1 + (e^{imθ} − 1) w w*)`: for a unit vector `w` it lies in `SU(m)` (`hθ_mem`) and acts by
  `e^{i(m−1)θ}` on `w` and by `e^{−iθ}` on `w^⊥` (`hθ_w`, `hθ_perp`) — the source's `e^{iθZ}`, `Z = m w w* − I`.
* `int_eq_zero_of_exp`: if `e^{iθk} = 1` for all real `θ` then `k = 0`; so a nonzero component multiplied by
  `e^{iθ(m n − |B| q)}` and invariant for all `θ` has `m n = |B| q` (`weight_eq`).
-/

open Matrix Complex

namespace QA

variable {m : ℕ}

local notation "Mat" => Matrix (Fin m) (Fin m) ℂ

/-- `e^{−iθ}(1 + (e^{imθ} − 1) w w*)` -/
noncomputable def hθ (m : ℕ) (θ : ℝ) (w : Fin m → ℂ) : Matrix (Fin m) (Fin m) ℂ :=
  exp (-(θ * I)) • (1 + (exp (m * θ * I) - 1) • outer w w)

theorem exp_conj_mul (x : ℝ) : star (exp (x * I)) * exp (x * I) = 1 := by
  rw [Complex.star_def, ← exp_conj, map_mul, conj_ofReal, conj_I, ← exp_add]; simp

theorem hθ_unitary {w : Fin m → ℂ} (hw : star w ⬝ᵥ w = 1) (θ : ℝ) : (hθ m θ w)ᴴ * hθ m θ w = 1 := by
  have hP : outer w w * outer w w = outer w w := by rw [outer_mul_outer, hw, one_smul]
  have ha : (exp (m * θ * I) - 1) + (star (exp (m * θ * I) - 1) +
      star (exp (m * θ * I) - 1) * (exp (m * θ * I) - 1)) = 0 := by
    have h := exp_conj_mul (m * θ)
    simp only [star_sub, star_one]
    push_cast at h ⊢
    linear_combination h
  have h1 : star (exp (-(θ * I))) * exp (-(θ * I)) = 1 := by
    have := exp_conj_mul (-θ); push_cast at this; simpa [neg_mul] using this
  rw [hθ, conjTranspose_smul, conjTranspose_add, conjTranspose_one, conjTranspose_smul, conjTranspose_outer,
    Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.add_mul, Matrix.one_mul, Matrix.mul_add, Matrix.mul_one]
  simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, hP]
  rw [h1, one_smul, add_assoc, ← add_smul, ← add_smul, mul_comm (cexp (↑m * ↑θ * I) - 1), ha, zero_smul,
    add_zero]

theorem det_hθ {w : Fin m → ℂ} (hw : star w ⬝ᵥ w = 1) (θ : ℝ) : (hθ m θ w).det = 1 := by
  have e : (exp (m * θ * I) - 1) • vecMulVec w (star w) = vecMulVec ((exp (m * θ * I) - 1) • w) (star w) := by
    ext i j; simp [vecMulVec_apply, mul_assoc]
  rw [hθ, det_smul, Fintype.card_fin, outer, e, vecMulVec_eq (Fin 1), det_one_add_replicateCol_mul_replicateRow,
    dotProduct_smul, hw, smul_eq_mul, mul_one, add_sub_cancel, ← exp_nat_mul, ← exp_add]
  rw [show (m : ℂ) * -(θ * I) + m * θ * I = 0 by ring, exp_zero]

theorem hθ_mem {w : Fin m → ℂ} (hw : star w ⬝ᵥ w = 1) (θ : ℝ) :
    hθ m θ w ∈ Matrix.specialUnitaryGroup (Fin m) ℂ := by
  rw [Matrix.mem_specialUnitaryGroup_iff, Matrix.mem_unitaryGroup_iff', star_eq_conjTranspose]
  exact ⟨hθ_unitary hw θ, det_hθ hw θ⟩

theorem hθ_w {w : Fin m → ℂ} (hw : star w ⬝ᵥ w = 1) (θ : ℝ) :
    hθ m θ w *ᵥ w = exp (((m : ℝ) - 1) * θ * I) • w := by
  rw [hθ, smul_mulVec, add_mulVec, one_mulVec, smul_mulVec, outer_mulVec, hw, one_smul]
  rw [show w + (exp (m * θ * I) - 1) • w = exp (m * θ * I) • w by rw [sub_smul, one_smul]; abel, smul_smul,
    ← exp_add]
  congr 2
  push_cast; ring

theorem hθ_perp {w u : Fin m → ℂ} (hu : star w ⬝ᵥ u = 0) (θ : ℝ) :
    hθ m θ w *ᵥ u = exp (-(θ * I)) • u := by
  rw [hθ, smul_mulVec, add_mulVec, one_mulVec, smul_mulVec, outer_mulVec, hu, zero_smul, smul_zero, add_zero]

/-- an integer `k` with `e^{iθk} = 1` for all real `θ` is `0` -/
theorem int_eq_zero_of_exp {k : ℤ} (h : ∀ θ : ℝ, exp (θ * k * I) = 1) : k = 0 := by
  by_contra hk
  have hk' : (k : ℝ) ≠ 0 := by exact_mod_cast hk
  have := h (Real.pi / k)
  rw [show ((Real.pi / k : ℝ) : ℂ) * k * I = Real.pi * I by
    push_cast; field_simp, exp_pi_mul_I] at this
  norm_num at this

/-- **the weight equation**: a nonzero component multiplied by `e^{iθ(m n − |B| q)}` under `ρ(g_θ)` and invariant
for all `θ` satisfies `m n = |B| q` -/
theorem weight_eq {M n B q : ℤ} {c : ℂ} (hc : c ≠ 0)
    (h : ∀ θ : ℝ, exp (θ * (M * n - B * q : ℤ) * I) * c = c) : M * n = B * q := by
  have h' : ∀ θ : ℝ, exp (θ * (M * n - B * q : ℤ) * I) = 1 := fun θ => by
    have := h θ
    rwa [mul_eq_right₀ hc] at this
  have := int_eq_zero_of_exp h'
  omega

/-- **slots per list** (l.358–362): if `c^N = c^q` for all nonzero scalars `c` (the action of `(c, 1, 1)`), then
`N = q` -/
theorem slots_eq {N q : ℕ} (h : ∀ c : ℂ, c ≠ 0 → c ^ N = c ^ q) : N = q := by
  have h2 := h 2 two_ne_zero
  have : (2 : ℕ) ^ N = 2 ^ q := by exact_mod_cast h2
  exact Nat.pow_right_injective (le_refl 2) this

end QA
