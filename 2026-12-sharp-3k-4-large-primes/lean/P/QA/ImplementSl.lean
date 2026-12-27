import P.QA.TraceForm
import P.QA.Implement

/-!
# QA/ImplementSl — `φ_j` is implemented by a unitary map, for automorphisms of `sl(m, ℂ)`
(w3-mono.tex, proof of `thm:w3-blocks`, l.270–292)

**Statement** (`implement_sl`). Let `φ` be a Lie algebra automorphism of `sl(m, ℂ)` with `φ(X*) = φ(X)*` and
`φ(R_w X R_w⁻¹) = R_{w'} φ(X) R_{w'}⁻¹` (`R_w = 1 + (i − 1) w w*`, `w, w'` unit vectors). Then there is a unitary
`T` with `T w = w'` and `φ(X) = T X T*` for all `X`. (Combines `QA.trace_mul_sl_equiv` and `QA.implement`.)
-/

open Matrix Complex

namespace QA

variable {m : ℕ}

attribute [local instance 100] LieRing.ofAssociativeRing

local notation "Mat" => Matrix (Fin m) (Fin m) ℂ
local notation "slm" => LieAlgebra.SpecialLinear.sl (Fin m) ℂ

theorem Rfi_mul_Rf {w : Fin m → ℂ} (hw : star w ⬝ᵥ w = 1) : Rfi w * Rf w = 1 := by
  have hP : outer w w * outer w w = outer w w := by rw [outer_mul_outer, hw, one_smul]
  rw [Rfi, Rf, Matrix.add_mul, Matrix.one_mul, Matrix.mul_add, Matrix.mul_one, Matrix.smul_mul,
    Matrix.mul_smul, hP, smul_smul]
  have : (-I - 1) * (I - 1) = (2 : ℂ) := by ring_nf; rw [I_sq]; ring
  rw [this]
  have e : (1 : Mat) + (I - 1) • outer w w + ((-I - 1) • outer w w + (2 : ℂ) • outer w w) =
      1 + ((I - 1) + (-I - 1) + 2) • outer w w := by
    rw [add_smul, add_smul]; abel
  rw [e, show (I - 1) + (-I - 1) + 2 = (0 : ℂ) by ring, zero_smul, add_zero]

theorem conjTranspose_mem_sl {X : Mat} (hX : X ∈ slm) : Xᴴ ∈ slm := by
  rw [mem_sl_iff] at hX ⊢; rw [trace_conjTranspose, hX, star_zero]

theorem conj_mem_sl {w : Fin m → ℂ} (hw : star w ⬝ᵥ w = 1) {X : Mat} (hX : X ∈ slm) :
    Rf w * X * Rfi w ∈ slm := by
  rw [mem_sl_iff] at hX ⊢
  rw [trace_mul_cycle, Rfi_mul_Rf hw, Matrix.one_mul, hX]

/-- **`φ_j` is implemented by a unitary map** -/
theorem implement_sl (hm : 0 < m) (φ : slm ≃ₗ⁅ℂ⁆ slm) {w w' : Fin m → ℂ} (hw : star w ⬝ᵥ w = 1)
    (hw' : star w' ⬝ᵥ w' = 1)
    (hstar : ∀ X : slm, (φ ⟨(X : Mat)ᴴ, conjTranspose_mem_sl X.2⟩ : Mat) = (φ X : Mat)ᴴ)
    (hR : ∀ X : slm, (φ ⟨Rf w * X * Rfi w, conj_mem_sl hw X.2⟩ : Mat) = Rf w' * φ X * Rfi w') :
    ∃ T : Mat, Tᴴ * T = 1 ∧ T *ᵥ w = w' ∧ ∀ X : slm, (φ X : Mat) = T * X * Tᴴ := by
  set f : slm →ₗ[ℂ] slm := (φ : slm →ₗ⁅ℂ⁆ slm).toLinearMap
  have hf : ∀ X, f X = φ X := fun X => rfl
  have hext : ∀ {X : Mat} (hX : X.trace = 0), extL hm f X = φ ⟨X, mem_sl_iff.mpr hX⟩ := fun {X} hX =>
    extL_of_mem hm f ⟨X, mem_sl_iff.mpr hX⟩
  obtain ⟨T, hTT, hTw, hT⟩ := implement hw hw' (extL hm f)
    (fun X Y hX hY => by
      have hXY : (X * Y - Y * X).trace = 0 := by rw [trace_sub, trace_mul_comm, sub_self]
      rw [hext hX, hext hY, hext hXY]
      have : (⟨X * Y - Y * X, mem_sl_iff.mpr hXY⟩ : slm) =
          ⁅(⟨X, mem_sl_iff.mpr hX⟩ : slm), ⟨Y, mem_sl_iff.mpr hY⟩⁆ := Subtype.ext rfl
      rw [this, LieEquiv.map_lie, LieAlgebra.SpecialLinear.sl_bracket])
    (fun X hX => by
      have hXH : Xᴴ.trace = 0 := by rw [trace_conjTranspose, hX, star_zero]
      rw [hext hX, hext hXH]
      exact hstar ⟨X, mem_sl_iff.mpr hX⟩)
    (fun X hX => by
      have hc : (Rf w * X * Rfi w).trace = 0 := mem_sl_iff.mp (conj_mem_sl hw (mem_sl_iff.mpr hX))
      rw [hext hX, hext hc]
      exact hR ⟨X, mem_sl_iff.mpr hX⟩)
    (fun X Y hX hY => by
      rw [hext hX, hext hY]
      exact trace_mul_sl_equiv hm φ ⟨X, mem_sl_iff.mpr hX⟩ ⟨Y, mem_sl_iff.mpr hY⟩)
  refine ⟨T, hTT, hTw, fun X => ?_⟩
  have := hT X (mem_sl_iff.mp X.2)
  rw [hext (mem_sl_iff.mp X.2)] at this
  exact this

end QA
