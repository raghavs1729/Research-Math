import P.QA.SuLie
import P.QA.ImplementSl
import Mathlib.Tactic.Module

/-!
# QA/Complexify — from a real automorphism of `su(m)` to a unitary (w3-mono.tex, proof of `thm:w3-blocks`,
l.270–292)

**Statement** (`su_equiv_implement`). A real Lie algebra automorphism `φ` of `su(m)` that intertwines `Ad R_w` and
`Ad R_{w'}` (`R_w = 1 + (i − 1) w w*`, `w, w'` unit vectors) is `X ↦ T X T*` for a unitary `T` with `T w = w'`.

As in the source: extend `φ` complex linearly to `sl(m, ℂ) = su(m) ⊕ i su(m)`; the extension is an automorphism
commuting with `*`, and `QA.implement_sl` applies.
-/

open Matrix Complex

namespace QA

variable {m : ℕ}

local notation "Mat" => Matrix (Fin m) (Fin m) ℂ

/-- the two `su(m)` parts of a matrix: `X = reP X + i imP X` -/
noncomputable def reP (X : Mat) : Mat := (1 / 2 : ℂ) • (X - Xᴴ)
noncomputable def imP (X : Mat) : Mat := (-I / 2) • (X + Xᴴ)

theorem re_add_im (X : Mat) : reP X + I • imP X = X := by
  simp only [reP, imP, smul_smul]
  rw [show I * (-I / 2) = (1 / 2 : ℂ) by rw [mul_div_assoc', mul_neg, I_mul_I, neg_neg]]
  rw [← smul_add, sub_add_add_cancel, ← two_smul ℂ X, smul_smul]; norm_num

theorem star_half : star (1 / 2 : ℂ) = 1 / 2 := by simp

theorem star_negI_half : star (-I / 2 : ℂ) = -(-I / 2) := by simp [Complex.conj_I, neg_div]

theorem reP_mem {X : Mat} (hX : X.trace = 0) : reP X ∈ suSet m := by
  have htrH : Xᴴ.trace = 0 := by rw [trace_conjTranspose, hX, star_zero]
  refine ⟨?_, ?_⟩
  · simp only [reP, conjTranspose_smul, conjTranspose_sub, conjTranspose_conjTranspose]
    rw [star_half, ← smul_neg, neg_sub]
  · simp [reP, trace_smul, trace_sub, hX, htrH]

theorem imP_mem {X : Mat} (hX : X.trace = 0) : imP X ∈ suSet m := by
  have htrH : Xᴴ.trace = 0 := by rw [trace_conjTranspose, hX, star_zero]
  refine ⟨?_, ?_⟩
  · simp only [imP, conjTranspose_smul, conjTranspose_add, conjTranspose_conjTranspose]
    rw [star_negI_half, neg_smul, add_comm]
  · simp [imP, trace_smul, trace_add, hX, htrH]

theorem reP_of {A B : Mat} (hA : A ∈ suSet m) (hB : B ∈ suSet m) : reP (A + I • B) = A := by
  rw [reP, conjTranspose_add, conjTranspose_smul, hA.1, hB.1, Complex.star_def, conj_I]
  module

theorem imP_of {A B : Mat} (hA : A ∈ suSet m) (hB : B ∈ suSet m) : imP (A + I • B) = B := by
  rw [imP, conjTranspose_add, conjTranspose_smul, hA.1, hB.1, Complex.star_def, conj_I]
  have : A + I • B + (-A + -I • -B) = (2 * I) • B := by module
  rw [this, smul_smul]
  rw [show -I / 2 * (2 * I) = (1 : ℂ) by ring_nf; rw [I_sq]; ring, one_smul]

theorem trace_of_su {A B : Mat} (hA : A ∈ suSet m) (hB : B ∈ suSet m) : (A + I • B).trace = 0 := by
  rw [trace_add, trace_smul, hA.2, hB.2, smul_zero, add_zero]

theorem reP_add (X Y : Mat) : reP (X + Y) = reP X + reP Y := by
  simp only [reP, conjTranspose_add]; module

theorem imP_add (X Y : Mat) : imP (X + Y) = imP X + imP Y := by
  simp only [imP, conjTranspose_add]; module

theorem reP_conjTranspose (X : Mat) : reP Xᴴ = -reP X := by
  simp only [reP, conjTranspose_conjTranspose]; module

theorem imP_conjTranspose (X : Mat) : imP Xᴴ = imP X := by
  simp only [imP, conjTranspose_conjTranspose]; module

/-- `(a + i b)(c + i d) − (c + i d)(a + i b)` -/
theorem bracket_expand (a b c d : Mat) :
    (a + I • b) * (c + I • d) - (c + I • d) * (a + I • b) =
      ((a * c - c * a) - (b * d - d * b)) + I • ((a * d - d * a) + (b * c - c * b)) := by
  simp only [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul]
  match_scalars <;> ring_nf <;> simp only [I_sq] <;> ring

/-- `c (a + i b) = (Re c · a − Im c · b) + i (Im c · a + Re c · b)` -/
theorem smul_expand (c : ℂ) (a b : Mat) :
    c • (a + I • b) = (((c.re : ℂ) • a - (c.im : ℂ) • b) + I • ((c.im : ℂ) • a + (c.re : ℂ) • b)) := by
  conv_lhs => rw [← Complex.re_add_im c]
  match_scalars <;> ring_nf <;> simp only [I_sq] <;> ring

attribute [local instance 100] LieRing.ofAssociativeRing

section psi

variable (φ : suLie m ≃ₗ⁅ℝ⁆ suLie m)

/-- `φ` as a function of matrices (zero off `su(m)`) -/
noncomputable def Psi (A : Mat) : Mat := by
  classical exact if h : A ∈ suSet m then (φ ⟨A, h⟩ : Mat) else 0

variable {φ}

theorem Psi_of {A : Mat} (h : A ∈ suSet m) : Psi φ A = φ ⟨A, h⟩ := by
  classical
  unfold Psi; rw [dif_pos h]

theorem Psi_mem {A : Mat} (h : A ∈ suSet m) : Psi φ A ∈ suSet m := by rw [Psi_of h]; exact (φ _).2

theorem Psi_add {A B : Mat} (hA : A ∈ suSet m) (hB : B ∈ suSet m) : Psi φ (A + B) = Psi φ A + Psi φ B := by
  have hAB : A + B ∈ suSet m := (suSub m).add_mem hA hB
  rw [Psi_of hAB, Psi_of hA, Psi_of hB]
  have : (⟨A + B, hAB⟩ : suLie m) = ⟨A, hA⟩ + ⟨B, hB⟩ := rfl
  rw [this, map_add]; rfl

theorem Psi_smul (r : ℝ) {A : Mat} (hA : A ∈ suSet m) : Psi φ ((r : ℂ) • A) = (r : ℂ) • Psi φ A := by
  have hrA : (r : ℂ) • A ∈ suSet m := by rw [← real_smul_eq]; exact (suSub m).smul_mem r hA
  rw [Psi_of hrA, Psi_of hA]
  have : (⟨(r : ℂ) • A, hrA⟩ : suLie m) = r • ⟨A, hA⟩ := Subtype.ext (real_smul_eq r A).symm
  rw [this, map_smul]
  exact real_smul_eq r _

theorem Psi_neg {A : Mat} (hA : A ∈ suSet m) : Psi φ (-A) = -Psi φ A := by
  have := Psi_smul (φ := φ) (-1) hA
  simpa using this

theorem Psi_sub {A B : Mat} (hA : A ∈ suSet m) (hB : B ∈ suSet m) : Psi φ (A - B) = Psi φ A - Psi φ B := by
  have hB' : -B ∈ suSet m := (suSub m).neg_mem hB
  rw [sub_eq_add_neg, Psi_add hA hB', Psi_neg hB, ← sub_eq_add_neg]

theorem Psi_lie {A B : Mat} (hA : A ∈ suSet m) (hB : B ∈ suSet m) :
    Psi φ (A * B - B * A) = Psi φ A * Psi φ B - Psi φ B * Psi φ A := by
  have hAB := bracket_mem_su hA hB
  rw [Psi_of hAB, Psi_of hA, Psi_of hB]
  have : (⟨A * B - B * A, hAB⟩ : suLie m) = ⁅(⟨A, hA⟩ : suLie m), ⟨B, hB⟩⁆ := by
    apply Subtype.ext; rw [LieSubalgebra.coe_bracket, Ring.lie_def]
  rw [this, LieEquiv.map_lie, LieSubalgebra.coe_bracket, Ring.lie_def]

theorem Psi_symm {A : Mat} (hA : A ∈ suSet m) : Psi φ.symm (Psi φ A) = A := by
  rw [Psi_of (φ := φ.symm) (Psi_mem hA)]
  have : (⟨Psi φ A, Psi_mem hA⟩ : suLie m) = φ ⟨A, hA⟩ := Subtype.ext (Psi_of hA)
  rw [this, LieEquiv.symm_apply_apply]

theorem Psi_zero : Psi φ (0 : Mat) = 0 := by
  have := Psi_smul (φ := φ) 0 ((suSub m).zero_mem : (0 : Mat) ∈ suSet m)
  simpa using this

/-- the complex-linear extension `X ↦ φ(Re X) + i φ(Im X)` -/
noncomputable def fC (φ : suLie m ≃ₗ⁅ℝ⁆ suLie m) (X : Mat) : Mat := Psi φ (reP X) + I • Psi φ (imP X)

theorem fC_tr {X : Mat} (hX : X.trace = 0) : (fC φ X).trace = 0 :=
  trace_of_su (Psi_mem (reP_mem hX)) (Psi_mem (imP_mem hX))

theorem fC_add {X Y : Mat} (hX : X.trace = 0) (hY : Y.trace = 0) : fC φ (X + Y) = fC φ X + fC φ Y := by
  simp only [fC, reP_add, imP_add, Psi_add (reP_mem hX) (reP_mem hY), Psi_add (imP_mem hX) (imP_mem hY),
    smul_add]
  abel

theorem rsmul_mem {r : ℝ} {A : Mat} (hA : A ∈ suSet m) : (r : ℂ) • A ∈ suSet m := by
  rw [← real_smul_eq]; exact (suSub m).smul_mem r hA

theorem fC_smul (c : ℂ) {X : Mat} (hX : X.trace = 0) : fC φ (c • X) = c • fC φ X := by
  have hR := reP_mem hX
  have hJ := imP_mem hX
  have h1 : (c.re : ℂ) • reP X - (c.im : ℂ) • imP X ∈ suSet m := (suSub m).sub_mem (rsmul_mem hR) (rsmul_mem hJ)
  have h2 : (c.im : ℂ) • reP X + (c.re : ℂ) • imP X ∈ suSet m := (suSub m).add_mem (rsmul_mem hR) (rsmul_mem hJ)
  have e : c • X = ((c.re : ℂ) • reP X - (c.im : ℂ) • imP X) + I • ((c.im : ℂ) • reP X + (c.re : ℂ) • imP X) := by
    conv_lhs => rw [← re_add_im X]
    exact smul_expand c _ _
  rw [fC, e, reP_of h1 h2, imP_of h1 h2, Psi_sub (rsmul_mem hR) (rsmul_mem hJ), Psi_add (rsmul_mem hR) (rsmul_mem hJ),
    Psi_smul _ hR, Psi_smul _ hJ, Psi_smul _ hR, Psi_smul _ hJ, fC, smul_expand]

theorem fC_lie {X Y : Mat} (hX : X.trace = 0) (hY : Y.trace = 0) :
    fC φ (X * Y - Y * X) = fC φ X * fC φ Y - fC φ Y * fC φ X := by
  have hR := reP_mem hX
  have hJ := imP_mem hX
  have hR' := reP_mem hY
  have hJ' := imP_mem hY
  have e : X * Y - Y * X = ((reP X * reP Y - reP Y * reP X) - (imP X * imP Y - imP Y * imP X)) +
      I • ((reP X * imP Y - imP Y * reP X) + (imP X * reP Y - reP Y * imP X)) := by
    conv_lhs => rw [← re_add_im X, ← re_add_im Y]
    exact bracket_expand _ _ _ _
  have h1 := (suSub m).sub_mem (bracket_mem_su hR hR') (bracket_mem_su hJ hJ')
  have h2 := (suSub m).add_mem (bracket_mem_su hR hJ') (bracket_mem_su hJ hR')
  rw [fC, e, reP_of h1 h2, imP_of h1 h2, Psi_sub (bracket_mem_su hR hR') (bracket_mem_su hJ hJ'),
    Psi_add (bracket_mem_su hR hJ') (bracket_mem_su hJ hR'), Psi_lie hR hR', Psi_lie hJ hJ', Psi_lie hR hJ',
    Psi_lie hJ hR', fC, fC, bracket_expand]

theorem fC_star {X : Mat} (hX : X.trace = 0) : fC φ Xᴴ = (fC φ X)ᴴ := by
  rw [fC, fC, reP_conjTranspose, imP_conjTranspose, Psi_neg (reP_mem hX), conjTranspose_add, conjTranspose_smul,
    (Psi_mem (reP_mem hX)).1, (Psi_mem (imP_mem hX)).1, Complex.star_def, conj_I, smul_neg, neg_smul, neg_neg]

theorem fC_su {A : Mat} (hA : A ∈ suSet m) : fC φ A = Psi φ A := by
  have h0 : (0 : Mat) ∈ suSet m := (suSub m).zero_mem
  have hre : reP A = A := by have := reP_of hA h0; rwa [smul_zero, add_zero] at this
  have him : imP A = 0 := by have := imP_of hA h0; rwa [smul_zero, add_zero] at this
  rw [fC, hre, him, Psi_zero, smul_zero, add_zero]

theorem fC_symm {X : Mat} (hX : X.trace = 0) : fC φ (fC φ.symm X) = X := by
  have hR := reP_mem hX
  have hJ := imP_mem hX
  have a1 := Psi_mem (φ := φ.symm) hR
  have a2 := Psi_mem (φ := φ.symm) hJ
  have s1 := Psi_symm (φ := φ.symm) hR
  have s2 := Psi_symm (φ := φ.symm) hJ
  rw [LieEquiv.symm_symm] at s1 s2
  simp only [fC]
  rw [reP_of a1 a2, imP_of a1 a2, s1, s2, re_add_im]

end psi

theorem Rf_conjTranspose (w : Fin m → ℂ) : (Rf w)ᴴ = Rfi w := by
  rw [← conjTranspose_Rfi, conjTranspose_conjTranspose]

theorem conjR_mem_su {w : Fin m → ℂ} (hw : star w ⬝ᵥ w = 1) {A : Mat} (hA : A ∈ suSet m) :
    Rf w * A * Rfi w ∈ suSet m := by
  refine ⟨?_, ?_⟩
  · rw [conjTranspose_mul, conjTranspose_mul, conjTranspose_Rfi, Rf_conjTranspose, hA.1, Matrix.neg_mul,
      Matrix.mul_neg, Matrix.mul_assoc]
  · rw [trace_mul_cycle, Rfi_mul_Rf hw, Matrix.one_mul, hA.2]

theorem fC_R {φ : suLie m ≃ₗ⁅ℝ⁆ suLie m} {w w' : Fin m → ℂ} (hw : star w ⬝ᵥ w = 1)
    (hR : ∀ A, A ∈ suSet m → Psi φ (Rf w * A * Rfi w) = Rf w' * Psi φ A * Rfi w') {X : Mat}
    (hX : X.trace = 0) : fC φ (Rf w * X * Rfi w) = Rf w' * fC φ X * Rfi w' := by
  have hR0 := reP_mem hX
  have hJ := imP_mem hX
  have e : Rf w * X * Rfi w = Rf w * reP X * Rfi w + I • (Rf w * imP X * Rfi w) := by
    conv_lhs => rw [← re_add_im X]
    rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul]
  rw [fC, e, reP_of (conjR_mem_su hw hR0) (conjR_mem_su hw hJ), imP_of (conjR_mem_su hw hR0) (conjR_mem_su hw hJ),
    hR _ hR0, hR _ hJ, fC, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul]

local notation "slm" => LieAlgebra.SpecialLinear.sl (Fin m) ℂ

/-- **a real automorphism of `su(m)` compatible with the reflections is conjugation by a unitary** -/
theorem su_equiv_implement (hm : 0 < m) (φ : suLie m ≃ₗ⁅ℝ⁆ suLie m) {w w' : Fin m → ℂ}
    (hw : star w ⬝ᵥ w = 1) (hw' : star w' ⬝ᵥ w' = 1)
    (hR : ∀ A : suLie m, (φ ⟨Rf w * A * Rfi w, conjR_mem_su hw A.2⟩ : Mat) = Rf w' * (φ A : Mat) * Rfi w') :
    ∃ T : Mat, Tᴴ * T = 1 ∧ T *ᵥ w = w' ∧ ∀ A : suLie m, (φ A : Mat) = T * (A : Mat) * Tᴴ := by
  have hR' : ∀ A, A ∈ suSet m → Psi φ (Rf w * A * Rfi w) = Rf w' * Psi φ A * Rfi w' := fun A hA => by
    rw [Psi_of (conjR_mem_su hw hA), Psi_of hA]; exact hR ⟨A, hA⟩
  let ψ : slm ≃ₗ⁅ℂ⁆ slm :=
    { toFun := fun X => ⟨fC φ X, mem_sl_iff.mpr (fC_tr (mem_sl_iff.mp X.2))⟩
      map_add' := fun X Y => Subtype.ext (fC_add (mem_sl_iff.mp X.2) (mem_sl_iff.mp Y.2))
      map_smul' := fun c X => Subtype.ext (fC_smul c (mem_sl_iff.mp X.2))
      map_lie' := fun {X Y} => Subtype.ext (by
        simp only [LieAlgebra.SpecialLinear.sl_bracket]
        exact fC_lie (mem_sl_iff.mp X.2) (mem_sl_iff.mp Y.2))
      invFun := fun X => ⟨fC φ.symm X, mem_sl_iff.mpr (fC_tr (mem_sl_iff.mp X.2))⟩
      left_inv := fun X => Subtype.ext (by
        have := fC_symm (φ := φ.symm) (mem_sl_iff.mp X.2)
        rwa [LieEquiv.symm_symm] at this)
      right_inv := fun X => Subtype.ext (fC_symm (mem_sl_iff.mp X.2)) }
  have hψ : ∀ X : slm, (ψ X : Mat) = fC φ X := fun X => rfl
  obtain ⟨T, hTT, hTw, hT⟩ := implement_sl hm ψ hw hw'
    (fun X => by rw [hψ, hψ]; exact fC_star (mem_sl_iff.mp X.2))
    (fun X => by rw [hψ, hψ]; exact fC_R hw hR' (mem_sl_iff.mp X.2))
  refine ⟨T, hTT, hTw, fun A => ?_⟩
  have hA : (A : Mat).trace = 0 := A.2.2
  have := hT ⟨A, mem_sl_iff.mpr hA⟩
  rw [hψ, fC_su A.2, Psi_of A.2] at this
  exact this

end QA
