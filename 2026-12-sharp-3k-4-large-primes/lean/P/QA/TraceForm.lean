import Mathlib.Algebra.Lie.Classical
import Mathlib.LinearAlgebra.Matrix.StdBasis
import Mathlib.LinearAlgebra.Trace
import Mathlib.Algebra.Algebra.Bilinear
import Mathlib.Basic.Complex.Basic
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp

/-!
# QA/TraceForm — the trace form of `sl(m)` is invariant (w3-mono.tex, proof of `thm:w3-blocks`, l.283–287)

* `trace_mulLeft_mulRight`: the trace of `Z ↦ A Z B` on `m × m` matrices is `tr A · tr B`.
* `trace_ad_ad`: `tr(ad_X ad_Y) = 2m tr(XY) − 2 tr X tr Y` on `gl(m)` (the source's
  `tr(ad_X ad_Y) = 2m tr(XY)` on `sl(m, ℂ)`).
* `trace_ad_ad_conj`: invariance under a linear automorphism preserving brackets.
* `trace_mul_sl_equiv`: a Lie algebra automorphism `φ` of `sl(m, ℂ)` satisfies `tr(φX φY) = tr(XY)` (extend `φ`
  by the identity on the scalars to an automorphism of `gl(m)`).
-/

open Matrix

namespace QA

variable {m : ℕ}

local notation "Mat" => Matrix (Fin m) (Fin m) ℂ

theorem stdBasis_repr (M : Mat) (i j : Fin m) : (stdBasis ℂ (Fin m) (Fin m)).repr M (i, j) = M i j := by
  simp [stdBasis]

theorem trace_mulLeft_mulRight (A B : Mat) :
    LinearMap.trace ℂ Mat ((LinearMap.mulLeft ℂ A).comp (LinearMap.mulRight ℂ B)) = A.trace * B.trace := by
  classical
  rw [LinearMap.trace_eq_matrix_trace ℂ (stdBasis ℂ (Fin m) (Fin m))]
  rw [Matrix.trace, Fintype.sum_prod_type, Matrix.trace, Matrix.trace, Finset.sum_mul_sum]
  simp only [diag, LinearMap.toMatrix_apply, stdBasis_eq_single, LinearMap.comp_apply,
    LinearMap.mulLeft_apply, LinearMap.mulRight_apply, stdBasis_repr]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  simp only [Matrix.mul_apply, single_apply, ite_mul, one_mul, zero_mul]
  rw [Finset.sum_eq_single i (fun x _ hx => by simp [Ne.symm hx]) (by simp)]
  simp

/-- `ad_X` on matrices -/
noncomputable def adL (X : Mat) : Mat →ₗ[ℂ] Mat := LinearMap.mulLeft ℂ X - LinearMap.mulRight ℂ X

theorem adL_apply (X Z : Mat) : adL X Z = X * Z - Z * X := rfl

theorem trace_ad_ad (X Y : Mat) :
    LinearMap.trace ℂ Mat ((adL X).comp (adL Y)) =
      2 * m * (X * Y).trace - 2 * X.trace * Y.trace := by
  have e : (adL X).comp (adL Y) =
      (LinearMap.mulLeft ℂ (X * Y)).comp (LinearMap.mulRight ℂ 1) -
      (LinearMap.mulLeft ℂ X).comp (LinearMap.mulRight ℂ Y) -
      (LinearMap.mulLeft ℂ Y).comp (LinearMap.mulRight ℂ X) +
      (LinearMap.mulLeft ℂ 1).comp (LinearMap.mulRight ℂ (Y * X)) := by
    ext1 Z
    simp only [LinearMap.comp_apply, adL_apply, LinearMap.sub_apply, LinearMap.add_apply,
      LinearMap.mulLeft_apply, LinearMap.mulRight_apply]
    noncomm_ring
  rw [e, map_add, map_sub, map_sub, trace_mulLeft_mulRight, trace_mulLeft_mulRight,
    trace_mulLeft_mulRight, trace_mulLeft_mulRight, trace_one, trace_mul_comm Y X]
  simp only [Fintype.card_fin]
  ring

theorem trace_ad_ad_conj (Φ : Mat ≃ₗ[ℂ] Mat) (hΦ : ∀ X Y, Φ (X * Y - Y * X) = Φ X * Φ Y - Φ Y * Φ X)
    (X Y : Mat) :
    LinearMap.trace ℂ Mat ((adL (Φ X)).comp (adL (Φ Y))) = LinearMap.trace ℂ Mat ((adL X).comp (adL Y)) := by
  have e : (adL (Φ X)).comp (adL (Φ Y)) = Φ.conj ((adL X).comp (adL Y)) := by
    ext1 Z
    rw [LinearEquiv.conj_apply_apply]
    simp only [LinearMap.comp_apply, adL_apply]
    rw [hΦ, hΦ, LinearEquiv.apply_symm_apply]
  rw [e, LinearMap.trace_conj']

section sl

attribute [local instance 100] LieRing.ofAssociativeRing

local notation "slm" => LieAlgebra.SpecialLinear.sl (Fin m) ℂ

theorem mem_sl_iff {X : Mat} : X ∈ slm ↔ X.trace = 0 := by
  change X ∈ LinearMap.ker (Matrix.traceLinearMap (Fin m) ℂ ℂ) ↔ _
  rw [LinearMap.mem_ker, traceLinearMap_apply]

/-- the scalar part `X ↦ (tr X / m) 1` -/
noncomputable def scL (m : ℕ) : Matrix (Fin m) (Fin m) ℂ →ₗ[ℂ] Matrix (Fin m) (Fin m) ℂ :=
  (1 / (m : ℂ)) • (Matrix.traceLinearMap (Fin m) ℂ ℂ).smulRight (1 : Matrix (Fin m) (Fin m) ℂ)

theorem scL_apply (X : Mat) : scL m X = (X.trace / m) • (1 : Mat) := by
  simp [scL, smul_smul, div_eq_inv_mul]

theorem trace_scL (hm : 0 < m) (X : Mat) : (scL m X).trace = X.trace := by
  have : (m : ℂ) ≠ 0 := by exact_mod_cast hm.ne'
  rw [scL_apply, trace_smul, trace_one, Fintype.card_fin, smul_eq_mul]; field_simp

/-- the traceless part, as a map to `sl(m)` -/
noncomputable def piL (hm : 0 < m) : Mat →ₗ[ℂ] slm :=
  (LinearMap.id - scL m).codRestrict (slm).toSubmodule fun X => by
    change _ ∈ slm
    rw [mem_sl_iff, LinearMap.sub_apply, LinearMap.id_apply, trace_sub, trace_scL hm, sub_self]

theorem piL_apply (hm : 0 < m) (X : Mat) : (piL hm X : Mat) = X - scL m X := rfl

/-- `φ` extended by the identity on the scalars -/
noncomputable def extL (hm : 0 < m) (φ : slm →ₗ[ℂ] slm) : Mat →ₗ[ℂ] Mat :=
  (slm).toSubmodule.subtype ∘ₗ φ ∘ₗ piL hm + scL m

theorem extL_apply (hm : 0 < m) (φ : slm →ₗ[ℂ] slm) (X : Mat) :
    extL hm φ X = (φ (piL hm X) : Mat) + scL m X := rfl

theorem trace_extL (hm : 0 < m) (φ : slm →ₗ[ℂ] slm) (X : Mat) : (extL hm φ X).trace = X.trace := by
  rw [extL_apply, trace_add, trace_scL hm, (mem_sl_iff.mp (φ (piL hm X)).2), zero_add]

theorem scL_extL (hm : 0 < m) (φ : slm →ₗ[ℂ] slm) (X : Mat) : scL m (extL hm φ X) = scL m X := by
  rw [scL_apply, scL_apply, trace_extL]

theorem piL_extL (hm : 0 < m) (φ : slm →ₗ[ℂ] slm) (X : Mat) : piL hm (extL hm φ X) = φ (piL hm X) := by
  apply Subtype.ext
  rw [piL_apply, scL_extL, extL_apply, add_sub_cancel_right]

theorem extL_extL (hm : 0 < m) (φ ψ : slm →ₗ[ℂ] slm) (h : ∀ x, ψ (φ x) = x) (X : Mat) :
    extL hm ψ (extL hm φ X) = X := by
  rw [extL_apply, piL_extL, h, scL_extL, piL_apply, sub_add_cancel]

theorem extL_of_mem (hm : 0 < m) (φ : slm →ₗ[ℂ] slm) (X : slm) : extL hm φ X = φ X := by
  have h0 : scL m (X : Mat) = 0 := by rw [scL_apply, mem_sl_iff.mp X.2, zero_div, zero_smul]
  have hX : piL hm X = X := Subtype.ext (by rw [piL_apply, h0, sub_zero])
  rw [extL_apply, hX, h0, add_zero]

/-- **the trace form is invariant under automorphisms of `sl(m, ℂ)`** (stated for a bracket-preserving linear
map `f` with a two-sided inverse `g`) -/
theorem trace_mul_sl_of (hm : 0 < m) (f g : slm →ₗ[ℂ] slm) (hgf : ∀ x, g (f x) = x) (hfg : ∀ x, f (g x) = x)
    (hlie : ∀ x y, f ⁅x, y⁆ = ⁅f x, f y⁆) (X Y : slm) :
    ((f X : Mat) * (f Y : Mat)).trace = ((X : Mat) * (Y : Mat)).trace := by
  let Φ : Mat ≃ₗ[ℂ] Mat := LinearEquiv.ofLinear (extL hm f) (extL hm g)
    (LinearMap.ext fun X => extL_extL hm g f hfg X) (LinearMap.ext fun X => extL_extL hm f g hgf X)
  have hΦ : ∀ X, Φ X = extL hm f X := fun X => rfl
  have hscal : ∀ (Z : Mat) (a : ℂ) (W : Mat), (Z + a • 1) * W - W * (Z + a • 1) = Z * W - W * Z := by
    intro Z a W
    rw [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one]
    abel
  have hbr : ∀ X Y : Mat, Φ (X * Y - Y * X) = Φ X * Φ Y - Φ Y * Φ X := by
    intro X Y
    have hXY : (X * Y - Y * X) ∈ slm := mem_sl_iff.mpr (by rw [trace_sub, trace_mul_comm, sub_self])
    rw [hΦ, extL_of_mem hm f ⟨_, hXY⟩]
    -- the bracket of the traceless parts
    have e1 : (⟨X * Y - Y * X, hXY⟩ : slm) = ⁅piL hm X, piL hm Y⁆ := by
      apply Subtype.ext
      change X * Y - Y * X = (X - scL m X) * (Y - scL m Y) - (Y - scL m Y) * (X - scL m X)
      rw [scL_apply, scL_apply, sub_eq_add_neg X, sub_eq_add_neg Y, ← neg_smul, ← neg_smul, hscal,
        Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, Matrix.one_mul]
      abel
    rw [e1]
    have e2 : f ⁅piL hm X, piL hm Y⁆ = ⁅f (piL hm X), f (piL hm Y)⁆ := hlie _ _
    rw [e2, LieAlgebra.SpecialLinear.sl_bracket, hΦ, hΦ, extL_apply, extL_apply, scL_apply, scL_apply]
    rw [hscal, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
      Matrix.one_mul]
    abel
  have key := trace_ad_ad_conj Φ hbr X Y
  rw [trace_ad_ad, trace_ad_ad, hΦ, hΦ, extL_of_mem, extL_of_mem, mem_sl_iff.mp (f X).2,
    mem_sl_iff.mp (f Y).2, mem_sl_iff.mp X.2, mem_sl_iff.mp Y.2] at key
  have hm' : (2 * m : ℂ) ≠ 0 := mul_ne_zero two_ne_zero (by exact_mod_cast hm.ne')
  have : (2 * m : ℂ) * ((f X : Mat) * (f Y : Mat)).trace = (2 * m : ℂ) * ((X : Mat) * (Y : Mat)).trace := by
    linear_combination key
  exact mul_left_cancel₀ hm' this

theorem trace_mul_sl_equiv (hm : 0 < m) (φ : slm ≃ₗ⁅ℂ⁆ slm) (X Y : slm) :
    ((φ X : Mat) * (φ Y : Mat)).trace = ((X : Mat) * (Y : Mat)).trace :=
  trace_mul_sl_of hm (φ : slm →ₗ⁅ℂ⁆ slm).toLinearMap (φ.symm : slm →ₗ⁅ℂ⁆ slm).toLinearMap
    (fun x => φ.symm_apply_apply x) (fun x => φ.apply_symm_apply x) (fun x y => φ.map_lie x y) X Y

end sl

end QA
