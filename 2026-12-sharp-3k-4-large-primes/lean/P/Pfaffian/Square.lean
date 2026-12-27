import P.Pfaffian.Alternating
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.RingTheory.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.CommRing

/-!
# `pf M ^ 2 = det M` (MISSING M5)

Over a field by induction on the size: a congruence by a unitriangular matrix clears row `0` except
the entry `a = M 0 1 ≠ 0`; then `pf = a · pf M''` and `det = a² · det M''`. Transferred to an arbitrary
commutative ring through the generic alternating matrix over `ℤ[X_{ij}]`, a domain.
-/

open Finset

namespace Matrix

variable {R : Type*} [CommRing R]

theorem IsAltMat.submatrix {m n : Type*} {M : Matrix n n R} (hM : M.IsAltMat) (f : m → n) :
    (M.submatrix f f).IsAltMat :=
  ⟨fun i => hM.1 (f i), fun i j => hM.2 (f i) (f j)⟩

theorem IsAltMat.map {S : Type*} [CommRing S] {n : Type*} {M : Matrix n n R} (hM : M.IsAltMat)
    (φ : R →+* S) : (M.map φ).IsAltMat :=
  ⟨fun i => by simp [hM.1 i], fun i j => by simp [hM.2 i j]⟩

theorem IsAltMat.mul_mul_transpose {n : Type*} [Fintype n] [DecidableEq n] {M : Matrix n n R}
    (hM : M.IsAltMat) (B : Matrix n n R) : (B * M * Bᵀ).IsAltMat := by
  rw [← altGram_toLinearMap₂']
  refine ⟨fun i => hM.toLinearMap₂'_self _, fun i j => ?_⟩
  have h := hM.toLinearMap₂'_self (B i + B j)
  simp only [map_add, LinearMap.add_apply, hM.toLinearMap₂'_self, zero_add, add_zero] at h
  simp only [altGram, of_apply]
  exact eq_neg_of_add_eq_zero_left h

/-- `pf` of a matrix whose row `0` is `a e₁` -/
theorem pf_of_row_zero {m : ℕ} (N : Matrix (Fin (m + 2)) (Fin (m + 2)) R)
    (h : ∀ j : Fin (m + 2), j ≠ 1 → N 0 j = 0) :
    pf N = N 0 1 * pf (N.submatrix (fun i : Fin m => i.succ.succ) (fun i : Fin m => i.succ.succ)) := by
  rw [pf_succ_succ, Finset.sum_eq_single (0 : Fin (m + 1))]
  · simp; rfl
  · intro j _ hj
    rw [h j.succ (by rwa [Ne, ← Fin.succ_zero_eq_one, Fin.succ_inj]), mul_zero, zero_mul]
  · simp

/-- `det` of an alternating matrix whose row `0` is `a e₁` -/
theorem det_of_row_zero {m : ℕ} {N : Matrix (Fin (m + 2)) (Fin (m + 2)) R} (hN : N.IsAltMat)
    (h : ∀ j : Fin (m + 2), j ≠ 1 → N 0 j = 0) :
    N.det = N 0 1 ^ 2 * (N.submatrix (fun i : Fin m => i.succ.succ) (fun i : Fin m => i.succ.succ)).det := by
  rw [det_succ_row_zero, Finset.sum_eq_single (1 : Fin (m + 2))]
  · rw [det_succ_column_zero, Finset.sum_eq_single (0 : Fin (m + 1))]
    · simp only [Fin.val_one, Fin.val_zero, pow_zero, one_mul, submatrix_apply, Fin.succAbove_zero,
        Fin.one_succAbove_zero]
      rw [hN.2 0 (Fin.succ 0), Fin.succ_zero_eq_one]
      have : (N.submatrix Fin.succ (Fin.succAbove 1)).submatrix Fin.succ Fin.succ =
          N.submatrix (fun i : Fin m => i.succ.succ) (fun i : Fin m => i.succ.succ) := by
        ext i j
        simp [Fin.succAbove_zero, Fin.one_succAbove_succ]
      rw [this]; ring
    · intro i _ hi
      simp only [submatrix_apply, Fin.one_succAbove_zero]
      rw [hN.2 0 i.succ, h _ (fun e => hi (Fin.succ_injective _ (e.trans Fin.succ_zero_eq_one.symm))),
        neg_zero, mul_zero, zero_mul]
    · simp
  · intro j _ hj
    rw [h j hj, mul_zero, zero_mul]
  · simp

section field

variable {K : Type*} [Field K]

/-- the induction step: clear row `0` using `a = N 0 1 ≠ 0` -/
theorem pf_sq_step {m : ℕ} (ih : ∀ M : Matrix (Fin m) (Fin m) K, M.IsAltMat → pf M ^ 2 = M.det)
    {N : Matrix (Fin (m + 2)) (Fin (m + 2)) K} (hN : N.IsAltMat) (ha : N 0 1 ≠ 0) :
    pf N ^ 2 = N.det := by
  set a := N 0 1 with ha_def
  let B : Matrix (Fin (m + 2)) (Fin (m + 2)) K := of fun k l =>
    (if k = l then 1 else 0) - if 2 ≤ (k : ℕ) ∧ l = 1 then N 0 k / a else 0
  have hB : B.det = 1 := by
    rw [det_of_isLowerTriangular]
    · refine Finset.prod_eq_one fun i _ => ?_
      simp only [B, of_apply, if_true]
      rw [if_neg]; · ring
      rintro ⟨h2, rfl⟩; simp at h2
    · intro i j hij
      have hij' : i < j := hij
      simp only [B, of_apply]
      rw [if_neg hij'.ne, if_neg]; · ring
      rintro ⟨h2, rfl⟩
      have := Fin.lt_iff_val_lt_val.mp hij'
      rw [Fin.val_one] at this; omega
  set N' := B * N * Bᵀ with hN'_def
  have hN' : N'.IsAltMat := hN.mul_mul_transpose B
  have hrow : ∀ j, N' 0 j = N 0 j - if 2 ≤ (j : ℕ) then a * (N 0 j / a) else 0 := by
    intro j
    simp only [hN'_def, Matrix.mul_apply, transpose_apply, B, of_apply]
    simp only [Fin.val_zero, sub_mul, mul_sub, Finset.sum_sub_distrib, Finset.sum_mul, mul_ite,
      ite_mul, mul_one, mul_zero, zero_mul, one_mul, Finset.sum_ite_eq, Finset.sum_ite_eq',
      Finset.mem_univ, if_true]
    simp only [show ¬ (2 ≤ 0) from by decide, false_and, if_false, zero_mul,
      Finset.sum_const_zero, sub_zero]
    by_cases h2 : 2 ≤ (j : ℕ)
    · simp [h2, ha_def]
    · simp [h2]
  have hrow0 : ∀ j : Fin (m + 2), j ≠ 1 → N' 0 j = 0 := by
    intro j hj
    rw [hrow]
    by_cases h2 : 2 ≤ (j : ℕ)
    · rw [if_pos h2, mul_div_cancel₀ _ ha, sub_self]
    · rw [if_neg h2, sub_zero]
      have : j = 0 := by
        apply Fin.ext
        have : (j : ℕ) ≠ 1 := fun e => hj (Fin.ext (by simp [e]))
        rw [Fin.val_zero]; omega
      rw [this, hN.1]
  have hrow1 : N' 0 1 = a := by
    rw [hrow, if_neg (by simp)]; ring
  have hpf : pf N' = pf N := by rw [hN'_def, pf_mul_mul_transpose hN, hB, one_mul]
  have hdet : N'.det = N.det := by rw [hN'_def, det_mul, det_mul, det_transpose, hB]; ring
  rw [← hpf, ← hdet, pf_of_row_zero N' hrow0, det_of_row_zero hN' hrow0, mul_pow,
    ih _ (hN'.submatrix _)]

theorem pf_sq_field : ∀ {m : ℕ} {M : Matrix (Fin m) (Fin m) K}, M.IsAltMat → pf M ^ 2 = M.det
  | 0, M, _ => by simp
  | 1, M, hM => by rw [pf_one, det_unique, hM.1]; ring
  | m + 2, M, hM => by
    by_cases hz : ∀ j : Fin (m + 1), M 0 j.succ = 0
    · have h1 : pf M = 0 := by
        rw [pf_succ_succ]
        exact Finset.sum_eq_zero fun j _ => by rw [hz j, mul_zero, zero_mul]
      have h2 : M.det = 0 := det_eq_zero_of_row_eq_zero 0 fun j => by
        induction j using Fin.cases with
        | zero => exact hM.1 0
        | succ j => exact hz j
      rw [h1, h2]; ring
    · simp only [not_forall] at hz
      obtain ⟨p, hp⟩ := hz
      let σ := Equiv.swap (1 : Fin (m + 2)) p.succ
      have hσ0 : σ 0 = 0 := Equiv.swap_apply_of_ne_of_ne (by simp) (Fin.succ_ne_zero p).symm
      have hM1 : (M.submatrix σ σ).IsAltMat := hM.submatrix σ
      have h01 : M.submatrix σ σ 0 1 ≠ 0 := by
        simp only [submatrix_apply, hσ0, σ, Equiv.swap_apply_left]; exact hp
      have key := pf_sq_step (fun N hN => pf_sq_field hN) hM1 h01
      rw [pf_submatrix_perm hM, det_submatrix_equiv_self, mul_pow] at key
      rw [← key]
      rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]

end field

/-- the generic alternating matrix over `ℤ[X_{ij}]` -/
noncomputable def genericAlt (m : ℕ) : Matrix (Fin m) (Fin m) (MvPolynomial (Fin m × Fin m) ℤ) :=
  of fun i j => if i < j then MvPolynomial.X (i, j) else if j < i then -MvPolynomial.X (j, i) else 0

theorem genericAlt_isAltMat (m : ℕ) : (genericAlt m).IsAltMat := by
  refine ⟨fun i => by simp [genericAlt], fun i j => ?_⟩
  simp only [genericAlt, of_apply]
  rcases lt_trichotomy i j with h | rfl | h
  · simp [h, lt_asymm h]
  · simp
  · simp [h, lt_asymm h]

theorem genericAlt_map {m : ℕ} {M : Matrix (Fin m) (Fin m) R} (hM : M.IsAltMat) :
    (genericAlt m).map (MvPolynomial.eval₂Hom (Int.castRingHom R) fun p => M p.1 p.2) = M := by
  ext i j
  simp only [genericAlt, map_apply, of_apply]
  rcases lt_trichotomy i j with h | rfl | h
  · simp [h]
  · simp [hM.1]
  · simp [h, lt_asymm h, hM.2 j i]

theorem pf_sq {m : ℕ} {M : Matrix (Fin m) (Fin m) R} (hM : M.IsAltMat) : pf M ^ 2 = M.det := by
  let U := MvPolynomial (Fin m × Fin m) ℤ
  let φ := algebraMap U (FractionRing U)
  have hU : pf (genericAlt m) ^ 2 = (genericAlt m).det := by
    have h := pf_sq_field ((genericAlt_isAltMat m).map φ)
    rw [pf_map, ← map_pow, ← RingHom.mapMatrix_apply, ← RingHom.map_det] at h
    exact IsFractionRing.injective U (FractionRing U) h
  have h := congrArg (MvPolynomial.eval₂Hom (Int.castRingHom R) fun p => M p.1 p.2) hU
  rwa [map_pow, ← pf_map, RingHom.map_det, RingHom.mapMatrix_apply, genericAlt_map hM] at h

theorem det_eq_zero_of_isAltMat_odd {m : ℕ} {M : Matrix (Fin m) (Fin m) R} (hM : M.IsAltMat)
    (h : m % 2 = 1) : M.det = 0 := by
  rw [← pf_sq hM, pf_of_odd M h]; ring

end Matrix
