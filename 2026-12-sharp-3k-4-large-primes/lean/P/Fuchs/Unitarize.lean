import P.Fuchs.RankOne
import P.Fuchs.Weights
import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# M4 piece 3, part 3: unitarization (B2.3c; QUARTER Q2 claims 1–3)

Source: geometry/unitarytest.md l.94–115; quarter/unitary.md l.27–37; BLUEPRINT-QUARTER Q2.
Notation of `P/Fuchs/Weights.lean`; `c = e(a) − 1`, `sᵢ = √λᵢ`.

* `Interlacing.sum_weight`: `∑ λᵢ = 1` (l.109–110; via determinants);
* `model x y = diag(α) · (1 + c · s sᵀ)`; `charpoly_model` (QUARTER Q2 claim 2: spectrum `(βⱼ)`);
* `diagonal_mem_unitaryGroup`, `model_mem_unitaryGroup`;
* `exists_diagonal_conj_model` (l.110–115; with a diagonalization of `U`, this is QUARTER Q2
  claim 3): if `charpoly (diag(α)(1 + p qᵀ)) = ∏ (X − βⱼ)`, a diagonal invertible `Λ`
  conjugates `diag(α)(1 + p qᵀ)` to the model;
* `exists_diagonal_unitarize` — MISSING M4 piece 3: the same `Λ` makes both `diag(α)` and
  `diag(α)(1 + p qᵀ)` unitary.
-/

open Polynomial Matrix Finset Real

namespace Fuchs

variable {m : ℕ} {x y : Fin m → ℝ}

/-- The model pair's second matrix `V₀ = diag(α) · (1 + (e(a) − 1) s sᵀ)`, `sᵢ = √λᵢ`. -/
noncomputable def model (x y : Fin m → ℝ) : Matrix (Fin m) (Fin m) ℂ :=
  diagonal (fun i => ee (x i)) *
    (1 + (ee (mass x y) - 1) • vecMulVec (fun i => ((Real.sqrt (weight x y i) : ℝ) : ℂ))
      (fun i => ((Real.sqrt (weight x y i) : ℝ) : ℂ)))

/-- The residue identity in the form used by `charpoly_of_residue`, for `pᵢ qᵢ = c λᵢ`. -/
theorem residue_weight_form (h : Interlacing x y) {p q : Fin m → ℂ}
    (hpq : ∀ i, p i * q i = (ee (mass x y) - 1) * (weight x y i : ℂ)) (i : Fin m) :
    ee (x i) * p i * q i * ∏ j ∈ univ.erase i, (ee (x i) - ee (x j)) =
      -∏ j, (ee (x i) - ee (y j)) := by
  rw [← residue_eq_weight h i, mul_assoc (ee (x i)), hpq]; ring

theorem Interlacing.sum_weight (h : Interlacing x y) (hm : 0 < m) : ∑ i, weight x y i = 1 := by
  set c := ee (mass x y) - 1
  have hc : c ≠ 0 := sub_ne_zero.mpr (h.ee_mass_ne_one hm)
  have hV := charpoly_of_residue (p := fun i => c * (weight x y i : ℂ)) (q := fun _ => 1)
    h.ee_injective (residue_weight_form h (fun i => mul_one _))
  have hprod := prod_eq_of_charpoly hV
  rw [prod_ee, prod_ee] at hprod
  have hy : ∑ j, y j = mass x y + ∑ j, x j := by simp [mass, Finset.sum_sub_distrib]
  rw [hy, ee_add] at hprod
  have h1 := mul_right_cancel₀ (ee_ne_zero _) (hprod.trans (mul_comm _ _))
  simp only [mul_one, ← Finset.mul_sum] at h1
  have h2 : c * (∑ i, (weight x y i : ℂ)) = c * 1 := by
    rw [mul_one]; simp only [c] at h1 ⊢; linear_combination -h1
  exact_mod_cast mul_left_cancel₀ hc h2

theorem smul_vecMulVec_eq (c : ℂ) (s : Fin m → ℂ) :
    c • vecMulVec s s = vecMulVec (fun i => c * s i) s := by
  ext i j; simp [vecMulVec_apply, mul_assoc]

/-- QUARTER Q2 claim 2: the model has spectrum `(βⱼ)`. -/
theorem charpoly_model (h : Interlacing x y) :
    (model x y).charpoly = ∏ j, (X - C (ee (y j))) := by
  rw [model, smul_vecMulVec_eq]
  refine charpoly_of_residue h.ee_injective (residue_weight_form h fun i => ?_)
  rw [mul_assoc, ← Complex.ofReal_mul, Real.mul_self_sqrt (h.weight_pos i).le]

theorem ee_mul_star (t : ℝ) : ee t * star (ee t) = 1 := by
  rw [ee, Complex.star_def, ← Complex.exp_conj, ← Complex.exp_add, ← Complex.exp_zero]
  congr 1
  simp only [map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I]
  ring

theorem diagonal_mem_unitaryGroup (x : Fin m → ℝ) :
    diagonal (fun i => ee (x i)) ∈ unitaryGroup (Fin m) ℂ := by
  rw [mem_unitaryGroup_iff, star_eq_conjTranspose, diagonal_conjTranspose, diagonal_mul_diagonal]
  rw [← diagonal_one]
  congr 1
  ext i
  exact ee_mul_star _

theorem model_mem_unitaryGroup (h : Interlacing x y) :
    model x y ∈ unitaryGroup (Fin m) ℂ := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · rw [Subsingleton.elim (model x y) 1]; exact one_mem _
  refine Submonoid.mul_mem _ (diagonal_mem_unitaryGroup x) ?_
  set s : Fin m → ℂ := fun i => ((Real.sqrt (weight x y i) : ℝ) : ℂ)
  set c := ee (mass x y) - 1
  have hss : s ⬝ᵥ s = 1 := by
    simp only [s, dotProduct, ← Complex.ofReal_mul, Real.mul_self_sqrt (h.weight_pos _).le]
    exact_mod_cast h.sum_weight hm
  have hstar : star s = s := by ext i; simp [s]
  have hc : c + star c + c * star c = 0 := by
    have := ee_mul_star (mass x y)
    simp only [c, star_sub, star_one]
    linear_combination this
  rw [mem_unitaryGroup_iff, star_eq_conjTranspose, conjTranspose_add, conjTranspose_one,
    conjTranspose_smul, conjTranspose_vecMulVec, hstar]
  rw [add_mul, one_mul, mul_add, mul_one, smul_mul_smul_comm, vecMulVec_mul_vecMulVec, hss,
    one_smul]
  rw [add_assoc, ← add_smul, ← add_smul,
    show star c + (c + c * star c) = 0 by linear_combination hc, zero_smul, add_zero]

/-- unitarytest.md l.110–112 ("diagonal rescaling therefore makes `pᵢ = √λᵢ` …"). -/
theorem exists_diagonal_conj_model (h : Interlacing x y) {p q : Fin m → ℂ}
    (hV : (diagonal (fun i => ee (x i)) * (1 + vecMulVec p q)).charpoly =
      ∏ j, (X - C (ee (y j)))) :
    ∃ d : Fin m → ℂ, (∀ i, d i ≠ 0) ∧
      diagonal (fun i => (d i)⁻¹) * (diagonal (fun i => ee (x i)) * (1 + vecMulVec p q)) *
        diagonal d = model x y := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · exact ⟨fun _ => 1, fun _ => one_ne_zero, Subsingleton.elim _ _⟩
  set c := ee (mass x y) - 1
  set s : Fin m → ℂ := fun i => ((Real.sqrt (weight x y i) : ℝ) : ℂ)
  have hs : ∀ i, s i ≠ 0 := fun i => by
    simp only [s, ne_eq, Complex.ofReal_eq_zero, Real.sqrt_eq_zero', not_le]
    exact h.weight_pos i
  have hss : ∀ i, s i * s i = weight x y i := fun i => by
    simp only [s, ← Complex.ofReal_mul, Real.mul_self_sqrt (h.weight_pos i).le]
  -- `pᵢ qᵢ = c λᵢ`
  have hpq : ∀ i, p i * q i = c * (weight x y i : ℂ) := by
    intro i
    have h1 := residue_of_charpoly hV i
    have h2 := residue_eq_weight h i
    have hP : ee (x i) * ∏ j ∈ univ.erase i, (ee (x i) - ee (x j)) ≠ 0 :=
      mul_ne_zero (ee_ne_zero _) (Finset.prod_ne_zero_iff.mpr fun j hj =>
        sub_ne_zero.mpr fun he => Finset.ne_of_mem_erase hj (h.ee_injective he).symm)
    apply mul_left_cancel₀ hP
    linear_combination h1 - h2
  have hc : c ≠ 0 := sub_ne_zero.mpr (h.ee_mass_ne_one hm)
  have hp : ∀ i, p i ≠ 0 := fun i hp0 => by
    have := hpq i
    rw [hp0, zero_mul] at this
    exact mul_ne_zero hc (by exact_mod_cast (h.weight_pos i).ne') this.symm
  refine ⟨fun i => p i / s i, fun i => div_ne_zero (hp i) (hs i), ?_⟩
  ext i j
  have e : p j * q j = (ee (mass x y) - 1) * (s j * s j) := by rw [hpq, hss]
  simp only [model, diagonal_mul, mul_diagonal]
  simp only [Matrix.add_apply, Matrix.smul_apply, vecMulVec_apply, smul_eq_mul]
  by_cases hij : i = j
  · subst hij
    simp only [Matrix.one_apply_eq]
    have := hp i; have := hs i
    field_simp
    linear_combination ee (x i) * e
  · simp only [Matrix.one_apply_ne hij, zero_add]
    have := hp i; have := hs i; have := hs j
    field_simp
    linear_combination s i * ee (x i) * e

/-- MISSING M4 piece 3: a diagonal rescaling makes both monodromy generators unitary. -/
theorem exists_diagonal_unitarize (h : Interlacing x y) {p q : Fin m → ℂ}
    (hV : (diagonal (fun i => ee (x i)) * (1 + vecMulVec p q)).charpoly =
      ∏ j, (X - C (ee (y j)))) :
    ∃ d : Fin m → ℂ, (∀ i, d i ≠ 0) ∧
      diagonal (fun i => (d i)⁻¹) * diagonal (fun i => ee (x i)) * diagonal d
        ∈ unitaryGroup (Fin m) ℂ ∧
      diagonal (fun i => (d i)⁻¹) * (diagonal (fun i => ee (x i)) * (1 + vecMulVec p q)) *
        diagonal d ∈ unitaryGroup (Fin m) ℂ := by
  obtain ⟨d, hd, hconj⟩ := exists_diagonal_conj_model h hV
  refine ⟨d, hd, ?_, hconj ▸ model_mem_unitaryGroup h⟩
  rw [diagonal_mul_diagonal, diagonal_mul_diagonal]
  convert diagonal_mem_unitaryGroup x using 2
  ext i
  field_simp [hd i]

end Fuchs
