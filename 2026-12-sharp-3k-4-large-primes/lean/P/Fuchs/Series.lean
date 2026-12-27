import Mathlib.Analysis.Complex.TaylorSeries
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# M4 piece 1, the series: Frobenius coefficients and their growth

Notation: `C : ℂ → Matrix (Fin n) (Fin n) ℂ` holomorphic (entrywise) on `|ξ| < R`.

* `tcoeff C k`: the `k`-th Taylor coefficient of `C` at `0`; `hasSum_tcoeff`, `tcoeff_bound`
  (Cauchy estimate `‖C_k‖ ≤ M / s^k` for every `s < R`);
* `fcoeff c e v`: the Frobenius recursion `y₀ = v`,
  `y_m = ((e+m)I − c₀)⁻¹ ∑_{k<m} c_{m−k} y_k` (unitarytest.md l.69–73);
* `fcoeff_eq`: `(e+m) y_m = ∑_{k≤m} c_{m−k} y_k` (needs `c₀ v = e v` and non-resonance);
* `fcoeff_growth`: for every `t < s`, `‖y_m‖ t^m` is bounded (majorant argument: the inverse is
  `O(1/m)` and `∑_{k<m} (t/s)^{m−k} ≤ q/(1−q)`), so the series has the full radius.
-/

open Matrix Metric Finset

namespace Fuchs

variable {n : ℕ}

/-- The sum of the norms of the entries; bounds the operator norm in the sup norm. -/
noncomputable def mnorm (M : Matrix (Fin n) (Fin n) ℂ) : ℝ := ∑ i, ∑ j, ‖M i j‖

theorem mnorm_nonneg (M : Matrix (Fin n) (Fin n) ℂ) : 0 ≤ mnorm M := by
  unfold mnorm; positivity

/-- A crude operator-norm bound for `mulVec` in the sup norm. -/
theorem norm_mulVec_le (M : Matrix (Fin n) (Fin n) ℂ) (y : Fin n → ℂ) :
    ‖M *ᵥ y‖ ≤ mnorm M * ‖y‖ := by
  refine (pi_norm_le_iff_of_nonneg (by have := mnorm_nonneg M; positivity)).2 fun i => ?_
  calc ‖(M *ᵥ y) i‖ = ‖∑ j, M i j * y j‖ := rfl
    _ ≤ ∑ j, ‖M i j‖ * ‖y‖ := (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => by
        rw [norm_mul]; exact mul_le_mul_of_nonneg_left (norm_le_pi_norm y j) (norm_nonneg _))
    _ = (∑ j, ‖M i j‖) * ‖y‖ := by rw [Finset.sum_mul]
    _ ≤ mnorm M * ‖y‖ := mul_le_mul_of_nonneg_right
        (Finset.single_le_sum (f := fun i => ∑ j, ‖M i j‖) (fun _ _ => by positivity)
          (Finset.mem_univ i)) (norm_nonneg _)

/-! ### Taylor coefficients -/

/-- Taylor coefficients of a matrix function at `0`. -/
noncomputable def tcoeff (C : ℂ → Matrix (Fin n) (Fin n) ℂ) (k : ℕ) : Matrix (Fin n) (Fin n) ℂ :=
  fun i j => (k.factorial : ℂ)⁻¹ * iteratedDeriv k (fun ξ => C ξ i j) 0

theorem tcoeff_zero (C : ℂ → Matrix (Fin n) (Fin n) ℂ) : tcoeff C 0 = C 0 := by
  ext i j; simp [tcoeff]

theorem hasSum_tcoeff {R : ℝ} {C : ℂ → Matrix (Fin n) (Fin n) ℂ}
    (hC : ∀ i j, DifferentiableOn ℂ (fun ξ => C ξ i j) (ball 0 R)) {ξ : ℂ} (hξ : ξ ∈ ball (0 : ℂ) R)
    (i j : Fin n) : HasSum (fun k => ξ ^ k * tcoeff C k i j) (C ξ i j) := by
  have := Complex.hasSum_taylorSeries_on_ball (hC i j) hξ
  simp only [sub_zero, smul_eq_mul] at this
  convert this using 2 with k
  simp only [tcoeff]; ring

/-- Cauchy estimate for the Taylor coefficients. -/
theorem tcoeff_bound {R : ℝ} {C : ℂ → Matrix (Fin n) (Fin n) ℂ}
    (hC : ∀ i j, DifferentiableOn ℂ (fun ξ => C ξ i j) (ball 0 R)) {s : ℝ} (hs : 0 < s)
    (hsR : s < R) : ∃ M : ℝ, 0 ≤ M ∧ ∀ k, mnorm (tcoeff C k) ≤ M / s ^ k := by
  have hcb : closedBall (0 : ℂ) s ⊆ ball 0 R := closedBall_subset_ball hsR
  have hbd : ∀ i j, ∃ B, ∀ z ∈ sphere (0 : ℂ) s, ‖C z i j‖ ≤ B := fun i j =>
    (isCompact_sphere 0 s).exists_bound_of_continuousOn
      ((hC i j).continuousOn.mono (sphere_subset_closedBall.trans hcb))
  choose B hB using hbd
  refine ⟨∑ i, ∑ j, |B i j|, by positivity, fun k => ?_⟩
  have hk : ∀ i j, ‖tcoeff C k i j‖ ≤ |B i j| / s ^ k := by
    intro i j
    have hd : DiffContOnCl ℂ (fun ξ => C ξ i j) (ball 0 s) := by
      refine DifferentiableOn.diffContOnCl ?_
      rw [closure_ball 0 hs.ne']
      exact (hC i j).mono hcb
    have := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le k hs hd
      (fun z hz => (hB i j z hz).trans (le_abs_self _))
    simp only [tcoeff, norm_mul, norm_inv, Complex.norm_natCast]
    have hf : (0 : ℝ) < k.factorial := by exact_mod_cast k.factorial_pos
    rw [inv_mul_le_iff₀ hf]
    calc ‖iteratedDeriv k (fun ξ => C ξ i j) 0‖ ≤ k.factorial * |B i j| / s ^ k := this
      _ = k.factorial * (|B i j| / s ^ k) := by ring
  unfold mnorm
  rw [Finset.sum_div]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [Finset.sum_div]
  exact Finset.sum_le_sum fun j _ => hk i j

/-! ### The Frobenius recursion -/

/-- The Frobenius coefficients. -/
noncomputable def fcoeff (c : ℕ → Matrix (Fin n) (Fin n) ℂ) (e : ℂ) (v : Fin n → ℂ) :
    ℕ → Fin n → ℂ
  | 0 => v
  | m + 1 => ((e + ((m + 1 : ℕ) : ℂ)) • (1 : Matrix (Fin n) (Fin n) ℂ) - c 0)⁻¹ *ᵥ
      ∑ k : Fin (m + 1), c (m + 1 - k) *ᵥ fcoeff c e v k
termination_by m => m
decreasing_by exact k.isLt

theorem fcoeff_eq (c : ℕ → Matrix (Fin n) (Fin n) ℂ) {e : ℂ} {v : Fin n → ℂ}
    (hv : c 0 *ᵥ v = e • v)
    (hres : ∀ k : ℕ, 0 < k → ((e + k) • (1 : Matrix (Fin n) (Fin n) ℂ) - c 0).det ≠ 0)
    (m : ℕ) : (e + m) • fcoeff c e v m = ∑ k ∈ range (m + 1), c (m - k) *ᵥ fcoeff c e v k := by
  cases m with
  | zero => simp [fcoeff, hv]
  | succ m =>
    set N := (e + ((m + 1 : ℕ) : ℂ)) • (1 : Matrix (Fin n) (Fin n) ℂ) - c 0
    have hN : IsUnit N.det := isUnit_iff_ne_zero.mpr (hres (m + 1) m.succ_pos)
    have hy : N *ᵥ fcoeff c e v (m + 1) =
        ∑ k ∈ range (m + 1), c (m + 1 - k) *ᵥ fcoeff c e v k := by
      rw [fcoeff, mulVec_mulVec, mul_nonsing_inv _ hN, one_mulVec]
      exact Fin.sum_univ_eq_sum_range (fun k => c (m + 1 - k) *ᵥ fcoeff c e v k) (m + 1)
    rw [Finset.sum_range_succ, ← hy, Nat.sub_self]
    simp only [N, sub_mulVec, smul_mulVec, one_mulVec]
    push_cast
    abel

/-! ### Growth -/

theorem sum_range_pow_sub_le {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) (m : ℕ) :
    ∑ k ∈ range m, q ^ (m - k) ≤ q / (1 - q) := by
  induction m with
  | zero => simp; positivity
  | succ m ih =>
    rw [Finset.sum_range_succ, show m + 1 - m = 1 by omega, pow_one]
    have : ∑ k ∈ range m, q ^ (m + 1 - k) = q * ∑ k ∈ range m, q ^ (m - k) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k hk => ?_
      rw [show m + 1 - k = (m - k) + 1 by have := Finset.mem_range.mp hk; omega, pow_succ]
      ring
    rw [this]
    have h1 : 0 < 1 - q := by linarith
    calc q * ∑ k ∈ range m, q ^ (m - k) + q ≤ q * (q / (1 - q)) + q := by
          gcongr
      _ = q / (1 - q) := by field_simp; ring

/-- The majorant argument: `‖y_m‖ t^m` is bounded for every `t < s`. -/
theorem fcoeff_growth (c : ℕ → Matrix (Fin n) (Fin n) ℂ) {e : ℂ} {v : Fin n → ℂ}
    (hv : c 0 *ᵥ v = e • v)
    (hres : ∀ k : ℕ, 0 < k → ((e + k) • (1 : Matrix (Fin n) (Fin n) ℂ) - c 0).det ≠ 0)
    {s Mc t : ℝ} (hs : 0 < s) (hMc : 0 ≤ Mc) (hc : ∀ k, mnorm (c k) ≤ Mc / s ^ k)
    (ht : 0 < t) (hts : t < s) : ∃ D : ℝ, ∀ m, ‖fcoeff c e v m‖ * t ^ m ≤ D := by
  set y := fcoeff c e v
  set q := t / s
  have hq0 : 0 ≤ q := by positivity
  have hq1 : q < 1 := (div_lt_one hs).mpr hts
  set L₀ := mnorm (c 0)
  obtain ⟨m₀, hm₀⟩ := exists_nat_ge (2 * (‖e‖ + L₀) + 2 * Mc * (q / (1 - q)) + 1)
  set D := ∑ m ∈ range m₀, ‖y m‖ * t ^ m
  refine ⟨D, fun m => ?_⟩
  induction m using Nat.strong_induction_on with
  | _ m ih =>
  by_cases hm : m < m₀
  · exact Finset.single_le_sum (f := fun m => ‖y m‖ * t ^ m) (fun _ _ => by positivity)
      (Finset.mem_range.mpr hm)
  push Not at hm
  have hmR : (m₀ : ℝ) ≤ m := by exact_mod_cast hm
  have hD : 0 ≤ D := Finset.sum_nonneg fun _ _ => by positivity
  have hqq : 0 ≤ Mc * (q / (1 - q)) := mul_nonneg hMc (div_nonneg hq0 (by linarith))
  have hL₀ : 0 ≤ L₀ := mnorm_nonneg _
  have hm2 : Mc * (q / (1 - q)) ≤ m / 2 := by nlinarith [norm_nonneg e]
  -- the recursion, rearranged
  have hrec : (e + m) • y m - c 0 *ᵥ y m = ∑ k ∈ range m, c (m - k) *ᵥ y k := by
    rw [fcoeff_eq c hv hres m, Finset.sum_range_succ, Nat.sub_self]; abel
  -- lower bound for the left side
  have hlow : (m / 2 : ℝ) * ‖y m‖ ≤ ‖(e + m) • y m - c 0 *ᵥ y m‖ := by
    have h1 : ‖(e + m) • y m - c 0 *ᵥ y m‖ ≥ ‖(e + m) • y m‖ - ‖c 0 *ᵥ y m‖ :=
      norm_sub_norm_le _ _
    have h2 : ‖c 0 *ᵥ y m‖ ≤ L₀ * ‖y m‖ := norm_mulVec_le _ _
    have h3 : (m : ℝ) - ‖e‖ ≤ ‖e + m‖ := by
      have := norm_sub_norm_le ((m : ℂ)) (-e)
      simp only [sub_neg_eq_add, norm_neg, Complex.norm_natCast] at this
      rw [add_comm]; linarith
    rw [norm_smul] at h1
    have h4 : (m : ℝ) / 2 ≤ m - ‖e‖ - L₀ := by nlinarith [norm_nonneg e]
    nlinarith [norm_nonneg (y m), mul_le_mul_of_nonneg_right h3 (norm_nonneg (y m))]
  -- upper bound for the right side, times `t^m`
  have hup : ‖∑ k ∈ range m, c (m - k) *ᵥ y k‖ * t ^ m ≤ Mc * D * (q / (1 - q)) := by
    calc ‖∑ k ∈ range m, c (m - k) *ᵥ y k‖ * t ^ m
        ≤ (∑ k ∈ range m, Mc / s ^ (m - k) * ‖y k‖) * t ^ m := by
          gcongr
          refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => ?_)
          exact (norm_mulVec_le _ _).trans (mul_le_mul_of_nonneg_right (hc _) (norm_nonneg _))
      _ = ∑ k ∈ range m, Mc * q ^ (m - k) * (‖y k‖ * t ^ k) := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun k hk => ?_
          have hkm : k ≤ m := (Finset.mem_range.mp hk).le
          have : t ^ m = t ^ (m - k) * t ^ k := by rw [← pow_add, Nat.sub_add_cancel hkm]
          rw [this, div_pow]
          field_simp
      _ ≤ ∑ k ∈ range m, Mc * q ^ (m - k) * D := by
          gcongr with k hk
          exact ih k (Finset.mem_range.mp hk)
      _ = Mc * D * ∑ k ∈ range m, q ^ (m - k) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => by ring
      _ ≤ Mc * D * (q / (1 - q)) := by
          gcongr; exact sum_range_pow_sub_le hq0 hq1 m
  have hmpos : (0 : ℝ) < m := by nlinarith [norm_nonneg e]
  have key : (m / 2 : ℝ) * (‖y m‖ * t ^ m) ≤ (m / 2) * D := by
    calc (m / 2 : ℝ) * (‖y m‖ * t ^ m) = ((m / 2 : ℝ) * ‖y m‖) * t ^ m := by ring
      _ ≤ ‖∑ k ∈ range m, c (m - k) *ᵥ y k‖ * t ^ m := by
          rw [← hrec]; gcongr
      _ ≤ Mc * D * (q / (1 - q)) := hup
      _ = (Mc * (q / (1 - q))) * D := by ring
      _ ≤ (m / 2) * D := mul_le_mul_of_nonneg_right hm2 hD
  exact le_of_mul_le_mul_left key (by positivity)

end Fuchs
