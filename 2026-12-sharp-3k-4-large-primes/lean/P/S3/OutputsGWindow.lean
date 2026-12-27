import P.S3.OutputsGCoef

/-!
# Circle.OGrid — Grid/Window — a Laurent polynomial with exponents in a window of length `< Q` vanishing at all
`Q`-th roots of unity has all coefficients zero (kernelvariation.md l.126–160, splineproduct.md
"vanishes on all Qth roots … degree < Q, hence identically zero")

Stated for a finite family of terms `c_j T^{E_j}` (`E_j ∈ ℤ`): if `Σ_j c_j ζ^{n E_j} = 0` for every
`n`, and all terms with `c_j ≠ 0` have `E_j ∈ [m, m + Q)`, then `Σ_j c_j φ(E_j) = 0` for every `φ`.
-/

open Finset

noncomputable section

namespace Circle.OGrid

variable (Q : ℕ) [NeZero Q]

theorem sum_zpow_ell (k : ℤ) :
    ∑ n ∈ range Q, (zeta Q ^ n) ^ k = if (Q : ℤ) ∣ k then (Q : ℂ) else 0 := by
  have hz : zeta Q ≠ 0 := zeta_ne_zero Q
  have e : ∀ n : ℕ, (zeta Q ^ n) ^ k = (zeta Q ^ k) ^ n := by
    intro n; rw [← zpow_natCast, ← zpow_mul, ← zpow_natCast, ← zpow_mul, mul_comm]
  simp_rw [e]
  split_ifs with h
  · obtain ⟨j, rfl⟩ := h
    have : zeta Q ^ ((Q : ℤ) * j) = 1 := by
      rw [zpow_mul, zpow_natCast, (zeta_prim Q).pow_eq_one, one_zpow]
    simp [this]
  · have hne : zeta Q ^ k ≠ 1 := by rwa [Ne, (zeta_prim Q).zpow_eq_one_iff_dvd]
    rw [geom_sum_eq hne, ← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast,
      (zeta_prim Q).pow_eq_one, one_zpow, sub_self, zero_div]

theorem window_vanish {ι : Type*} (J : Finset ι) (c : ι → ℂ) (E : ι → ℤ) (m : ℤ)
    (hE : ∀ j ∈ J, c j ≠ 0 → m ≤ E j ∧ E j < m + Q)
    (h : ∀ n : ℕ, ∑ j ∈ J, c j * (zeta Q ^ n) ^ E j = 0) (φ : ℤ → ℂ) :
    ∑ j ∈ J, c j * φ (E j) = 0 := by
  classical
  set J' := J.filter fun j => c j ≠ 0
  have hJ' : ∀ g : ι → ℂ, ∑ j ∈ J, c j * g j = ∑ j ∈ J', c j * g j := by
    intro g
    rw [Finset.sum_filter_of_ne]
    intro j _ hj h0; exact hj (by rw [h0, zero_mul])
  -- each exponent class has zero total coefficient
  have hclass : ∀ e : ℤ, ∑ j ∈ J'.filter (fun j => E j = e), c j = 0 := by
    intro e
    by_cases he : ∃ j ∈ J', E j = e
    · obtain ⟨j₀, hj₀, rfl⟩ := he
      have hQ : (Q : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne Q
      have key : ∑ n ∈ range Q, (∑ j ∈ J', c j * (zeta Q ^ n) ^ E j) * (zeta Q ^ n) ^ (-E j₀) =
          Q * ∑ j ∈ J'.filter (fun j => E j = E j₀), c j := by
        simp_rw [Finset.sum_mul, mul_assoc, ← zpow_add₀ (pow_ne_zero _ (zeta_ne_zero Q))]
        rw [Finset.sum_comm]
        simp_rw [← Finset.mul_sum, sum_zpow_ell]
        rw [Finset.sum_filter (p := fun j => E j = E j₀), Finset.mul_sum]
        refine Finset.sum_congr rfl fun j hj => ?_
        have hw := hE j (mem_filter.1 hj).1 (mem_filter.1 hj).2
        have hw0 := hE j₀ (mem_filter.1 hj₀).1 (mem_filter.1 hj₀).2
        by_cases hjj : E j = E j₀
        · simp [hjj, mul_comm]
        · have : ¬ (Q : ℤ) ∣ E j + -E j₀ := by
            rintro ⟨k, hk⟩
            have hk' : E j - E j₀ = Q * k := by linarith
            have hQpos : (0 : ℤ) < Q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne Q)
            rcases lt_trichotomy k 0 with h1 | h1 | h1
            · nlinarith
            · subst h1; apply hjj; linarith
            · nlinarith
          simp [this, hjj]
      have hzero : ∑ n ∈ range Q, (∑ j ∈ J', c j * (zeta Q ^ n) ^ E j) *
          (zeta Q ^ n) ^ (-E j₀) = 0 :=
        Finset.sum_eq_zero fun n _ => by rw [← hJ', h n, zero_mul]
      rw [hzero] at key
      exact (mul_eq_zero.1 key.symm).resolve_left hQ
    · push_neg at he
      rw [Finset.filter_false_of_mem (fun j hj => he j hj), Finset.sum_empty]
  rw [hJ', ← Finset.sum_fiberwise_of_maps_to (t := J'.image E) (g := E)
    (fun j hj => mem_image_of_mem E hj)]
  refine Finset.sum_eq_zero fun e _ => ?_
  rw [Finset.sum_congr rfl fun j hj => by rw [(mem_filter.1 hj).2], ← Finset.sum_mul, hclass e,
    zero_mul]

end Circle.OGrid
