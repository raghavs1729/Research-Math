import P.LibBundle.Core

/-!
# LibBundle/Laurent — Laurent windows as polynomials

Copies (same bodies) of the window definitions of `QB/Q38Bundle` (`LaurentOn`, `winIdx`, `winEval`), so
that this file needs only Mathlib; they agree with the originals by `rfl`.
-/

open Polynomial Matrix

noncomputable section

namespace LibBundle

/-- `g` is, on `ℂ^×`, a Laurent polynomial with exponents in `[a, b]` (copy of `QB.LaurentOn`) -/
def LaurentOn (g : ℂ → ℂ) (a b : ℤ) : Prop :=
  ∃ c : ℤ → ℂ, ∀ t : ℂ, t ≠ 0 → g t = ∑ k ∈ Finset.Icc a b, c k * t ^ k

/-- window index set (copy of `QB.winIdx`) -/
def winIdx {ι : Type} [Fintype ι] (lo hi : ι → ℤ) : Finset (Σ _ : ι, ℤ) :=
  Finset.univ.sigma fun i => Finset.Icc (lo i) (hi i)

/-- copy of `QB.winEval` -/
def winEval {ι : Type} [Fintype ι] {lo hi : ι → ℤ} (y : winIdx lo hi → ℂ) (t : ℂ) : ι → ℂ :=
  fun i => ∑ u ∈ (Finset.Icc (lo i) (hi i)).attach,
    y ⟨⟨i, u.1⟩, Finset.mem_sigma.2 ⟨Finset.mem_univ i, u.2⟩⟩ * t ^ u.1

/-- a Laurent polynomial on `[a, b]` is `t^a P(t)` with `P` a polynomial of degree `≤ b − a` -/
theorem laurent_poly {g : ℂ → ℂ} {a b : ℤ} (h : LaurentOn g a b) :
    ∃ P : ℂ[X], (∀ t : ℂ, t ≠ 0 → g t = t ^ a * P.eval t) ∧
      (P ≠ 0 → (P.natDegree : ℤ) ≤ b - a) := by
  obtain ⟨c, hc⟩ := h
  refine ⟨∑ k ∈ Finset.Icc a b, C (c k) * X ^ (k - a).toNat, fun t ht => ?_, fun hP => ?_⟩
  · rw [hc t ht, eval_finsetSum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hk' := (Finset.mem_Icc.mp hk).1
    rw [eval_mul, eval_C, eval_pow, eval_X, mul_left_comm, ← zpow_natCast,
      ← zpow_add₀ ht, Int.toNat_of_nonneg (by omega)]
    congr 2
    ring
  · have hne : (Finset.Icc a b).Nonempty := by
      by_contra h0
      apply hP
      rw [Finset.not_nonempty_iff_eq_empty.mp h0, Finset.sum_empty]
    have hab : a ≤ b := by
      obtain ⟨k, hk⟩ := hne
      exact (Finset.mem_Icc.mp hk).1.trans (Finset.mem_Icc.mp hk).2
    have : (∑ k ∈ Finset.Icc a b, C (c k) * X ^ (k - a).toNat).natDegree ≤ (b - a).toNat := by
      refine natDegree_sum_le_of_forall_le _ _ fun k hk => ?_
      refine (natDegree_C_mul_le _ _).trans ((natDegree_X_pow_le _).trans ?_)
      have := Finset.mem_Icc.mp hk
      omega
    omega

/-- the window sum of the coefficients of `q` (degree `≤ hi − lo`) is `t^{lo} q(t)` -/
theorem window_sum (q : ℂ[X]) (lo hi : ℤ) (hq : q ≠ 0 → (q.natDegree : ℤ) ≤ hi - lo) {t : ℂ}
    (ht : t ≠ 0) :
    ∑ u ∈ Finset.Icc lo hi, q.coeff (u - lo).toNat * t ^ u = t ^ lo * q.eval t := by
  by_cases hq0 : q = 0
  · simp [hq0]
  have hd := hq hq0
  set N := (hi - lo + 1).toNat with hN
  have hlt : q.natDegree < N := by omega
  rw [eval_eq_sum_range' hlt, Finset.mul_sum]
  refine Finset.sum_nbij' (fun u => (u - lo).toNat) (fun k => lo + k) ?_ ?_ ?_ ?_ ?_
  · intro u hu
    have := Finset.mem_Icc.mp hu
    simp only [Finset.mem_range]; omega
  · intro k hk
    have := Finset.mem_range.mp hk
    simp only [Finset.mem_Icc]; omega
  · intro u hu
    have := Finset.mem_Icc.mp hu
    show lo + ((u - lo).toNat : ℤ) = u
    omega
  · intro k _
    show (lo + (k : ℤ) - lo).toNat = k
    omega
  · intro u hu
    have := (Finset.mem_Icc.mp hu).1
    rw [mul_left_comm, ← zpow_natCast, ← zpow_add₀ ht, Int.toNat_of_nonneg (by omega)]
    congr 2
    ring

end LibBundle
