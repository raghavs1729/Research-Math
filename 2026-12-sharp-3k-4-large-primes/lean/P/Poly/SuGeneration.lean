import Mathlib

/-!
# M12: bracket generation of `su` (quarter/unitary.md l.120–136)

"The two Lie algebras together contain the skew-Hermitian matrices `u e* − e u*`, `i(u e* + e u*)` for `u`
perpendicular to `e` … Taking brackets for vectors of an orthonormal basis gives the off-diagonal generators
between those vectors and all traceless diagonal generators."

In an orthonormal basis with `e = e₀`: a real subspace `L` of `b × b` complex matrices closed under the
commutator and containing `E₀ₖ − Eₖ₀` and `i(E₀ₖ + Eₖ₀)` for all `k ≠ 0` contains every traceless
skew-Hermitian matrix (`mem_of_skewHermitian`), i.e. `L ⊇ su(b)`.
-/

open Matrix

namespace CirclePlan.Poly

variable {b : ℕ}

/-- the matrix unit `E_{jk}` -/
noncomputable abbrev E (j k : Fin (b + 1)) : Matrix (Fin (b + 1)) (Fin (b + 1)) ℂ := single j k 1

theorem sum_single_ite_apply {n : ℕ} (f : Fin n → Fin n → ℂ) (P : Fin n → Fin n → Prop)
    [DecidableRel P] (a c : Fin n) :
    (∑ j, ∑ k, if P j k then (0 : Matrix (Fin n) (Fin n) ℂ) else single j k (f j k)) a c =
      if P a c then 0 else f a c := by
  rw [Matrix.sum_apply, Finset.sum_eq_single a]
  · rw [Matrix.sum_apply, Finset.sum_eq_single c]
    · split_ifs <;> simp
    · intro k _ hk
      split_ifs <;> simp [hk]
    · simp
  · intro j _ hj
    rw [Matrix.sum_apply]
    refine Finset.sum_eq_zero fun k _ => ?_
    split_ifs <;> simp [hj]
  · simp

section Gen

variable (L : Submodule ℝ (Matrix (Fin (b + 1)) (Fin (b + 1)) ℂ))
  (hL : ∀ X ∈ L, ∀ Y ∈ L, X * Y - Y * X ∈ L)
  (hA : ∀ k, k ≠ 0 → E 0 k - E k 0 ∈ L)
  (hB : ∀ k, k ≠ 0 → Complex.I • (E 0 k + E k 0) ∈ L)
include hL hA hB

omit hB in
theorem gen_anti {j k : Fin (b + 1)} (hjk : j ≠ k) : E j k - E k j ∈ L := by
  by_cases hj : j = 0
  · subst hj; exact hA k hjk.symm
  by_cases hk : k = 0
  · subst hk
    have := L.neg_mem (hA j hj)
    rwa [neg_sub] at this
  have key : E j k - E k j = -((E 0 j - E j 0) * (E 0 k - E k 0) - (E 0 k - E k 0) * (E 0 j - E j 0)) := by
    simp [sub_mul, mul_sub, hj, hk, hjk, Ne.symm hj, Ne.symm hk, Ne.symm hjk]
    abel
  rw [key]
  exact L.neg_mem (hL _ (hA j hj) _ (hA k hk))

theorem gen_sym {j k : Fin (b + 1)} (hjk : j ≠ k) : Complex.I • (E j k + E k j) ∈ L := by
  by_cases hj : j = 0
  · subst hj; exact hB k hjk.symm
  by_cases hk : k = 0
  · subst hk
    rw [add_comm (E j 0)]; exact hB j hj
  have key : Complex.I • (E j k + E k j) =
      -((E 0 j - E j 0) * (Complex.I • (E 0 k + E k 0)) -
        (Complex.I • (E 0 k + E k 0)) * (E 0 j - E j 0)) := by
    simp [sub_mul, mul_sub, add_mul, mul_add, hj, hk, hjk, Ne.symm hj, Ne.symm hk, Ne.symm hjk,
      smul_add]
    abel
  rw [key]
  exact L.neg_mem (hL _ (hA j hj) _ (hB k hk))

theorem gen_diag {k : Fin (b + 1)} : Complex.I • (E k k - E 0 0) ∈ L := by
  by_cases hk : k = 0
  · subst hk; simp
  have key : Complex.I • (E k k - E 0 0) =
      -(1 / 2 : ℝ) • ((E 0 k - E k 0) * (Complex.I • (E 0 k + E k 0)) -
        (Complex.I • (E 0 k + E k 0)) * (E 0 k - E k 0)) := by
    simp [sub_mul, mul_sub, add_mul, mul_add, hk, Ne.symm hk, smul_add, smul_sub]
    refine Matrix.ext fun a c => ?_
    simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.neg_apply, Matrix.single_apply]
    split_ifs <;> ring
  rw [key]
  exact L.smul_mem _ (hL _ (hA k hk) _ (hB k hk))

theorem mem_of_skewHermitian (X : Matrix (Fin (b + 1)) (Fin (b + 1)) ℂ) (hX : Xᴴ = -X)
    (htr : X.trace = 0) : X ∈ L := by
  have hent : ∀ j k, X k j = -star (X j k) := fun j k => by
    have := congrFun (congrFun hX j) k
    rw [conjTranspose_apply, Matrix.neg_apply] at this
    have h2 := congrArg star this
    rwa [star_star, star_neg] at h2
  have hdiag : ∀ j, X j j = Complex.I * ((X j j).im : ℂ) := fun j => by
    have h := hent j j
    apply Complex.ext
    · have := congrArg Complex.re h
      simp at this ⊢; linarith
    · simp
  -- off-diagonal pairs
  have hT : ∀ j k, j ≠ k → single j k (X j k) + single k j (X k j) ∈ L := by
    intro j k hjk
    have key : single j k (X j k) + single k j (X k j) =
        (X j k).re • (E j k - E k j) + (X j k).im • (Complex.I • (E j k + E k j)) := by
      refine Matrix.ext fun a c => ?_
      simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.single_apply, hent j k]
      split_ifs <;> apply Complex.ext <;> simp <;> ring
    rw [key]
    exact L.add_mem (L.smul_mem _ (gen_anti L hL hA hjk)) (L.smul_mem _ (gen_sym L hL hA hB hjk))
  set O : Matrix (Fin (b + 1)) (Fin (b + 1)) ℂ :=
    ∑ j, ∑ k, if j = k then 0 else single j k (X j k)
  set D : Matrix (Fin (b + 1)) (Fin (b + 1)) ℂ :=
    ∑ j, ∑ k, if j ≠ k then 0 else single j k (X j k)
  have hXDO : X = D + O := by
    refine Matrix.ext fun a c => ?_
    rw [Matrix.add_apply,
      show D a c = _ from sum_single_ite_apply (fun j k => X j k) (fun j k => j ≠ k) a c,
      show O a c = _ from sum_single_ite_apply (fun j k => X j k) (fun j k => j = k) a c]
    by_cases hac : a = c <;> simp [hac]
  have hO : (2 : ℝ) • O = ∑ j, ∑ k, if j = k then 0 else
      (single j k (X j k) + single k j (X k j)) := by
    have hsplit : (∑ j, ∑ k, if j = k then (0 : Matrix (Fin (b + 1)) (Fin (b + 1)) ℂ) else
        (single j k (X j k) + single k j (X k j))) =
        O + ∑ k, ∑ j, if k = j then 0 else single k j (X k j) := by
      rw [Finset.sum_comm (f := fun k j => if k = j then (0 : Matrix (Fin (b + 1)) (Fin (b + 1)) ℂ)
        else single k j (X k j))]
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      by_cases hjk : j = k
      · simp [hjk]
      · simp [hjk, Ne.symm hjk]
    rw [hsplit, two_smul]
  have hD : D = ∑ j, (X j j).im • (Complex.I • (E j j - E 0 0)) := by
    refine Matrix.ext fun a c => ?_
    rw [show D a c = _ from sum_single_ite_apply (fun j k => X j k) (fun j k => j ≠ k) a c,
      Matrix.sum_apply]
    simp only [Matrix.smul_apply, Matrix.sub_apply, single_apply, smul_sub]
    have htr' : ∑ x, (X x x).im • Complex.I = 0 := by
      rw [← htr, Matrix.trace]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Complex.real_smul, mul_comm, Matrix.diag_apply]
      exact (hdiag x).symm
    rw [Finset.sum_sub_distrib]
    by_cases hac : a = c
    · subst hac
      have h1 : ∑ x, (X x x).im • Complex.I • (if x = a ∧ x = a then (1 : ℂ) else 0) =
          (X a a).im • Complex.I := by
        rw [Finset.sum_eq_single a (fun x _ hx => by simp [hx]) (by simp)]
        simp
      have h2 : ∑ x, (X x x).im • Complex.I • (if (0 : Fin (b + 1)) = a ∧ 0 = a then (1 : ℂ) else 0) = 0 := by
        split_ifs
        · simpa using htr'
        · simp
      rw [h1, h2, sub_zero, Complex.real_smul, mul_comm]
      simp only [ne_eq, not_true_eq_false, ite_false]
      exact hdiag a
    · have h1 : ∀ x : Fin (b + 1), ¬ (x = a ∧ x = c) := fun x h => hac (h.1 ▸ h.2)
      simp [h1, hac]
  rw [hXDO]
  refine L.add_mem ?_ ?_
  · rw [hD]
    exact L.sum_mem fun j _ => L.smul_mem _ (gen_diag L hL hA hB)
  · have h2 : O = (1 / 2 : ℝ) • ((2 : ℝ) • O) := by rw [smul_smul]; norm_num
    rw [h2, hO]
    refine L.smul_mem _ (L.sum_mem fun j _ => L.sum_mem fun k _ => ?_)
    split_ifs with hjk
    · exact L.zero_mem
    · exact hT j k hjk

end Gen

end CirclePlan.Poly
