import P.S3.Block
import P.Fuchs.GenRank
import Mathlib.Topology.Algebra.MvPolynomial
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv

/-!
# Nonsingular principal blocks; density of generic sets (B3.1)

* `exists_principal_det_ne_zero`: a skew matrix of rank `r` over a field has a nonsingular principal
  `r × r` block (rows of a maximal independent family, transposed by skewness);
* `dense_eval_ne_zero`: over `ℂ`, the complement of the zero set of a nonzero polynomial in finitely
  many variables is dense (a polynomial vanishing on a box with infinite sides is zero,
  `MvPolynomial.funext_set`).
-/

open Matrix

noncomputable section

namespace S3

section Principal

variable {K : Type*} [Field K] {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem det_submatrix_rows_ne_zero (M : Matrix ι ι K) (hM : ∀ a b, M b a = -M a b) {r : ℕ}
    (rows : Fin r → ι) (hli : LinearIndependent K (fun k => M (rows k))) (hr : M.rank = r) :
    (M.submatrix rows rows).det ≠ 0 := by
  classical
  set R : Matrix (Fin r) ι K := M.submatrix rows id
  have hR : R.rank = r := by
    rw [← finrank_span_range_row]
    exact (finrank_span_eq_card hli).trans (Fintype.card_fin r)
  -- `ker M = ker R`
  have hker : LinearMap.ker M.mulVecLin = LinearMap.ker R.mulVecLin := by
    refine Submodule.eq_of_le_of_finrank_eq (fun x hx => ?_) ?_
    · rw [LinearMap.mem_ker, mulVecLin_apply] at hx ⊢
      funext k; simp only [R, Pi.zero_apply]
      have := congrFun hx (rows k)
      simpa [mulVec, dotProduct] using this
    · have h1 := LinearMap.finrank_range_add_finrank_ker M.mulVecLin
      have h2 := LinearMap.finrank_range_add_finrank_ker R.mulVecLin
      rw [finrank_range_mulVecLin] at h1 h2
      rw [hr] at h1; rw [hR] at h2
      omega
  intro h0
  obtain ⟨y, hy0, hy⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h0
  -- extend `y` by zero
  set x : ι → K := fun a => ∑ k, if rows k = a then y k else 0
  have hxR : R *ᵥ x = 0 := by
    funext k
    have := congrFun hy k
    simp only [mulVec, dotProduct, submatrix_apply, Pi.zero_apply] at this ⊢
    simp only [R, submatrix_apply, id, x, Finset.mul_sum, mul_ite, mul_zero]
    rw [Finset.sum_comm]
    simpa [Finset.sum_ite_eq'] using this
  have hxM : M *ᵥ x = 0 := by
    have : x ∈ LinearMap.ker R.mulVecLin := by rw [LinearMap.mem_ker, mulVecLin_apply]; exact hxR
    rw [← hker, LinearMap.mem_ker, mulVecLin_apply] at this
    exact this
  -- the row combination vanishes
  have hcomb : ∑ k, y k • M (rows k) = 0 := by
    funext b
    have := congrFun hxM b
    simp only [mulVec, dotProduct, x, Finset.mul_sum, mul_ite, mul_zero, Pi.zero_apply] at this
    rw [Finset.sum_comm] at this
    simp only [Finset.sum_ite_eq, Finset.mem_univ, ite_true] at this
    rw [Finset.sum_apply]
    simp only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
    have e : ∀ k, y k * M (rows k) b = -(M b (rows k) * y k) := fun k => by rw [hM]; ring
    simp only [e, Finset.sum_neg_distrib, this, neg_zero]
  exact hy0 (funext fun k => (Fintype.linearIndependent_iff.mp hli) y hcomb k)

/-- a skew matrix of rank `r` has a nonsingular principal block of size `r` -/
theorem exists_principal_det_ne_zero (M : Matrix ι ι K) (hM : ∀ a b, M b a = -M a b) :
    ∃ J : Finset ι, J.card = M.rank ∧ (blkA J M).det ≠ 0 := by
  classical
  obtain ⟨rows, hli⟩ := Fuchs.exists_linearIndependent_rows M M.rank le_rfl
  have hinj : Function.Injective rows := fun k l h => hli.injective (by simp [h])
  have hdet := det_submatrix_rows_ne_zero M hM rows hli rfl
  set J := Finset.univ.map ⟨rows, hinj⟩
  have hmem : ∀ k, rows k ∈ J := fun k => by simp [J]
  set e : Fin M.rank ≃ J := Equiv.ofBijective (fun k => ⟨rows k, hmem k⟩)
    ⟨fun k l h => hinj (congrArg Subtype.val h), fun a => by
      obtain ⟨k, -, hk⟩ := Finset.mem_map.mp a.2
      exact ⟨k, Subtype.ext hk⟩⟩
  refine ⟨J, by simp [J], ?_⟩
  have : M.submatrix rows rows = (blkA J M).submatrix e e := by ext k l; rfl
  rwa [this, det_submatrix_equiv_self] at hdet

end Principal

section Dense

variable {σ : Type*} [Fintype σ]

theorem dense_eval_ne_zero {q : MvPolynomial σ ℂ} (hq : q ≠ 0) :
    Dense {x : σ → ℂ | MvPolynomial.eval x q ≠ 0} := by
  rw [Metric.dense_iff]
  intro x r hr
  by_contra h
  rw [Set.not_nonempty_iff_eq_empty] at h
  apply hq
  have hinf : ∀ i, (Metric.ball (x i) r).Infinite := fun i => by
    have : Set.Infinite ((fun s : ℝ => x i + (s : ℂ)) '' Set.Ioo 0 r) :=
      (Set.Ioo_infinite hr).image (fun s _ t _ h => by simpa using h)
    refine this.mono ?_
    rintro _ ⟨s, hs, rfl⟩
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, Complex.norm_real,
      Real.norm_of_nonneg hs.1.le]
    exact hs.2
  refine MvPolynomial.funext_set (fun i => Metric.ball (x i) r) hinf fun y hy => ?_
  rw [map_zero]
  by_contra hne
  have hyb : y ∈ Metric.ball x r := by
    rw [Metric.mem_ball, dist_pi_lt_iff hr]
    exact fun i => hy i (Set.mem_univ i)
  have : y ∈ Metric.ball x r ∩ {x | MvPolynomial.eval x q ≠ 0} := ⟨hyb, hne⟩
  rw [h] at this
  exact this

end Dense

end S3
