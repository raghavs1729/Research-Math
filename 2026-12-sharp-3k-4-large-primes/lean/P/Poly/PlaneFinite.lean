import P.Poly.PlaneSubgroup

/-!
# M12 case (F): if `1` is isolated in `H`, then `H` and `K` are finite

`finite_detOneUV`: `H = closureUV a a' ∩ SU` compact with `1` isolated is finite (translates of a neighbourhood
of `1`). `finite_closureUV`: if moreover `det^4 = 1` on `K = closureUV a a'`, then `K` is finite (each det
fibre is a translate of a subset of `H`).
-/

open Matrix Filter Topology

namespace CirclePlan.Poly

attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra

variable {b : ℕ} (a a' : unitary (Matrix (Fin b) (Fin b) ℂ))

theorem exists_isolating_nhd
    (h : ¬ ∃ g : ℕ → Matrix (Fin b) (Fin b) ℂ, (∀ n, g n ∈ detOneUV a a') ∧ Tendsto g atTop (𝓝 1) ∧
      ∀ n, g n ≠ 1) :
    ∃ V : Set (Matrix (Fin b) (Fin b) ℂ), IsOpen V ∧ (1 : Matrix (Fin b) (Fin b) ℂ) ∈ V ∧
      V ∩ detOneUV a a' = {1} := by
  by_contra hV
  apply h
  have hball : ∀ n : ℕ, ∃ x ∈ detOneUV a a', dist x 1 < 1 / ((n : ℝ) + 1) ∧ x ≠ 1 := by
    intro n
    by_contra hn
    push Not at hn
    apply hV
    refine ⟨Metric.ball 1 (1 / ((n : ℝ) + 1)), Metric.isOpen_ball, Metric.mem_ball_self (by positivity), ?_⟩
    ext x
    simp only [Set.mem_inter_iff, Metric.mem_ball, Set.mem_singleton_iff]
    constructor
    · rintro ⟨h1, h2⟩; exact hn x h2 h1
    · rintro rfl; exact ⟨by simp; positivity, one_mem_detOneUV a a'⟩
  choose g hgH hgd hgne using hball
  refine ⟨g, hgH, ?_, hgne⟩
  have : Tendsto g atTop (@nhds _ UniformSpace.toTopologicalSpace 1) :=
    tendsto_iff_dist_tendsto_zero.mpr
      (squeeze_zero (fun n => dist_nonneg) (fun n => (hgd n).le) tendsto_one_div_add_atTop_nhds_zero_nat)
  exact this

theorem finite_detOneUV
    (h : ¬ ∃ g : ℕ → Matrix (Fin b) (Fin b) ℂ, (∀ n, g n ∈ detOneUV a a') ∧ Tendsto g atTop (𝓝 1) ∧
      ∀ n, g n ≠ 1) : (detOneUV a a').Finite := by
  obtain ⟨V, hVo, hV1, hVH⟩ := exists_isolating_nhd a a' h
  have hHu : detOneUV a a' ⊆ unitary (Matrix (Fin b) (Fin b) ℂ) := fun x hx =>
    closureUV_subset_unitary a a' hx.1
  have hcpt : IsCompact (detOneUV a a') :=
    Matrix.isCompact_unitary.of_isClosed_subset (isClosed_detOneUV a a') hHu
  refine hcpt.finite (isDiscrete_iff_forall_mem_exists_isOpen.mpr fun y hy => ?_)
  refine ⟨(fun x => star y * x) ⁻¹' V, hVo.preimage (continuous_const.mul continuous_id), ?_⟩
  have hyu := hHu hy
  ext x
  simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff]
  constructor
  · rintro ⟨hxV, hxH⟩
    have hys : star y ∈ detOneUV a a' := inv_mem_detOneUV a a' (unitOfUnitary y hyu) hy
    have hm : star y * x ∈ V ∩ detOneUV a a' := ⟨hxV, mul_mem_detOneUV a a' _ hys _ hxH⟩
    rw [hVH] at hm
    have h1 : star y * x = 1 := hm
    calc x = (y * star y) * x := by rw [Matrix.mem_unitaryGroup_iff.mp hyu, one_mul]
      _ = y := by rw [mul_assoc, h1, mul_one]
  · rintro rfl
    exact ⟨by rw [Matrix.mem_unitaryGroup_iff'.mp hyu]; exact hV1, hy⟩

theorem finite_closureUV (hH : (detOneUV a a').Finite)
    (hdet : ∀ g ∈ closureUV a a', g.det ^ 4 = 1) : (closureUV a a').Finite := by
  have hD : {d : ℂ | d ^ 4 = 1}.Finite :=
    (Polynomial.nthRoots 4 (1 : ℂ)).toFinset.finite_toSet.subset fun d hd => by
      simp only [Set.mem_ofPred_eq] at hd
      simp [Polynomial.mem_nthRoots, hd]
  have hsub : closureUV a a' ⊆ ⋃ d ∈ {d : ℂ | d ^ 4 = 1}, {g | g ∈ closureUV a a' ∧ g.det = d} :=
    fun g hg => Set.mem_biUnion (hdet g hg) ⟨hg, rfl⟩
  refine (hD.biUnion fun d _ => ?_).subset hsub
  by_cases hne : ∃ g₀, g₀ ∈ closureUV a a' ∧ g₀.det = d
  · obtain ⟨g₀, hg₀K, hg₀d⟩ := hne
    have hg₀u := closureUV_subset_unitary a a' hg₀K
    refine (hH.image (fun x => g₀ * x)).subset ?_
    rintro g ⟨hgK, hgd⟩
    refine ⟨star g₀ * g, ⟨mul_mem_closureUV a a' _
      (inv_mem_closureUV a a' (unitOfUnitary g₀ hg₀u) hg₀K) _ hgK, ?_⟩, ?_⟩
    · have h1 : (star g₀).det * g₀.det = 1 := by
        rw [← det_mul, Matrix.mem_unitaryGroup_iff'.mp hg₀u, det_one]
      rw [det_mul, hgd, ← hg₀d, h1]
    · show g₀ * (star g₀ * g) = g
      rw [← mul_assoc, Matrix.mem_unitaryGroup_iff.mp hg₀u, one_mul]
  · push Not at hne
    refine Set.finite_empty.subset ?_
    rintro g ⟨hgK, hgd⟩
    exact hne g hgK hgd

end CirclePlan.Poly
