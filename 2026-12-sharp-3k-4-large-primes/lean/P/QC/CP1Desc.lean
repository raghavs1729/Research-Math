import Mathlib

/-!
# QC/CP1Desc — Galois descent for the common kernel of a Galois-stable family of linear forms

If a `Gal(L/K)`-stable finite family `S` of linear forms on `L^p` has no nonzero common zero in `K^p`, then it has
rank `p`: some `p` of the forms have nonzero determinant (`w3-orbit.tex` l.229: "choose `p_H` independent inactive
forms").
-/

namespace Circle.QC2.CP1

/-- A Galois-stable family of linear forms with no nonzero common zero over `K` has no nonzero common zero over
`L` (minimal-support descent). -/
theorem common_kernel_trivial {K L : Type*} [Field K] [Field L] [Algebra K L] [IsGalois K L] {p n : ℕ}
    (f : Fin n → Fin p → L) (S : Finset (Fin n))
    (hS : ∀ σ : L ≃ₐ[K] L, ∀ s ∈ S, ∃ s' ∈ S, ∀ j, σ (f s j) = f s' j)
    (hker : ∀ v : Fin p → K, (∀ s ∈ S, ∑ j, f s j * algebraMap K L (v j) = 0) → v = 0)
    (v : Fin p → L) (hv : ∀ s ∈ S, ∑ j, f s j * v j = 0) : v = 0 := by
  classical
  induction' h : (Finset.univ.filter (fun j => v j ≠ 0)).card using Nat.strong_induction_on
    with k ih generalizing v
  by_contra hne
  obtain ⟨j₀, hj₀⟩ : ∃ j, v j ≠ 0 := by
    by_contra hcon; push Not at hcon; exact hne (funext hcon)
  set u : Fin p → L := fun j => (v j₀)⁻¹ * v j with hu
  have hu0 : u j₀ = 1 := inv_mul_cancel₀ hj₀
  have huW : ∀ s ∈ S, ∑ j, f s j * u j = 0 := by
    intro s hs
    have : ∑ j, f s j * u j = (v j₀)⁻¹ * ∑ j, f s j * v j := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => ?_; simp only [hu]; ring
    rw [this, hv s hs, mul_zero]
  have hfix : ∀ σ : L ≃ₐ[K] L, ∀ j, σ (u j) = u j := by
    intro σ j
    have hw : (fun j => σ (u j) - u j) = 0 := by
      refine ih _ ?_ _ ?_ rfl
      · rw [← h]
        apply Finset.card_lt_card
        rw [Finset.ssubset_iff_of_subset]
        · exact ⟨j₀, by simp [hj₀], by simp [hu0]⟩
        · intro j
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          intro hj hvj
          apply hj
          simp [hu, hvj]
      · intro s hs
        obtain ⟨s', hs', hs'e⟩ := hS σ.symm s hs
        have e : ∀ j, f s j = σ (f s' j) := fun j => by rw [← hs'e j]; simp
        have : ∑ j, f s j * σ (u j) = σ (∑ j, f s' j * u j) := by
          rw [map_sum]; refine Finset.sum_congr rfl fun j _ => ?_; rw [e j, ← map_mul]
        simp only [mul_sub, Finset.sum_sub_distrib]
        rw [this, huW s' hs', huW s hs, map_zero, sub_zero]
    exact sub_eq_zero.mp (congrFun hw j)
  have hrange : ∀ j, ∃ c : K, algebraMap K L c = u j := fun j =>
    (InfiniteGalois.mem_range_algebraMap_iff_fixed (u j)).mpr fun σ => hfix σ j
  choose u₀ hu₀ using hrange
  have h0 := hker u₀ (by intro s hs; simp only [hu₀]; exact huW s hs)
  have h1 : algebraMap K L (u₀ j₀) = 1 := by rw [hu₀, hu0]
  rw [h0] at h1
  simp at h1

theorem exists_tuple_det_ne {K L : Type*} [Field K] [Field L] [Algebra K L] [IsGalois K L] {p n : ℕ}
    (f : Fin n → Fin p → L) (S : Finset (Fin n))
    (hS : ∀ σ : L ≃ₐ[K] L, ∀ s ∈ S, ∃ s' ∈ S, ∀ j, σ (f s j) = f s' j)
    (hker : ∀ v : Fin p → K, (∀ s ∈ S, ∑ j, f s j * algebraMap K L (v j) = 0) → v = 0) :
    ∃ t : Fin p → Fin n, (∀ i, t i ∈ S) ∧ (Matrix.of fun i j => f (t i) j).det ≠ 0 := by
  classical
  have hW := common_kernel_trivial f S hS hker
  set R : Set (Fin p → L) := (fun s => f s) '' (S : Set (Fin n)) with hR
  have htop : Submodule.span L R = ⊤ := by
    by_contra hne
    obtain ⟨φ, hφ, hle⟩ := Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.mpr hne)
    apply hφ
    have hv := hW (fun j => φ (fun i => if j = i then 1 else 0)) (by
      intro s hs
      have := φ.pi_apply_eq_sum_univ (f s)
      simp only [smul_eq_mul] at this
      rw [← this]
      exact hle (Submodule.subset_span ⟨s, hs, rfl⟩))
    refine LinearMap.ext fun x => ?_
    rw [φ.pi_apply_eq_sum_univ x]
    simp only [LinearMap.zero_apply]
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [show φ (fun i => if j = i then 1 else 0) = 0 from congrFun hv j, smul_zero]
  obtain ⟨g, hgR, -, hgli⟩ := Submodule.exists_fun_fin_finrank_span_eq L R
  have hfr : Module.finrank L (Submodule.span L R) = p := by
    rw [htop, finrank_top]; simp
  have hg' : ∀ i : Fin p, ∃ s, s ∈ S ∧ f s = g (Fin.cast hfr.symm i) := fun i => by
    obtain ⟨s, hs, hse⟩ := hgR (Fin.cast hfr.symm i)
    exact ⟨s, hs, hse⟩
  choose t htS ht using hg'
  refine ⟨t, htS, ?_⟩
  have hli : LinearIndependent L (Matrix.of fun i j => f (t i) j).row := by
    have : (Matrix.of fun i j => f (t i) j).row = g ∘ Fin.cast hfr.symm := by
      funext i; exact ht i
    rw [this]
    exact hgli.comp _ (Fin.cast_injective _)
  have hunit := Matrix.linearIndependent_row_iff_isUnit.mp hli
  exact ((Matrix.isUnit_iff_isUnit_det _).mp hunit).ne_zero

end Circle.QC2.CP1
