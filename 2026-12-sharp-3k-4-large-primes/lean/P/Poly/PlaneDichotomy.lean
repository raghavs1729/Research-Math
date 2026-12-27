import P.Poly.PlaneHalf
import P.Poly.PlaneFinite

/-!
# M12 Steps 2–3: the dichotomy for two quarter reflections

For unit vectors `v, v'` with `R_v, R_{v'}` in `closureUV U V`, `⟨v, v'⟩ ≠ 0` and `v'` not a multiple of `v`:
either some plane `W` has `SuIn 𝔤 W` (case (I), `suIn_of_nonisolated`), or `|⟨v, v'⟩|² = 1/2`
(case (F), `c_half_of_finite`). The orthonormal frames `(v, w)`, `(v', w')` of `span{v, v'}` are built in
`exists_frames`.
-/

open Matrix Filter Topology

namespace CirclePlan.Poly

attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra

variable {b : ℕ}

/-- two orthonormal bases of the same plane have the same projection -/
theorem prPlane_eq_of_mem {x y x' y' : Fin b → ℂ} (hxx : star x ⬝ᵥ x = 1) (hyy : star y ⬝ᵥ y = 1)
    (hxy : star x ⬝ᵥ y = 0) (hx'x' : star x' ⬝ᵥ x' = 1) (hy'y' : star y' ⬝ᵥ y' = 1)
    (hx'y' : star x' ⬝ᵥ y' = 0) (hx' : x' ∈ Submodule.span ℂ {x, y})
    (hy' : y' ∈ Submodule.span ℂ {x, y}) : prPlane x' y' = prPlane x y := by
  have hspan : Submodule.span ℂ {x', y'} = Submodule.span ℂ {x, y} :=
    span_pair_eq _ (finrank_span_pair hxx hyy hxy) hx' hy' hx'x' hy'y' hx'y'
  rw [Matrix.ext_iff_mulVec]
  intro z
  have hPz : prPlane x y *ᵥ z ∈ Submodule.span ℂ {x', y'} := hspan ▸ prPlane_mulVec_mem x y z
  have h1 : prPlane x' y' *ᵥ (prPlane x y *ᵥ z) = prPlane x y *ᵥ z :=
    prPlane_mulVec_of_mem x' y' hx'x' hy'y' hx'y' (orth_symm hx'y') hPz
  have hyx := orth_symm hxy
  have hdx : star x ⬝ᵥ (z - prPlane x y *ᵥ z) = 0 := by
    simp only [prPlane, add_mulVec, vecMulVec_mulVec, op_smul_eq_smul, dotProduct_sub, dotProduct_add,
      dotProduct_smul, hxx, hxy, smul_eq_mul]; ring
  have hdy : star y ⬝ᵥ (z - prPlane x y *ᵥ z) = 0 := by
    simp only [prPlane, add_mulVec, vecMulVec_mulVec, op_smul_eq_smul, dotProduct_sub, dotProduct_add,
      dotProduct_smul, hyy, hyx, smul_eq_mul]; ring
  have horth : ∀ e ∈ Submodule.span ℂ {x, y}, star e ⬝ᵥ (z - prPlane x y *ᵥ z) = 0 := by
    intro e he
    rw [expand_pair hxx hyy hxy he, star_add, star_smul, star_smul, add_dotProduct, smul_dotProduct,
      smul_dotProduct, hdx, hdy]
    simp
  have h2 : prPlane x' y' *ᵥ (z - prPlane x y *ᵥ z) = 0 := by
    rw [prPlane, add_mulVec, vecMulVec_mulVec, vecMulVec_mulVec, horth x' hx', horth y' hy']
    simp
  calc prPlane x' y' *ᵥ z
      = prPlane x' y' *ᵥ (prPlane x y *ᵥ z) + prPlane x' y' *ᵥ (z - prPlane x y *ᵥ z) := by
        rw [← mulVec_add, add_sub_cancel]
    _ = prPlane x y *ᵥ z := by rw [h1, h2, add_zero]

/-- the unit vector `c (v' − ⟨v, v'⟩ v)` orthogonal to `v` -/
theorem exists_orth_unit {v v' : Fin b → ℂ} (hvv : star v ⬝ᵥ v = 1)
    (hne : v' - (star v ⬝ᵥ v') • v ≠ 0) :
    ∃ w : Fin b → ℂ, star w ⬝ᵥ w = 1 ∧ star v ⬝ᵥ w = 0 ∧ star w ⬝ᵥ v' ≠ 0 ∧
      v' = (star v ⬝ᵥ v') • v + (star w ⬝ᵥ v') • w := by
  obtain ⟨c, hc0, hcw⟩ := exists_unit_smul hne
  obtain ⟨w, hw⟩ : ∃ w, w = c • (v' - (star v ⬝ᵥ v') • v) := ⟨_, rfl⟩
  rw [← hw] at hcw
  have hvw : star v ⬝ᵥ w = 0 := by
    rw [hw, dotProduct_smul, dotProduct_sub, dotProduct_smul, hvv]; simp
  have hwv : star w ⬝ᵥ v = 0 := orth_symm hvw
  have hcβ : c * (star w ⬝ᵥ v') = 1 := by
    rw [← hcw]; nth_rewrite 3 [hw]
    rw [dotProduct_smul, dotProduct_sub, dotProduct_smul, hwv]; simp
  have hβc : star w ⬝ᵥ v' = c⁻¹ := eq_inv_of_mul_eq_one_right hcβ
  refine ⟨w, hcw, hvw, ?_, ?_⟩
  · rw [hβc]; exact inv_ne_zero hc0
  · rw [hβc, hw, smul_smul, inv_mul_cancel₀ hc0, one_smul]; abel

/-- orthonormal bases `(v, w)`, `(v', w')` of `span{v, v'}` -/
theorem exists_frames {v v' : Fin b → ℂ} (hvv : star v ⬝ᵥ v = 1) (hv'v' : star v' ⬝ᵥ v' = 1)
    (hne : v' - (star v ⬝ᵥ v') • v ≠ 0) :
    ∃ w w' : Fin b → ℂ, star w ⬝ᵥ w = 1 ∧ star v ⬝ᵥ w = 0 ∧ star w ⬝ᵥ v = 0 ∧
      star w' ⬝ᵥ w' = 1 ∧ star v' ⬝ᵥ w' = 0 ∧ star w' ⬝ᵥ v' = 0 ∧ prPlane v' w' = prPlane v w ∧
      v' = (star v ⬝ᵥ v') • v + (star w ⬝ᵥ v') • w ∧ star w ⬝ᵥ v' ≠ 0 ∧
      v' ∈ Submodule.span ℂ {v, w} ∧ w' ∈ Submodule.span ℂ {v, w} := by
  obtain ⟨w, hww, hvw, hβ, hv'⟩ := exists_orth_unit hvv hne
  have hne' : v - (star v' ⬝ᵥ v) • v' ≠ 0 := by
    intro h0
    obtain ⟨γ, hγ⟩ : ∃ γ : ℂ, v = γ • v' := ⟨_, sub_eq_zero.mp h0⟩
    subst hγ
    apply hne
    rw [star_smul, smul_dotProduct, dotProduct_smul, hv'v'] at hvv
    rw [star_smul, smul_dotProduct, hv'v', smul_smul]
    simp only [smul_eq_mul, mul_one] at hvv ⊢
    rw [hvv, one_smul, sub_self]
  obtain ⟨w', hw'w', hv'w', hβ', hv⟩ := exists_orth_unit hv'v' hne'
  have hvW : v ∈ Submodule.span ℂ {v, w} := Submodule.subset_span (by simp)
  have hwW : w ∈ Submodule.span ℂ {v, w} := Submodule.subset_span (by simp)
  have hv'W : v' ∈ Submodule.span ℂ {v, w} := by
    rw [hv']
    exact Submodule.add_mem _ (Submodule.smul_mem _ _ hvW) (Submodule.smul_mem _ _ hwW)
  have hw'W : w' ∈ Submodule.span ℂ {v, w} := by
    have : w' = (star w' ⬝ᵥ v)⁻¹ • (v - (star v' ⬝ᵥ v) • v') := by
      rw [eq_inv_smul_iff₀ hβ', eq_sub_iff_add_eq, add_comm]; exact hv.symm
    rw [this]
    exact Submodule.smul_mem _ _ (Submodule.sub_mem _ hvW (Submodule.smul_mem _ _ hv'W))
  exact ⟨w, w', hww, hvw, orth_symm hvw, hw'w', hv'w', orth_symm hv'w',
    prPlane_eq_of_mem hvv hww hvw hv'v' hw'w' hv'w' hv'W hw'W, hv', hβ, hv'W, hw'W⟩

/-- **the dichotomy**: a plane for `𝔤`, or `|⟨v, v'⟩|² = 1/2` -/
theorem plane_or_half (U V : unitary (Matrix (Fin b) (Fin b) ℂ)) {v v' : Fin b → ℂ}
    (hvn : ∑ i, ‖v i‖ ^ 2 = 1) (hv'n : ∑ i, ‖v' i‖ ^ 2 = 1)
    (hRG : reflQuarter v ∈ closureUV U V) (hR'G : reflQuarter v' ∈ closureUV U V)
    (hα : star v ⬝ᵥ v' ≠ 0) (hne : v' - (star v ⬝ᵥ v') • v ≠ 0) :
    (∃ W : Submodule ℂ (Fin b → ℂ), SuIn (lieOfClosure U V) W ∧ 2 ≤ Module.finrank ℂ W ∧
        ∃ x ∈ W, x ≠ 0) ∨
      Complex.normSq (star v ⬝ᵥ v') = 1 / 2 := by
  have hvv := star_dotProduct_self v hvn
  have hv'v' := star_dotProduct_self v' hv'n
  obtain ⟨w, w', hww, hvw, hwv, hw'w', hv'w', hw'v', hPr, hv', hβ, hv'W, hw'W⟩ :=
    exists_frames hvv hv'v' hne
  by_cases hseq : ∃ g : ℕ → Matrix (Fin b) (Fin b) ℂ,
      (∀ n, g n ∈ detOneUV (unitR v hvn) (unitR v' hv'n)) ∧ Tendsto g atTop (𝓝 1) ∧ ∀ n, g n ≠ 1
  · left
    obtain ⟨g, hgH, hg1, hgne⟩ := hseq
    exact ⟨Submodule.span ℂ {v, w}, suIn_of_nonisolated U V v w v' w' hvn hv'n hww hvw hwv hw'w' hv'w'
      hw'v' hPr hv' hα hβ hRG hR'G g hgH hg1 hgne, (finrank_span_pair hvv hww hvw).ge, v,
      Submodule.subset_span (by simp), ne_zero_of_unit hvv⟩
  · right
    have hH := finite_detOneUV _ _ hseq
    have hdet : ∀ g ∈ closureUV (unitR v hvn) (unitR v' hv'n), g.det ^ 4 = 1 :=
      closureUV_det _ _ 4
        (by show (reflQuarter v).det ^ 4 = 1; rw [det_reflQuarter v hvn, Complex.I_pow_four])
        (by show (reflQuarter v').det ^ 4 = 1; rw [det_reflQuarter v' hv'n, Complex.I_pow_four])
    exact c_half_of_finite v w v' w' (unitR v hvn) (unitR v' hv'n) rfl rfl hvv hv'v' hww hvw hwv hv'w'
      hw'v' hPr hw'w' hv'W hw'W (finite_closureUV _ _ hH hdet) hα hβ

end CirclePlan.Poly
