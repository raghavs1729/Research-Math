import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.LinearAlgebra.Determinant
import Mathlib.Tactic.LinearCombination

/-!
# QA/Transitive — (M5) of w3-mono.tex (l.30–32): `SU(m)` is transitive on the unit sphere

**Statement** (`su_transitive`). For `m ≥ 2` and unit vectors `y, w` of `ℂ^m` there is a linear isometry `L`
of determinant one with `L y = w`. (As in the source: complete `y` and `w` to orthonormal bases and fix the
determinant by a phase on the second vector of the second basis.)
-/

open Module

namespace QA

variable {m : ℕ}

local notation "E" => EuclideanSpace ℂ (Fin m)

/-- an orthonormal basis whose first vector is a given unit vector -/
theorem exists_onb_first (hm : 0 < m) {y : E} (hy : ‖y‖ = 1) :
    ∃ b : OrthonormalBasis (Fin m) ℂ E, b ⟨0, hm⟩ = y := by
  have hon : Orthonormal ℂ (({⟨0, hm⟩} : Set (Fin m)).domRestrict fun _ : Fin m => y) := by
    rw [orthonormal_iff_ite]
    intro i j
    have : i = j := Subsingleton.elim i j
    subst this
    simp [inner_self_eq_norm_sq_to_K, Set.domRestrict, hy]
  obtain ⟨b, hb⟩ := Orthonormal.exists_orthonormalBasis_extension_of_card_eq (by simp) hon
  exact ⟨b, hb _ rfl⟩

/-- **(M5)** -/
theorem su_transitive (hm : 2 ≤ m) {y w : E} (hy : ‖y‖ = 1) (hw : ‖w‖ = 1) :
    ∃ L : E ≃ₗᵢ[ℂ] E, LinearMap.det (L.toLinearEquiv : E →ₗ[ℂ] E) = 1 ∧ L y = w := by
  classical
  have hm0 : 0 < m := by omega
  set i0 : Fin m := ⟨0, hm0⟩
  set i1 : Fin m := ⟨1, by omega⟩
  have h01 : i0 ≠ i1 := by simp [i0, i1, Fin.ext_iff]
  obtain ⟨b₁, hb₁⟩ := exists_onb_first hm0 hy
  obtain ⟨b₂, hb₂⟩ := exists_onb_first hm0 hw
  set d := b₁.toBasis.det b₂
  have hd : ‖d‖ = 1 := b₁.det_to_matrix_orthonormalBasis b₂
  set μ : ℂ := star d
  have hμn : ‖μ‖ = 1 := by simp [μ, hd]
  have key : (starRingEnd ℂ) μ * μ = 1 := by
    rw [← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq, hμn]; simp
  have keyd : (starRingEnd ℂ) d * d = 1 := by
    rw [← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq, hd]; simp
  set v : Fin m → E := Function.update b₂ i1 (μ • b₂ i1)
  have hv : Orthonormal ℂ v := by
    rw [orthonormal_iff_ite]
    intro i j
    have hb := orthonormal_iff_ite.mp b₂.orthonormal
    by_cases hi : i = i1 <;> by_cases hj : j = i1
    · subst hi hj
      simp only [v, Function.update_self, inner_smul_left, inner_smul_right, hb i1 i1, ite_true]
      linear_combination key
    · subst hi
      simp only [v, Function.update_self, Function.update_of_ne hj, inner_smul_left, hb, Ne.symm hj,
        ite_false, mul_zero]
    · subst hj
      simp only [v, Function.update_self, Function.update_of_ne hi, inner_smul_right, hb, hi, ite_false,
        mul_zero]
    · simp only [v, Function.update_of_ne hi, Function.update_of_ne hj, hb]
  obtain ⟨b₂', hb₂'⟩ := Orthonormal.exists_orthonormalBasis_extension_of_card_eq (by simp)
    (s := Set.univ) (hv.comp _ Subtype.val_injective)
  have hb₂'v : ∀ i, b₂' i = v i := fun i => hb₂' i trivial
  set L : E ≃ₗᵢ[ℂ] E := b₁.repr.trans b₂'.repr.symm
  have hL : ∀ i, L (b₁ i) = b₂' i := fun i => by
    simp [L, OrthonormalBasis.repr_self, OrthonormalBasis.repr_symm_single]
  refine ⟨L, ?_, ?_⟩
  · rw [← LinearMap.det_toMatrix b₁.toBasis]
    have : LinearMap.toMatrix b₁.toBasis b₁.toBasis (L.toLinearEquiv : E →ₗ[ℂ] E) =
        b₁.toBasis.toMatrix v := by
      ext i j
      rw [LinearMap.toMatrix_apply, Basis.toMatrix_apply]
      simp only [OrthonormalBasis.coe_toBasis, LinearEquiv.coe_toLinearMap, LinearIsometryEquiv.coe_toLinearEquiv,
        hL, hb₂'v]
    rw [this, ← Basis.det_apply]
    simp only [v]
    rw [AlternatingMap.map_update_smul, Function.update_eq_self]
    simp only [μ, d, smul_eq_mul, Complex.star_def]
    exact keyd
  · rw [← hb₁, hL, hb₂'v]
    simp only [v, Function.update_of_ne h01]
    exact hb₂

end QA

namespace QA

variable {m : ℕ}

local notation "E" => EuclideanSpace ℂ (Fin m)

/-- **`cor:w3-rotate`, one block** (w3-mono.tex l.317–330). A block of fewer lists than its count `m`, with
unitary identifications `T_j`: some `h ∈ SU(m)` makes every `T_j h T_j⁻¹ v_j` orthogonal to `T_j w`. -/
theorem rotate_block (hm : 2 ≤ m) {ι : Type*} [Fintype ι] (hcard : Fintype.card ι < m)
    (T : ι → E ≃ₗᵢ[ℂ] E) (v : ι → E) {w : E} (hw : ‖w‖ = 1) :
    ∃ L : E ≃ₗᵢ[ℂ] E, LinearMap.det (L.toLinearEquiv : E →ₗ[ℂ] E) = 1 ∧
      ∀ j, inner ℂ ((T j) (L ((T j).symm (v j)))) ((T j) w) = 0 := by
  set K : Submodule ℂ E := Submodule.span ℂ (Set.range fun j => (T j).symm (v j))
  have hK : finrank ℂ K < finrank ℂ E := by
    calc finrank ℂ K ≤ Fintype.card ι := finrank_range_le_card _
      _ < m := hcard
      _ = finrank ℂ E := by simp
  have hKo : Kᗮ ≠ ⊥ := by
    intro h
    have := Submodule.finrank_add_finrank_orthogonal K
    rw [h, finrank_bot, add_zero] at this
    omega
  obtain ⟨z, hz, hz0⟩ := (Submodule.ne_bot_iff _).mp hKo
  set y : E := (‖z‖⁻¹ : ℂ) • z
  have hy : ‖y‖ = 1 := by
    rw [norm_smul]; simp [norm_ne_zero_iff.mpr hz0]
  have hyK : y ∈ Kᗮ := Kᗮ.smul_mem _ hz
  obtain ⟨L, hL1, hLy⟩ := su_transitive hm hy hw
  refine ⟨L, hL1, fun j => ?_⟩
  rw [LinearIsometryEquiv.inner_map_map, ← hLy, LinearIsometryEquiv.inner_map_map]
  exact Submodule.inner_right_of_mem_orthogonal (K := K) (Submodule.subset_span (Set.mem_range_self j)) hyK

end QA

namespace QA

variable {m : ℕ}

open Matrix WithLp in
/-- **(M5), matrix form**: for unit vectors `y, w` of `ℂ^m` (`y* y = w* w = 1`), `m ≥ 2`, some `h ∈ SU(m)` has
`h y = w` -/
theorem su_transitive_matrix (hm : 2 ≤ m) {y w : Fin m → ℂ} (hy : star y ⬝ᵥ y = 1) (hw : star w ⬝ᵥ w = 1) :
    ∃ h ∈ Matrix.specialUnitaryGroup (Fin m) ℂ, h *ᵥ y = w := by
  have hn : ∀ v : Fin m → ℂ, star v ⬝ᵥ v = 1 → ‖(toLp 2 v : EuclideanSpace ℂ (Fin m))‖ = 1 := by
    intro v hv
    have h1 : inner ℂ (toLp 2 v : EuclideanSpace ℂ (Fin m)) (toLp 2 v) = ((‖(toLp 2 v : EuclideanSpace ℂ (Fin m))‖ : ℂ)) ^ 2 :=
      inner_self_eq_norm_sq_to_K _
    rw [EuclideanSpace.inner_toLp_toLp, dotProduct_comm, hv] at h1
    have h2 : ‖(toLp 2 v : EuclideanSpace ℂ (Fin m))‖ ^ 2 = 1 := by exact_mod_cast h1.symm
    have h3 := norm_nonneg (toLp 2 v : EuclideanSpace ℂ (Fin m))
    nlinarith
  obtain ⟨L, hL1, hLy⟩ := su_transitive hm (hn y hy) (hn w hw)
  set e := WithLp.linearEquiv 2 ℂ (Fin m → ℂ)
  set f : (Fin m → ℂ) →ₗ[ℂ] (Fin m → ℂ) := e.conj (L.toLinearEquiv : EuclideanSpace ℂ (Fin m) →ₗ[ℂ] _)
  have hf : ∀ v, f v = ofLp (L (toLp 2 v)) := fun v => rfl
  set h := LinearMap.toMatrix' f
  have hh : ∀ v, h *ᵥ v = ofLp (L (toLp 2 v)) := fun v => by rw [LinearMap.toMatrix'_mulVec, hf]
  have hinner : ∀ u v, star (h *ᵥ v) ⬝ᵥ (h *ᵥ u) = star v ⬝ᵥ u := by
    intro u v
    rw [hh, hh, dotProduct_comm, ← EuclideanSpace.inner_eq_star_dotProduct, LinearIsometryEquiv.inner_map_map,
      EuclideanSpace.inner_toLp_toLp, dotProduct_comm]
  have hU : hᴴ * h = 1 := by
    ext i j
    have := hinner (Pi.single j 1) (Pi.single i 1)
    simp only [mulVec_single_one] at this
    rw [Matrix.mul_apply, Matrix.one_apply]
    convert this using 1
    · simp [dotProduct, conjTranspose_apply, col]
    · simp [dotProduct, Pi.single_apply, eq_comm]
  refine ⟨h, ?_, ?_⟩
  · rw [Matrix.mem_specialUnitaryGroup_iff, Matrix.mem_unitaryGroup_iff', star_eq_conjTranspose]
    refine ⟨hU, ?_⟩
    rw [LinearMap.det_toMatrix', show f = (e : WithLp 2 (Fin m → ℂ) →ₗ[ℂ] (Fin m → ℂ)) ∘ₗ
      (L.toLinearEquiv : EuclideanSpace ℂ (Fin m) →ₗ[ℂ] _) ∘ₗ (e.symm : (Fin m → ℂ) →ₗ[ℂ] _) from
      LinearEquiv.conj_apply _ _, LinearMap.det_conj]
    exact hL1
  · rw [hh, hLy]

end QA
