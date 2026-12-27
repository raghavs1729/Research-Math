import P.Poly.SuInduction
import P.Poly.UnitaryReduce

/-!
# M12 Step 4: one induction step

`suIn_step`: if `su(W) ⊆ L` with `dim W ≥ 2`, and `u` is a unit vector with `R_u L R_u* ⊆ L`, `u ∉ W`
and `u` not orthogonal to `W`, then `su(W ⊔ R_u W) ⊆ L` and `W < W ⊔ R_u W`
(w3-mono.tex, Step 4: `R_u W ≠ W`; a unit vector `e ∈ W ∩ u^⊥` is fixed by `R_u`, so it lies in both).
-/

open Matrix

namespace CirclePlan.Poly

variable {b : ℕ}

theorem inner_mulVec_unitary (g : Matrix (Fin b) (Fin b) ℂ) (hg : g ∈ unitary (Matrix (Fin b) (Fin b) ℂ))
    (x y : Fin b → ℂ) : star (g *ᵥ x) ⬝ᵥ (g *ᵥ y) = star x ⬝ᵥ y := by
  rw [star_mulVec, ← dotProduct_mulVec, mulVec_mulVec, ← star_eq_conjTranspose,
    Matrix.mem_unitaryGroup_iff'.mp hg, one_mulVec]

theorem suIn_map (L : Submodule ℝ (Matrix (Fin b) (Fin b) ℂ)) {W : Submodule ℂ (Fin b → ℂ)}
    (hW : SuIn L W) (g : Matrix (Fin b) (Fin b) ℂ) (hg : g ∈ unitary (Matrix (Fin b) (Fin b) ℂ))
    (hL : ∀ X ∈ L, g * X * star g ∈ L) : SuIn L (W.map g.mulVecLin) := by
  rintro _ ⟨x, hx, rfl⟩ _ ⟨e, he, rfl⟩ hxe
  simp only [mulVecLin_apply] at hxe ⊢
  rw [inner_mulVec_unitary g hg] at hxe
  rw [← skw_conj]
  exact hL _ (hW x hx e he hxe)

theorem reflQuarter_mulVec (u x : Fin b → ℂ) :
    reflQuarter u *ᵥ x = x + ((Complex.I - 1) * (star u ⬝ᵥ x)) • u := by
  rw [reflQuarter, add_mulVec, one_mulVec, smul_mulVec, vecMulVec_mulVec]
  congr 1
  funext i
  simp [mul_comm, mul_left_comm]

/-- a nonzero vector can be normalized -/
theorem dotProduct_star_self_eq (e : Fin b → ℂ) :
    star e ⬝ᵥ e = ((∑ i, ‖e i‖ ^ 2 : ℝ) : ℂ) := by
  simp only [dotProduct, Pi.star_apply, Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [mul_comm, Complex.star_def, Complex.mul_conj', Complex.ofReal_pow]

/-- a nonzero vector can be normalized -/
theorem exists_unit_smul {e : Fin b → ℂ} (he : e ≠ 0) :
    ∃ c : ℂ, c ≠ 0 ∧ star (c • e) ⬝ᵥ (c • e) = 1 := by
  set s : ℝ := ∑ i, ‖e i‖ ^ 2
  have hpos : 0 < s := by
    obtain ⟨i, hi⟩ := Function.ne_iff.mp he
    have hi' : e i ≠ 0 := hi
    exact lt_of_lt_of_le (pow_pos (norm_pos_iff.mpr hi') 2)
      (Finset.single_le_sum (f := fun j => ‖e j‖ ^ 2) (fun j _ => by positivity) (Finset.mem_univ i))
  refine ⟨((Real.sqrt s)⁻¹ : ℝ), by
    exact_mod_cast (inv_pos.mpr (Real.sqrt_pos.mpr hpos)).ne', ?_⟩
  rw [star_smul, smul_dotProduct, dotProduct_smul, dotProduct_star_self_eq, smul_eq_mul,
    smul_eq_mul, Complex.star_def, Complex.conj_ofReal, ← mul_assoc, ← Complex.ofReal_mul,
    ← Complex.ofReal_mul, ← sq, inv_pow, Real.sq_sqrt hpos.le, inv_mul_cancel₀ hpos.ne',
    Complex.ofReal_one]

theorem exists_ne_zero_orth (W : Submodule ℂ (Fin b → ℂ)) (hW2 : 2 ≤ Module.finrank ℂ W)
    (u : Fin b → ℂ) : ∃ e ∈ W, e ≠ 0 ∧ star u ⬝ᵥ e = 0 := by
  let ψ : (Fin b → ℂ) →ₗ[ℂ] ℂ :=
    { toFun := fun x => star u ⬝ᵥ x
      map_add' := fun x y => dotProduct_add _ x y
      map_smul' := fun c x => dotProduct_smul c _ x }
  obtain ⟨φ, hφ⟩ : ∃ φ : W →ₗ[ℂ] ℂ, ∀ x : W, φ x = star u ⬝ᵥ (x : Fin b → ℂ) :=
    ⟨ψ.comp W.subtype, fun x => rfl⟩
  have h1 := LinearMap.finrank_range_add_finrank_ker φ
  have h2 : Module.finrank ℂ (LinearMap.range φ) ≤ 1 :=
    (Submodule.finrank_le _).trans (Module.finrank_self ℂ).le
  have h3 : 0 < Module.finrank ℂ (LinearMap.ker φ) := by omega
  have hne : LinearMap.ker φ ≠ ⊥ := fun h => by
    rw [h, finrank_bot] at h3; exact lt_irrefl _ h3
  obtain ⟨z, hz, hz0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  refine ⟨(z : Fin b → ℂ), z.2, fun h => hz0 (Subtype.ext h), ?_⟩
  rw [← hφ]; exact LinearMap.mem_ker.mp hz

/-- **one step of the induction** -/
theorem suIn_step (L : Submodule ℝ (Matrix (Fin b) (Fin b) ℂ))
    (hbr : ∀ X ∈ L, ∀ Y ∈ L, X * Y - Y * X ∈ L) {W : Submodule ℂ (Fin b → ℂ)} (hW : SuIn L W)
    (hW2 : 2 ≤ Module.finrank ℂ W) (u : Fin b → ℂ) (hu : ∑ i, ‖u i‖ ^ 2 = 1)
    (hL : ∀ X ∈ L, reflQuarter u * X * star (reflQuarter u) ∈ L) (huW : u ∉ W)
    (hy : ∃ y ∈ W, star u ⬝ᵥ y ≠ 0) :
    SuIn L (W ⊔ W.map (reflQuarter u).mulVecLin) ∧ W < W ⊔ W.map (reflQuarter u).mulVecLin := by
  have hRu := reflQuarter_mem_unitary u hu
  obtain ⟨e₀, he₀W, he₀0, he₀u⟩ := exists_ne_zero_orth W hW2 u
  obtain ⟨c, hc0, hc⟩ := exists_unit_smul he₀0
  set e := c • e₀
  have heW : e ∈ W := W.smul_mem c he₀W
  have heu : star u ⬝ᵥ e = 0 := by rw [dotProduct_smul, he₀u, smul_zero]
  have hRe : reflQuarter u *ᵥ e = e := by rw [reflQuarter_mulVec, heu, mul_zero, zero_smul, add_zero]
  have heW' : e ∈ W.map (reflQuarter u).mulVecLin := ⟨e, heW, by simp [hRe]⟩
  refine ⟨suIn_sup L hbr hW (suIn_map L hW _ hRu hL) heW heW' hc, ?_⟩
  refine lt_of_le_of_ne le_sup_left fun h => ?_
  have hle : W.map (reflQuarter u).mulVecLin ≤ W := le_sup_right.trans h.symm.le
  obtain ⟨y, hyW, hyu⟩ := hy
  have h1 : reflQuarter u *ᵥ y ∈ W := hle ⟨y, hyW, rfl⟩
  rw [reflQuarter_mulVec] at h1
  have h2 : ((Complex.I - 1) * (star u ⬝ᵥ y)) • u ∈ W := by
    have := W.sub_mem h1 hyW
    rwa [add_sub_cancel_left] at this
  have hne : (Complex.I - 1) * (star u ⬝ᵥ y) ≠ 0 := by
    refine mul_ne_zero ?_ hyu
    intro h
    have := congrArg Complex.re h
    simp at this
  apply huW
  have := W.smul_mem ((Complex.I - 1) * (star u ⬝ᵥ y))⁻¹ h2
  rwa [smul_smul, inv_mul_cancel₀ hne, one_smul] at this

end CirclePlan.Poly
