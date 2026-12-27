import P.Poly.PlaneLie
import P.Poly.OrbitGraph
import P.Poly.SuStep

/-!
# A non-scalar unitary of a plane fixes exactly two lines

`W` of dimension 2, `g` unitary preserving `W`, not scalar on `W`: there is an orthonormal basis `(x₁, y₁)` of
`W` of eigenvectors, and the rank-one projectors `zz*` (`z ∈ W` unit) fixed by conjugation with `g` are exactly
`x₁x₁*` and `y₁y₁*` (`two_fixed_lines`; poles of w3-mono.tex, Step 2).
-/

open Matrix
open scoped ComplexOrder

namespace CirclePlan.Poly

variable {b : ℕ}

theorem span_pair_eq (W : Submodule ℂ (Fin b → ℂ)) (hW2 : Module.finrank ℂ W = 2) {x y : Fin b → ℂ}
    (hx : x ∈ W) (hy : y ∈ W) (hxx : star x ⬝ᵥ x = 1) (hyy : star y ⬝ᵥ y = 1) (hxy : star x ⬝ᵥ y = 0) :
    Submodule.span ℂ {x, y} = W := by
  have hli : LinearIndependent ℂ ![x, y] := by
    apply linearIndependent_of_orthogonal
    · intro i; fin_cases i
      · intro h
        have h' : x = 0 := h
        rw [h'] at hxx; simp at hxx
      · intro h
        have h' : y = 0 := h
        rw [h'] at hyy; simp at hyy
    · intro i j hij
      fin_cases i <;> fin_cases j
      · exact absurd rfl hij
      · simpa using hxy
      · simpa using orth_symm hxy
      · exact absurd rfl hij
  have hrange : Set.range ![x, y] = {x, y} := by
    ext z; simp [eq_comm, or_comm]
  have hfr : Module.finrank ℂ (Submodule.span ℂ {x, y}) = 2 := by
    rw [← hrange, finrank_span_eq_card hli, Fintype.card_fin]
  apply Submodule.eq_of_le_of_finrank_eq
  · rw [Submodule.span_le]; rintro z (rfl | rfl); exacts [hx, hy]
  · rw [hfr, hW2]

theorem expand_pair {x y z : Fin b → ℂ} (hxx : star x ⬝ᵥ x = 1) (hyy : star y ⬝ᵥ y = 1)
    (hxy : star x ⬝ᵥ y = 0) (hz : z ∈ Submodule.span ℂ {x, y}) :
    z = (star x ⬝ᵥ z) • x + (star y ⬝ᵥ z) • y := by
  have := prPlane_mulVec_of_mem x y hxx hyy hxy (orth_symm hxy) hz
  rw [prPlane, add_mulVec, vecMulVec_mulVec, vecMulVec_mulVec, op_smul_eq_smul, op_smul_eq_smul] at this
  exact this.symm

theorem fixes_vecMulVec_of_eigen {g : Matrix (Fin b) (Fin b) ℂ} {x : Fin b → ℂ} {μ : ℂ}
    (hx : g *ᵥ x = μ • x) (hμ : star μ * μ = 1) :
    g * vecMulVec x (star x) * star g = vecMulVec x (star x) := by
  rw [conj_vecMulVec, hx, star_smul, smul_vecMulVec, vecMulVec_smul, smul_smul, mul_comm, hμ, one_smul]

/-- **a non-scalar unitary of a plane fixes exactly two lines** -/
theorem two_fixed_lines (W : Submodule ℂ (Fin b → ℂ)) (hW2 : Module.finrank ℂ W = 2)
    (g : Matrix (Fin b) (Fin b) ℂ) (hgu : g ∈ unitary (Matrix (Fin b) (Fin b) ℂ))
    (hgW : ∀ x ∈ W, g *ᵥ x ∈ W) (hns : ¬ ∃ c : ℂ, ∀ x ∈ W, g *ᵥ x = c • x) :
    ∃ x₁ ∈ W, ∃ y₁ ∈ W, star x₁ ⬝ᵥ x₁ = 1 ∧ star y₁ ⬝ᵥ y₁ = 1 ∧ star x₁ ⬝ᵥ y₁ = 0 ∧
      vecMulVec x₁ (star x₁) ≠ vecMulVec y₁ (star y₁) ∧
      ∀ z ∈ W, star z ⬝ᵥ z = 1 → (g * vecMulVec z (star z) * star g = vecMulVec z (star z) ↔
        vecMulVec z (star z) = vecMulVec x₁ (star x₁) ∨ vecMulVec z (star z) = vecMulVec y₁ (star y₁)) := by
  have : Nontrivial W := Module.nontrivial_of_finrank_pos (by rw [hW2]; norm_num)
  -- an eigenvector in `W`
  let f : Module.End ℂ W := (Matrix.mulVecLin g).restrict hgW
  obtain ⟨μ, hμ⟩ := Module.End.exists_eigenvalue f
  obtain ⟨x₀, hx₀⟩ := hμ.exists_hasEigenvector
  have hx₀e : g *ᵥ (x₀ : Fin b → ℂ) = μ • (x₀ : Fin b → ℂ) := congrArg Subtype.val hx₀.apply_eq_smul
  have hx₀0 : (x₀ : Fin b → ℂ) ≠ 0 := fun h => hx₀.2 (Subtype.ext h)
  obtain ⟨c, hc0, hc⟩ := exists_unit_smul hx₀0
  set x₁ := c • (x₀ : Fin b → ℂ)
  have hx₁W : x₁ ∈ W := W.smul_mem c x₀.2
  have hx₁e : g *ᵥ x₁ = μ • x₁ := by rw [mulVec_smul, hx₀e, smul_comm]
  -- the orthogonal vector
  obtain ⟨e, heW, he0, hxe⟩ := exists_ne_zero_orth W hW2.symm.le x₁
  obtain ⟨d, hd0, hd⟩ := exists_unit_smul he0
  set y₁ := d • e
  have hy₁W : y₁ ∈ W := W.smul_mem d heW
  have hxy : star x₁ ⬝ᵥ y₁ = 0 := by rw [dotProduct_smul, hxe, smul_zero]
  have hspan := span_pair_eq W hW2 hx₁W hy₁W hc hd hxy
  have hexp : ∀ z ∈ W, z = (star x₁ ⬝ᵥ z) • x₁ + (star y₁ ⬝ᵥ z) • y₁ := fun z hz =>
    expand_pair hc hd hxy (hspan ▸ hz)
  clear_value x₁ y₁
  -- `|μ| = 1`, `y₁` eigenvector
  have hμu : star μ * μ = 1 := by
    have := inner_mulVec_unitary g hgu x₁ x₁
    rwa [hx₁e, star_smul, smul_dotProduct, dotProduct_smul, hc, smul_eq_mul, smul_eq_mul, mul_one] at this
  have hμ0 : μ ≠ 0 := by rintro rfl; simp at hμu
  set ν := star y₁ ⬝ᵥ (g *ᵥ y₁)
  have hy₁e : g *ᵥ y₁ = ν • y₁ := by
    have h1 := hexp _ (hgW _ hy₁W)
    have h2 : star x₁ ⬝ᵥ (g *ᵥ y₁) = 0 := by
      have := inner_mulVec_unitary g hgu x₁ y₁
      rw [hx₁e, star_smul, smul_dotProduct, hxy, smul_eq_mul] at this
      exact (mul_eq_zero.mp this).resolve_left (star_ne_zero.mpr hμ0)
    rw [h2, zero_smul, zero_add] at h1
    exact h1
  have hνu : star ν * ν = 1 := by
    have := inner_mulVec_unitary g hgu y₁ y₁
    rwa [hy₁e, star_smul, smul_dotProduct, dotProduct_smul, hd, smul_eq_mul, smul_eq_mul, mul_one] at this
  have hμν : μ ≠ ν := by
    intro h
    apply hns
    refine ⟨μ, fun z hz => ?_⟩
    conv_lhs => rw [hexp z hz]
    rw [mulVec_add, mulVec_smul, mulVec_smul, hx₁e, hy₁e, ← h]
    conv_rhs => rw [hexp z hz]
    module
  refine ⟨x₁, hx₁W, y₁, hy₁W, hc, hd, hxy, ?_, ?_⟩
  · intro h
    have := congrArg (fun M => M *ᵥ x₁) h
    simp only [vecMulVec_mulVec, op_smul_eq_smul, hc, orth_symm hxy, one_smul, zero_smul] at this
    rw [this] at hc
    simp at hc
  intro z hzW hz1
  constructor
  · intro hfix
    rw [conj_vecMulVec] at hfix
    have h1 := congrArg (fun M => M *ᵥ z) hfix
    simp only [vecMulVec_mulVec, op_smul_eq_smul, hz1, one_smul] at h1
    set κ' := star (g *ᵥ z) ⬝ᵥ z
    have hz0 : z ≠ 0 := by rintro rfl; simp at hz1
    have hκ' : κ' ≠ 0 := by intro h; rw [h, zero_smul] at h1; exact hz0 h1.symm
    have hgz : g *ᵥ z = κ'⁻¹ • z := by
      calc g *ᵥ z = κ'⁻¹ • (κ' • g *ᵥ z) := by rw [smul_smul, inv_mul_cancel₀ hκ', one_smul]
        _ = κ'⁻¹ • z := by rw [h1]
    have hz := hexp z hzW
    set α := star x₁ ⬝ᵥ z
    set β := star y₁ ⬝ᵥ z
    have hgz' : g *ᵥ z = (α * μ) • x₁ + (β * ν) • y₁ := by
      conv_lhs => rw [hz]
      rw [mulVec_add, mulVec_smul, mulVec_smul, hx₁e, hy₁e, smul_smul, smul_smul]
    have eα : α * μ = κ'⁻¹ * α := by
      have := congrArg (fun x => star x₁ ⬝ᵥ x) (hgz'.symm.trans hgz)
      simp only [dotProduct_add, dotProduct_smul, hc, hxy, smul_eq_mul, mul_one, mul_zero,
        add_zero] at this
      exact this
    have eβ : β * ν = κ'⁻¹ * β := by
      have := congrArg (fun x => star y₁ ⬝ᵥ x) (hgz'.symm.trans hgz)
      simp only [dotProduct_add, dotProduct_smul, hd, orth_symm hxy, smul_eq_mul, mul_one, mul_zero,
        zero_add] at this
      exact this
    have hline : ∀ (γ : ℂ) (u : Fin b → ℂ), star u ⬝ᵥ u = 1 → z = γ • u →
        vecMulVec z (star z) = vecMulVec u (star u) := by
      intro γ u hu hzu
      have hγ : star γ * γ = 1 := by
        rw [hzu, star_smul, smul_dotProduct, dotProduct_smul, hu, smul_eq_mul, smul_eq_mul, mul_one] at hz1
        exact hz1
      rw [hzu, star_smul, smul_vecMulVec, vecMulVec_smul, smul_smul, mul_comm, hγ, one_smul]
    by_cases hα : α = 0
    · right
      exact hline β y₁ hd (by rw [hz, hα, zero_smul, zero_add])
    · by_cases hβ : β = 0
      · left
        exact hline α x₁ hc (by rw [hz, hβ, zero_smul, add_zero])
      · exfalso
        apply hμν
        have h2 : μ = κ'⁻¹ := mul_left_cancel₀ hα (by rw [eα]; ring)
        have h3 : ν = κ'⁻¹ := mul_left_cancel₀ hβ (by rw [eβ]; ring)
        rw [h2, h3]
  · rintro (h | h)
    · rw [h]; exact fixes_vecMulVec_of_eigen hx₁e hμu
    · rw [h]; exact fixes_vecMulVec_of_eigen hy₁e hνu

end CirclePlan.Poly
