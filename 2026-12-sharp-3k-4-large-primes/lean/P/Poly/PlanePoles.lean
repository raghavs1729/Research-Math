import P.Poly.PlaneAction
import P.Poly.TwoLines

/-!
# M12 case (F): the poles of the plane group

For orthonormal bases `(v, w)`, `(v', w')` of the same plane `W = span{v, w}` and `a = R_v`, `a' = R_{v'}`:
every element of `KG a a'` preserves `W` (`KG_preserves`); the scalar subgroup is normal; a non-scalar
element fixes exactly two points of `LineProj W` (`fixed_two`). The poles form a finite invariant set
(`poleSet`).
-/

open Matrix

namespace CirclePlan.Poly

variable {b : ℕ}

theorem finrank_span_pair {x y : Fin b → ℂ} (hxx : star x ⬝ᵥ x = 1) (hyy : star y ⬝ᵥ y = 1)
    (hxy : star x ⬝ᵥ y = 0) : Module.finrank ℂ (Submodule.span ℂ {x, y}) = 2 := by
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
  rw [← hrange, finrank_span_eq_card hli, Fintype.card_fin]

theorem prPlane_mulVec_mem (x y z : Fin b → ℂ) : prPlane x y *ᵥ z ∈ Submodule.span ℂ {x, y} := by
  rw [prPlane, add_mulVec, vecMulVec_mulVec, vecMulVec_mulVec, op_smul_eq_smul, op_smul_eq_smul]
  exact Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
    (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))

/-- an element commuting with the projection `Pr` onto `W = span{v, w}` preserves `W` -/
theorem preserves_of_fix (v w : Fin b → ℂ) (hvv : star v ⬝ᵥ v = 1) (hww : star w ⬝ᵥ w = 1)
    (hvw : star v ⬝ᵥ w = 0) (g : Matrix (Fin b) (Fin b) ℂ)
    (hg : g * (1 - prPlane v w) = 1 - prPlane v w ∧ (1 - prPlane v w) * g = 1 - prPlane v w) :
    ∀ x ∈ Submodule.span ℂ {v, w}, g *ᵥ x ∈ Submodule.span ℂ {v, w} := by
  intro x hx
  have hcomm : g * prPlane v w = prPlane v w * g := by
    have h1 := hg.1; have h2 := hg.2
    rw [mul_sub, mul_one] at h1
    rw [sub_mul, one_mul] at h2
    have : g - g * prPlane v w = g - prPlane v w * g := h1.trans h2.symm
    exact sub_right_injective this
  have hPx : prPlane v w *ᵥ x = x := prPlane_mulVec_of_mem v w hvv hww hvw (orth_symm hvw) hx
  have : g *ᵥ x = prPlane v w *ᵥ (g *ᵥ x) := by
    rw [mulVec_mulVec, ← hcomm, ← mulVec_mulVec, hPx]
  rw [this]
  exact prPlane_mulVec_mem v w _

section Setup

variable (v w v' w' : Fin b → ℂ) (a a' : unitary (Matrix (Fin b) (Fin b) ℂ))
  (ha : (a : Matrix (Fin b) (Fin b) ℂ) = reflQuarter v) (ha' : (a' : Matrix (Fin b) (Fin b) ℂ) = reflQuarter v')
  (hvv : star v ⬝ᵥ v = 1) (hv'v' : star v' ⬝ᵥ v' = 1)
  (hww : star w ⬝ᵥ w = 1) (hvw : star v ⬝ᵥ w = 0) (hwv : star w ⬝ᵥ v = 0)
  (hv'w' : star v' ⬝ᵥ w' = 0) (hw'v' : star w' ⬝ᵥ v' = 0) (hPr : prPlane v' w' = prPlane v w)

include ha ha' hvv hv'v' hww hvw hwv hv'w' hw'v' hPr in
theorem KG_preserves :
    ∀ g ∈ KG a a', ∀ x ∈ Submodule.span ℂ {v, w},
      ((g : unitary (Matrix (Fin b) (Fin b) ℂ)) : Matrix (Fin b) (Fin b) ℂ) *ᵥ x ∈ Submodule.span ℂ {v, w} := by
  intro g hg
  apply preserves_of_fix v w hvv hww hvw
  have h1 : (a : Matrix (Fin b) (Fin b) ℂ) * (1 - prPlane v w) = 1 - prPlane v w ∧
      (1 - prPlane v w) * (a : Matrix (Fin b) (Fin b) ℂ) = 1 - prPlane v w := by
    rw [ha]; exact refl_fix v w hvv hvw hwv
  have h2 : (a' : Matrix (Fin b) (Fin b) ℂ) * (1 - prPlane v w) = 1 - prPlane v w ∧
      (1 - prPlane v w) * (a' : Matrix (Fin b) (Fin b) ℂ) = 1 - prPlane v w := by
    rw [ha', ← hPr]; exact refl_fix v' w' hv'v' hv'w' hw'v'
  exact closureUV_fix a a' (1 - prPlane v w) h1 h2 _ ((mem_KG_iff a a' g).mp hg)

include ha ha' hvv hv'v' hww hvw hwv hv'w' hw'v' hPr in
/-- a non-scalar element fixes exactly two lines of the plane -/
theorem fixed_two (g : KG a a') (hg : g ∉ scalarSub a a' (Submodule.span ℂ {v, w})) :
    ∃ π₁ π₂ : LineProj (Submodule.span ℂ {v, w}), π₁ ≠ π₂ ∧ ∀ π : LineProj (Submodule.span ℂ {v, w}),
      (lineAction a a' _ (KG_preserves v w v' w' a a' ha ha' hvv hv'v' hww hvw hwv hv'w' hw'v' hPr)).smul g π = π ↔
        π = π₁ ∨ π = π₂ := by
  have hW2 := finrank_span_pair hvv hww hvw
  have hgu := (g : unitary (Matrix (Fin b) (Fin b) ℂ)).2
  obtain ⟨x₁, hx₁W, y₁, hy₁W, hx₁, hy₁, hxy, hne, hiff⟩ := two_fixed_lines _ hW2 _ hgu
    (KG_preserves v w v' w' a a' ha ha' hvv hv'v' hww hvw hwv hv'w' hw'v' hPr g g.2) hg
  refine ⟨⟨vecMulVec x₁ (star x₁), x₁, hx₁W, hx₁, rfl⟩, ⟨vecMulVec y₁ (star y₁), y₁, hy₁W, hy₁, rfl⟩,
    fun h => hne (congrArg Subtype.val h), fun π => ?_⟩
  obtain ⟨z, hzW, hz1, hz⟩ := π.2
  have key := hiff z hzW hz1
  constructor
  · intro h
    have h' : ((g : unitary (Matrix (Fin b) (Fin b) ℂ)) : Matrix (Fin b) (Fin b) ℂ) * π.1 *
        star ((g : unitary (Matrix (Fin b) (Fin b) ℂ)) : Matrix (Fin b) (Fin b) ℂ) = π.1 :=
      congrArg Subtype.val h
    rw [hz] at h'
    rcases key.mp h' with h1 | h1
    · left; exact Subtype.ext (hz.trans h1)
    · right; exact Subtype.ext (hz.trans h1)
  · intro h
    apply Subtype.ext
    show ((g : unitary (Matrix (Fin b) (Fin b) ℂ)) : Matrix (Fin b) (Fin b) ℂ) * π.1 *
        star ((g : unitary (Matrix (Fin b) (Fin b) ℂ)) : Matrix (Fin b) (Fin b) ℂ) = π.1
    rw [hz]
    apply key.mpr
    rcases h with h | h
    · left; rw [← hz]; exact congrArg Subtype.val h
    · right; rw [← hz]; exact congrArg Subtype.val h

theorem finite_KG (hfin : (closureUV a a').Finite) : Finite (KG a a') := by
  have : Finite (closureUV a a') := hfin.to_subtype
  refine Finite.of_injective (fun g : KG a a' => (⟨((g : unitary (Matrix (Fin b) (Fin b) ℂ)) :
    Matrix (Fin b) (Fin b) ℂ), (mem_KG_iff a a' g).mp g.2⟩ : closureUV a a')) ?_
  intro g h hgh
  have h1 := congrArg Subtype.val hgh
  exact Subtype.ext (Subtype.ext h1)

include ha ha' hvv hv'v' hww hvw hwv hv'w' hw'v' hPr in
theorem scalarSub_conj (g h : KG a a') (hg : h * g * h⁻¹ ∈ scalarSub a a' (Submodule.span ℂ {v, w})) :
    g ∈ scalarSub a a' (Submodule.span ℂ {v, w}) := by
  have hW := KG_preserves v w v' w' a a' ha ha' hvv hv'v' hww hvw hwv hv'w' hw'v' hPr
  have hgrp : g = h⁻¹ * (h * g * h⁻¹) * h := by group
  obtain ⟨c, hc⟩ := hg
  refine ⟨c, fun x hx => ?_⟩
  have e : ((g : unitary (Matrix (Fin b) (Fin b) ℂ)) : Matrix (Fin b) (Fin b) ℂ) =
      ((h⁻¹ : KG a a') : Matrix (Fin b) (Fin b) ℂ) *
        ((h * g * h⁻¹ : KG a a') : Matrix (Fin b) (Fin b) ℂ) * ((h : KG a a') : Matrix (Fin b) (Fin b) ℂ) := by
    conv_lhs => rw [hgrp]
    rfl
  have e2 : ((h⁻¹ : KG a a') : Matrix (Fin b) (Fin b) ℂ) * ((h : KG a a') : Matrix (Fin b) (Fin b) ℂ) = 1 := by
    have : ((h⁻¹ * h : KG a a') : Matrix (Fin b) (Fin b) ℂ) = 1 := by rw [inv_mul_cancel]; rfl
    exact this
  rw [e, ← mulVec_mulVec, ← mulVec_mulVec, hc _ (hW h h.2 x hx), mulVec_smul, mulVec_mulVec, e2,
    one_mulVec]

end Setup

end CirclePlan.Poly
