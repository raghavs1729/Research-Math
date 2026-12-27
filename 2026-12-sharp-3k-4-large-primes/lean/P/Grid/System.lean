import P.Grid.Isotropy
import P.Grid.Extensions
import P.Grid.Tangent

/-!
# Grid/System — the multiplier system as a matrix, and first-order lifts (B2.7, l.55–65)

Unknowns: `f` on `Ω` and digit coefficients `y_l` of the extensions. Equations, for each list `l`
and `t ∈ Ω`: `Σ_u y_{l,u} ζ^{tu} − f(t) x_l(t) = 0`. Moving `x_i` by `t·w` adds `t · pertMat i w`.
`exists_tangent`: at a maximal-rank input, every multiplier `f` has a first-order lift
`(ḟ, Ẏ)` with `Ẏ_l ∈ V_l` and `Ẏ_l = ḟ x_l + [l = i] f w` on `Ω`.
-/

open Finset Matrix Module

noncomputable section

namespace Circle.Grid

variable (Q : ℕ) [NeZero Q] (R : ℕ) (X0 : Fin 3 → Finset (ZMod Q))

/-- column index of the system -/
abbrev DomI := Omega Q R ⊕ (Σ l : Fin 3, X0 l)

/-- the system matrix -/
def sysMat (x : Fin 3 → ZMod Q → ℂ) : Matrix (Fin 3 × Omega Q R) (DomI Q R X0) ℂ :=
  Matrix.of fun p c => match c with
    | Sum.inl t' => if p.2 = t' then - x p.1 p.2.1 else 0
    | Sum.inr ⟨l', u⟩ => if p.1 = l' then zeta Q ^ (p.2.1.val * u.1.val) else 0

/-- the perturbation of list `i` in direction `w` -/
def pertMat (i : Fin 3) (w : ZMod Q → ℂ) : Matrix (Fin 3 × Omega Q R) (DomI Q R X0) ℂ :=
  Matrix.of fun p c => match c with
    | Sum.inl t' => if p.1 = i ∧ p.2 = t' then - w p.2.1 else 0
    | Sum.inr _ => 0

theorem sysMat_mulVec (x : Fin 3 → ZMod Q → ℂ) (z : DomI Q R X0 → ℂ) (l : Fin 3)
    (t : Omega Q R) :
    (sysMat Q R X0 x *ᵥ z) (l, t) =
      fourierOn Q (X0 l) (fun u => z (Sum.inr ⟨l, u⟩)) t.1 - z (Sum.inl t) * x l t.1 := by
  simp only [mulVec, dotProduct, Fintype.sum_sum_type, Fintype.sum_sigma, sysMat, of_apply]
  rw [Finset.sum_eq_single t (fun b _ hb => by simp [Ne.symm hb]) (by simp)]
  rw [Finset.sum_eq_single l (fun b _ hb => by simp [Ne.symm hb]) (by simp)]
  simp only [if_true, fourierOn_apply]
  rw [sub_eq_add_neg, add_comm]
  congr 1 <;> first | ring | exact Finset.sum_congr rfl fun u _ => by ring

theorem pertMat_mulVec (i : Fin 3) (w : ZMod Q → ℂ) (z : DomI Q R X0 → ℂ) (l : Fin 3)
    (t : Omega Q R) :
    (pertMat Q R X0 i w *ᵥ z) (l, t) = if l = i then - w t.1 * z (Sum.inl t) else 0 := by
  simp only [mulVec, dotProduct, Fintype.sum_sum_type, pertMat, of_apply, mul_zero,
    Finset.sum_const_zero, add_zero]
  by_cases hl : l = i
  · rw [Finset.sum_eq_single t (fun b _ hb => by simp [Ne.symm hb]) (by simp)]
    simp [hl]
  · simp [hl]

theorem sysMat_update (x : Fin 3 → ZMod Q → ℂ) (i : Fin 3) (w : ZMod Q → ℂ) (t : ℂ) :
    sysMat Q R X0 (Function.update x i (x i + t • w)) = sysMat Q R X0 x + t • pertMat Q R X0 i w := by
  ext p c
  rcases c with t' | ⟨l', u⟩
  · simp only [sysMat, pertMat, of_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    by_cases h2 : p.2 = t'
    · by_cases h1 : p.1 = i
      · simp [h1, h2]; ring
      · simp [h1, h2, Function.update_of_ne h1]
    · simp [h2]
  · simp [sysMat, pertMat]

variable (x : Fin 3 → ZMod Q → ℂ)

/-- **first-order lift** of a multiplier at a maximal-rank input -/
theorem exists_tangent (hR : ∀ l, R + (X0 l).card ≤ Q) (i : Fin 3) (w : ZMod Q → ℂ)
    (hmax : ∀ t : ℂ, (sysMat Q R X0 x + t • pertMat Q R X0 i w).rank ≤ (sysMat Q R X0 x).rank)
    {f : ZMod Q → ℂ} (hf : f ∈ multipliers Q R X0 x) :
    ∃ (fd : ZMod Q → ℂ) (Yd : Fin 3 → ZMod Q → ℂ), (∀ l, Yd l ∈ Vspace Q (X0 l)) ∧
      ∀ l, ∀ t ∈ Omega Q R, Yd l t = fd t * x l t + (if l = i then f t * w t else 0) := by
  classical
  -- coefficients of the extensions
  have hc : ∀ l, ∃ y : X0 l → ℂ, fourierOn Q (X0 l) y = extOf Q R X0 x l f :=
    fun l => (extOf_spec Q R X0 x hf l).1
  choose y hy using hc
  let z : DomI Q R X0 → ℂ := fun c => match c with
    | Sum.inl t => f t.1
    | Sum.inr ⟨l, u⟩ => y l u
  have hz : sysMat Q R X0 x *ᵥ z = 0 := by
    funext ⟨l, t⟩
    rw [sysMat_mulVec]
    have : (fun u => z (Sum.inr ⟨l, u⟩)) = y l := rfl
    rw [this, hy l, (extOf_spec Q R X0 x hf l).2 t.1 t.2]
    simp [z]
  obtain ⟨zd, hzd⟩ := tangent_lift _ _ hmax z hz
  refine ⟨fun t => if h : t ∈ Omega Q R then zd (Sum.inl ⟨t, h⟩) else 0,
    fun l => fourierOn Q (X0 l) (fun u => zd (Sum.inr ⟨l, u⟩)), fun l => ⟨_, rfl⟩, ?_⟩
  intro l t ht
  have := congrFun hzd (l, ⟨t, ht⟩)
  rw [Pi.add_apply, sysMat_mulVec, pertMat_mulVec, Pi.zero_apply] at this
  simp only [ht, dite_true]
  by_cases hl : l = i
  · simp only [hl, if_true] at this ⊢
    simp only [z] at this
    linear_combination this
  · simp only [hl, if_false, add_zero] at this ⊢
    linear_combination this

end Circle.Grid
