import P.Poly.GenericRank

/-!
# Grid/Tangent — first-order lifts of kernel vectors at maximal rank (MISSING M8, dual numbers)

`tangent_lift`: if `M₀` has maximal rank on the line `M₀ + t M₁` (`t ∈ ℂ`), every `z ∈ ker M₀`
lifts to first order: `M₀ ż + M₁ z = 0` for some `ż`, i.e. `z + εż ∈ ker (M₀ + εM₁)` over
`ℂ[ε]/ε²`. Proof: otherwise `M₁ z ∉ range M₀`, so the matrix `[M(t) | M₁ z]` has rank
`rank M₀ + 1` at `t = 0`; a nonzero minor of that size stays nonzero for some `t ≠ 0`
(a nonzero polynomial in `t`), while for `t ≠ 0` the extra column `M₁ z = M(t)(z/t)` adds nothing.
This replaces "local rational sections" (quadraticsection.md l.55–65) in the derivative arguments.
-/

open Matrix Polynomial

noncomputable section

namespace Circle.Grid

variable {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]

/-- the bordered matrix `[M₀ + t M₁ | v]` -/
def border (M₀ M₁ : Matrix m n ℂ) (v : m → ℂ) (t : ℂ) : Matrix m (Option n) ℂ :=
  Matrix.of fun i o => match o with
    | none => v i
    | some j => (M₀ + t • M₁) i j

theorem border_mulVec (M₀ M₁ : Matrix m n ℂ) (v : m → ℂ) (t : ℂ) (y : Option n → ℂ) :
    border M₀ M₁ v t *ᵥ y = y none • v + (M₀ + t • M₁) *ᵥ (fun j => y (some j)) := by
  funext i
  simp [border, mulVec, dotProduct, Fintype.sum_option, mul_comm]

theorem tangent_lift (M₀ M₁ : Matrix m n ℂ) (hmax : ∀ t : ℂ, (M₀ + t • M₁).rank ≤ M₀.rank)
    (z : n → ℂ) (hz : M₀ *ᵥ z = 0) : ∃ ż, M₀ *ᵥ ż + M₁ *ᵥ z = 0 := by
  classical
  by_contra hcon
  push_neg at hcon
  set v := M₁ *ᵥ z
  have hv : v ∉ LinearMap.range M₀.mulVecLin := by
    rintro ⟨y, hy⟩
    apply hcon (-y)
    simp only [Matrix.mulVecLin_apply] at hy
    rw [mulVec_neg, hy, neg_add_cancel]
  have hv0 : v ≠ 0 := fun h => hv (h ▸ Submodule.zero_mem _)
  -- rank of the bordered matrix at `t = 0`
  have h0 : M₀.rank + 1 ≤ (border M₀ M₁ v 0).rank := by
    have hle : LinearMap.range M₀.mulVecLin ⊔ Submodule.span ℂ {v} ≤
        LinearMap.range (border M₀ M₁ v 0).mulVecLin := by
      apply sup_le
      · rintro _ ⟨y, rfl⟩
        refine ⟨fun o => match o with | none => 0 | some j => y j, ?_⟩
        simp only [Matrix.mulVecLin_apply, border_mulVec, zero_smul, add_zero, zero_add]
      · rw [Submodule.span_le, Set.singleton_subset_iff]
        refine ⟨fun o => match o with | none => 1 | some _ => 0, ?_⟩
        simp only [Matrix.mulVecLin_apply, border_mulVec, one_smul]
        show v + (M₀ + (0 : ℂ) • M₁) *ᵥ 0 = v
        rw [mulVec_zero, add_zero]
    have hinf : LinearMap.range M₀.mulVecLin ⊓ Submodule.span ℂ {v} = ⊥ := by
      rw [eq_bot_iff]
      intro w ⟨hw1, hw2⟩
      obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hw2
      by_cases hc : c = 0
      · simp [hc]
      · exact absurd ((Submodule.smul_mem_iff _ hc).1 hw1) hv
    have := Submodule.finrank_sup_add_finrank_inf_eq (LinearMap.range M₀.mulVecLin)
      (Submodule.span ℂ {v})
    rw [hinf, finrank_bot, add_zero, finrank_span_singleton hv0] at this
    have := Submodule.finrank_mono hle
    rw [← Matrix.finrank_range_mulVecLin, ← Matrix.finrank_range_mulVecLin]
    omega
  -- for `t ≠ 0` the border adds nothing
  have ht : ∀ t : ℂ, t ≠ 0 → (border M₀ M₁ v t).rank ≤ M₀.rank := by
    intro t htne
    refine le_trans ?_ (hmax t)
    rw [← Matrix.finrank_range_mulVecLin, ← Matrix.finrank_range_mulVecLin]
    apply Submodule.finrank_mono
    rintro _ ⟨y, rfl⟩
    refine ⟨(y none / t) • z + fun j => y (some j), ?_⟩
    simp only [Matrix.mulVecLin_apply, border_mulVec, mulVec_add, mulVec_smul]
    rw [Matrix.add_mulVec, hz, Matrix.smul_mulVec]
    simp only [zero_add, smul_smul, v]
    rw [div_mul_cancel₀ _ htne]
  -- a nonzero minor at `t = 0` survives at some `t ≠ 0`
  obtain ⟨ρ, κ, hdet⟩ := CirclePlan.Poly.exists_submatrix_det_ne_zero (border M₀ M₁ v 0)
  let Np : Matrix m (Option n) ℂ[X] := Matrix.of fun i o => match o with
    | none => C (v i)
    | some j => C (M₀ i j) + X * C (M₁ i j)
  have hev : ∀ t : ℂ, (Np.map (eval t)) = border M₀ M₁ v t := by
    intro t; ext i o
    cases o <;> simp only [Np, border, Matrix.map_apply, Matrix.of_apply, eval_C, eval_add,
      eval_mul, eval_X, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  set p := (Np.submatrix ρ κ).det
  have hpev : ∀ t, p.eval t = ((border M₀ M₁ v t).submatrix ρ κ).det := by
    intro t
    rw [← hev t]
    have := RingHom.map_det (evalRingHom t) (Np.submatrix ρ κ)
    rw [coe_evalRingHom] at this
    rw [this]; rfl
  have hp : p ≠ 0 := fun h => hdet (by rw [← hpev 0, h, eval_zero])
  obtain ⟨t, ht'⟩ := Infinite.exists_notMem_finset (insert 0 p.roots.toFinset)
  rw [Finset.mem_insert, not_or, Multiset.mem_toFinset, mem_roots hp, IsRoot.def] at ht'
  have hk := CirclePlan.Poly.le_rank_of_det_submatrix_ne_zero _ ρ κ
    (by rw [← hpev t]; exact ht'.2)
  have := ht t ht'.1
  omega

end Circle.Grid
