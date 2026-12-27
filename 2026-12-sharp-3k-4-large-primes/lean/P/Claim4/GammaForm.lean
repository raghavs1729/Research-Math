import P.Claim4.Adapted

/-!
# The rank of `Γ` as the rank of a form on the kernel (paper Lemma schur2(c), basis-free)

For an adapted basis `D` of the pencil `M₀ + δ M` (Adapted.lean), a generalized inverse `Gi` of `M₀`
(`M₀ Gi M₀ = M₀`) and a matrix `Kb` whose columns span `ker M₀`:
`rank Γ = rank (Kbᵀ (M Gi M) Kb)` (`Adapted.rank_Γ_eq_form`).

The key identity (`Adapted.form_eq`): for `h, l ∈ ker M₀`,
`hᵀ M Gi M l = −(H h)₂ᵀ Γ (H l)₂` (the responses `w`, `w'` with `M₀ w = M l`, `M₀ᵀ w' = Mᵀ h` are explicit in
the adapted basis, and `M₀ Gi M₀ = M₀` removes `Gi`).
-/

open Matrix

set_option linter.unusedSectionVars false

noncomputable section

namespace Claim4

variable {K : Type*} [Field K] {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- entries of `Aᵀ X B` as dot products of columns -/
theorem conj_entry' {κ κ' : Type*} [Fintype κ] [Fintype κ'] [DecidableEq κ] [DecidableEq κ'] (A : Matrix ι κ K) (X : Matrix ι ι K)
    (B : Matrix ι κ' K) (u : κ) (u' : κ') :
    (Aᵀ * X * B) u u' = (A *ᵥ Pi.single u 1) ⬝ᵥ (X *ᵥ (B *ᵥ Pi.single u' 1)) := by
  rw [Matrix.mulVec_single_one, Matrix.mulVec_single_one]
  simp only [Matrix.mul_apply, Matrix.transpose_apply, dotProduct, Matrix.mulVec, Matrix.col_apply,
    Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

/-- `rank (Pᵀ Γ P) = rank Γ` when `P` has a right inverse -/
theorem rank_conjT_of_rightInv {s κ : Type*} [Fintype s] [DecidableEq s] [Fintype κ]
    (Γ : Matrix s s K) (P : Matrix s κ K) (Y : Matrix κ s K) (hY : P * Y = 1) :
    (Pᵀ * Γ * P).rank = Γ.rank := by
  apply le_antisymm
  · exact (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_right _ _)
  · have e : Γ = Yᵀ * (Pᵀ * Γ * P) * Y := by
      rw [show Yᵀ * (Pᵀ * Γ * P) * Y = (P * Y)ᵀ * Γ * (P * Y) by
        simp only [Matrix.transpose_mul, Matrix.mul_assoc], hY, Matrix.transpose_one, Matrix.one_mul,
        Matrix.mul_one]
    calc Γ.rank = (Yᵀ * (Pᵀ * Γ * P) * Y).rank := by rw [← e]
      _ ≤ _ := (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_right _ _)

namespace Adapted

variable {M₀ M : Matrix ι ι K} (D : Adapted M₀ M)

/-- the pairing with `M` from a kernel vector, in adapted coordinates -/
theorem dot_M_of_ker (h z : ι → K) (hh : M₀ *ᵥ h = 0) :
    h ⬝ᵥ (M *ᵥ z) = ((D.H *ᵥ h) ∘ Sum.inr) ⬝ᵥ (D.c *ᵥ ((D.H *ᵥ z) ∘ Sum.inl)) := by
  have h1 := (D.mulVec_M₀_eq_zero_iff h).1 hh
  rw [D.dot_conj M, D.h₁, D.mulVec_h₁, dotProduct, Fintype.sum_sum_type]
  have hz : ∀ i, (D.H *ᵥ h) (Sum.inl i) = 0 := fun i => congrFun h1 i
  simp only [hz, zero_mul, Finset.sum_const_zero, zero_add, Sum.elim_inr]
  rfl

/-- the left response -/
theorem dot_M₀_resp (p : Fin D.s → K) (z : ι → K) :
    (D.G *ᵥ Sum.elim (D.A⁻¹ᵀ *ᵥ (D.cᵀ *ᵥ p)) 0) ⬝ᵥ (M₀ *ᵥ z) =
      p ⬝ᵥ (D.c *ᵥ ((D.H *ᵥ z) ∘ Sum.inl)) := by
  rw [D.dot_conj M₀, D.h₀, D.HG_mulVec, D.mulVec_h₀, dotProduct, Fintype.sum_sum_type]
  simp only [Sum.elim_inl, Sum.elim_inr, Pi.zero_apply, zero_mul, Finset.sum_const_zero, add_zero]
  change (D.A⁻¹ᵀ *ᵥ (D.cᵀ *ᵥ p)) ⬝ᵥ (D.A *ᵥ ((D.H *ᵥ z) ∘ Sum.inl)) = _
  rw [Matrix.mulVec_transpose, Matrix.mulVec_transpose, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul,
    Matrix.nonsing_inv_mul _ D.hA, Matrix.vecMul_one, ← Matrix.dotProduct_mulVec]

/-- the right response: `M l = M₀ w` for `l ∈ ker M₀` -/
theorem M_mulVec_of_ker (l : ι → K) (hl : M₀ *ᵥ l = 0) :
    M *ᵥ l = M₀ *ᵥ (D.G *ᵥ Sum.elim (D.A⁻¹ *ᵥ (D.b *ᵥ ((D.H *ᵥ l) ∘ Sum.inr))) 0) := by
  have h1 := (D.mulVec_M₀_eq_zero_iff l).1 hl
  rw [D.mulVec_conj M, D.mulVec_conj M₀, D.h₀, D.h₁, D.HG_mulVec, D.mulVec_h₀, D.mulVec_h₁, h1]
  congr 1
  funext i
  rcases i with i | i
  · simp only [Sum.elim_inl, Function.comp_def, Matrix.mulVec_zero, zero_add]
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ D.hA, Matrix.one_mulVec]
  · simp

/-- **the form on the kernel**: `hᵀ M Gi M l = −(H h)₂ᵀ Γ (H l)₂` -/
theorem form_eq (Gi : Matrix ι ι K) (hGi : M₀ * Gi * M₀ = M₀) (h l : ι → K) (hh : M₀ *ᵥ h = 0)
    (hl : M₀ *ᵥ l = 0) :
    h ⬝ᵥ ((M * Gi * M) *ᵥ l) = -(((D.H *ᵥ h) ∘ Sum.inr) ⬝ᵥ (D.Γ *ᵥ ((D.H *ᵥ l) ∘ Sum.inr))) := by
  set u := (D.H *ᵥ h) ∘ Sum.inr
  set v := (D.H *ᵥ l) ∘ Sum.inr
  set w := D.G *ᵥ Sum.elim (D.A⁻¹ *ᵥ (D.b *ᵥ v)) 0
  set w' := D.G *ᵥ Sum.elim (D.A⁻¹ᵀ *ᵥ (D.cᵀ *ᵥ u)) 0
  have hw : M *ᵥ l = M₀ *ᵥ w := D.M_mulVec_of_ker l hl
  have hleft : ∀ z, h ⬝ᵥ (M *ᵥ z) = w' ⬝ᵥ (M₀ *ᵥ z) := fun z => by
    rw [D.dot_M_of_ker h z hh, D.dot_M₀_resp]
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hw, hleft, Matrix.mulVec_mulVec,
    Matrix.mulVec_mulVec, hGi, D.dot_M₀_resp, D.HG_mulVec]
  have e : (Sum.elim (D.A⁻¹ *ᵥ (D.b *ᵥ v)) 0 : Fin D.r ⊕ Fin D.s → K) ∘ Sum.inl = D.A⁻¹ *ᵥ (D.b *ᵥ v) := by
    funext i; rfl
  rw [e, Γ, gam, Matrix.neg_mulVec, dotProduct_neg, neg_neg, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
    Matrix.mul_assoc]

/-- **`rank Γ` is the rank of the form `Kbᵀ (M Gi M) Kb`** for any generalized inverse `Gi` of `M₀` and any `Kb`
whose columns span `ker M₀` -/
theorem rank_Γ_eq_form (Gi : Matrix ι ι K) (hGi : M₀ * Gi * M₀ = M₀) {κ : Type*} [Fintype κ] [DecidableEq κ]
    (Kb : Matrix ι κ K) (hK : M₀ * Kb = 0) (hspan : ∀ h, M₀ *ᵥ h = 0 → ∃ u, Kb *ᵥ u = h) :
    (Kbᵀ * (M * Gi * M) * Kb).rank = D.Γ.rank := by
  classical
  set P : Matrix (Fin D.s) κ K := Matrix.of fun i u => (D.H * Kb) (Sum.inr i) u
  have hP : ∀ x, P *ᵥ x = (D.H *ᵥ (Kb *ᵥ x)) ∘ Sum.inr := fun x => by
    funext i; simp [P, Matrix.mulVec_mulVec, Matrix.mulVec, dotProduct]
  have hKker : ∀ x, M₀ *ᵥ (Kb *ᵥ x) = 0 := fun x => by rw [Matrix.mulVec_mulVec, hK, Matrix.zero_mulVec]
  have hmat : Kbᵀ * (M * Gi * M) * Kb = -(Pᵀ * D.Γ * P) := by
    refine Matrix.ext fun a b => ?_
    rw [conj_entry', D.form_eq Gi hGi _ _ (hKker _) (hKker _), Matrix.neg_apply, conj_entry', hP, hP]
  -- a right inverse of `P`
  have hsurj : ∀ i : Fin D.s, ∃ x, P *ᵥ x = Pi.single i 1 := fun i => by
    obtain ⟨x, hx⟩ := hspan (D.G *ᵥ Sum.elim 0 (Pi.single i 1)) (by
      rw [D.mulVec_M₀_eq_zero_iff, D.HG_mulVec]; funext j; rfl)
    refine ⟨x, ?_⟩
    rw [hP, hx, D.HG_mulVec]
    funext j; rfl
  choose x hx using hsurj
  set Y : Matrix κ (Fin D.s) K := Matrix.of fun u i => x i u
  have hY : P * Y = 1 := by
    refine Matrix.ext fun i j => ?_
    have := congrFun (hx j) i
    simp only [Matrix.mulVec, dotProduct] at this
    simp only [Matrix.mul_apply, Y, Matrix.of_apply, this, Matrix.one_apply, Pi.single_apply]
  rw [hmat, show -(Pᵀ * D.Γ * P) = (-1 : K) • (Pᵀ * D.Γ * P) by rw [neg_one_smul],
    rank_smul_of_isUnit (isUnit_one.neg), rank_conjT_of_rightInv D.Γ P Y hY]

end Adapted

end Claim4
