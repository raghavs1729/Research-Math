import P.Claim4.GForm

/-!
# The kernel of `gMat` is the radical of the combination of second forms (`gMat_rad`)

The identity `toLinearMap₂' gMat = δ • (∑ coefₐ βₐ) ∘ (blkK, blkK)` of `rank_gMat` (GForm.lean), read on kernels.
-/

open Matrix Module

noncomputable section

namespace Claim4

section field

variable {K : Type*} [Field K] {n k m : Type*} [Fintype n] [DecidableEq n] [Fintype k] [DecidableEq k]
  [Fintype m] {X : Type*} [AddCommGroup X] [Module K X]

variable (L : X →ₗ[K] (n → K) →ₗ[K] (n → K) →ₗ[K] K) (Lm : X → Matrix n n K)
  (hLm : ∀ ξ, L ξ = Matrix.toLinearMap₂' K (Lm ξ))

include hLm in
/-- **the kernel of `gMat` is the radical of the combination** (through `blkK`) -/
theorem gMat_rad {ξ₀ : X} (r c : k → n) (hδ : ((Lm ξ₀).submatrix r c).det ≠ 0)
    (hrk : (Lm ξ₀).rank = Fintype.card k) (halt : (Lm ξ₀)ᵀ = -Lm ξ₀)
    (hkill : ∀ ξ (h l : n → K), L ξ₀ h = 0 → L ξ₀ l = 0 → L ξ h l = 0)
    (p q : m → X) (coef : m → K) (β : m → LinearMap.BilinForm K (LinearMap.ker (L ξ₀)))
    (hβ : ∀ a, IsSecond L ξ₀ (p a) (q a) (β a))
    (w : n → K) (hw : gMat (Lm ξ₀) r c coef (fun a => Lm (p a)) (fun a => Lm (q a)) *ᵥ w = 0)
    (hKw : L ξ₀ (blkK (Lm ξ₀) r c *ᵥ w) = 0) (h : LinearMap.ker (L ξ₀)) :
    (∑ a, coef a • β a) h ⟨blkK (Lm ξ₀) r c *ᵥ w, hKw⟩ = 0 := by
  set M := Lm ξ₀
  set δ := (M.submatrix r c).det
  set A := blkA M r c
  set Kb := blkK M r c
  have hker : ∀ w, L ξ₀ w = 0 ↔ M *ᵥ w = 0 := mem_ker_iff L Lm hLm halt
  have hLv : ∀ ξ (w v : n → K), L ξ w v = w ⬝ᵥ (Lm ξ *ᵥ v) := fun ξ w v => by
    rw [hLm, Matrix.toLinearMap₂'_apply']
  -- the spanning map onto the kernel
  have hKker : ∀ u, L ξ₀ (Kb *ᵥ u) = 0 := fun u => by
    rw [hker, Matrix.mulVec_mulVec, mul_blkK hδ hrk, Matrix.zero_mulVec]
  let κ : (n → K) →ₗ[K] LinearMap.ker (L ξ₀) :=
    { toFun := fun u => ⟨Kb *ᵥ u, hKker u⟩
      map_add' := fun u v => Subtype.ext (Matrix.mulVec_add _ _ _)
      map_smul' := fun s u => Subtype.ext (Matrix.mulVec_smul _ _ _) }
  have hκ : Function.Surjective κ := by
    intro h
    refine ⟨δ⁻¹ • (h : n → K), Subtype.ext ?_⟩
    show Kb *ᵥ (δ⁻¹ • (h : n → K)) = h
    rw [Matrix.mulVec_smul, blkK_mulVec_of_ker ((hker _).1 h.2), smul_smul, inv_mul_cancel₀ hδ, one_smul]
  -- responses
  have hL0 : ∀ (w v : n → K), L ξ₀ w v = w ⬝ᵥ (M *ᵥ v) := hLv ξ₀
  have key : ∀ (B : Matrix n n K) (h z : n → K), (Bᵀ *ᵥ h) ⬝ᵥ z = h ⬝ᵥ (B *ᵥ z) := fun B h z => by
    rw [Matrix.mulVec_transpose, ← Matrix.dotProduct_mulVec]
  have key' : ∀ (B : Matrix n n K) (h z : n → K), h ⬝ᵥ (Bᵀ *ᵥ z) = (B *ᵥ h) ⬝ᵥ z := fun B h z => by
    rw [dotProduct_comm, key, dotProduct_comm]
  have hφ : ∀ (ξ : X) (h : LinearMap.ker (L ξ₀)) v, M *ᵥ v = 0 →
      ((Lm ξ)ᵀ *ᵥ (h : n → K)) ⬝ᵥ v = 0 := fun ξ h v hv => by
    rw [key, ← hLv]
    exact hkill ξ h v h.2 ((hker v).2 hv)
  have hresp : ∀ (ξ : X) (h : LinearMap.ker (L ξ₀)),
      L ξ₀ (δ⁻¹ • (A ᵀ *ᵥ ((Lm ξ)ᵀ *ᵥ (h : n → K)))) = L ξ h := by
    intro ξ h
    have hR : Mᵀ *ᵥ (Aᵀ *ᵥ ((Lm ξ)ᵀ *ᵥ (h : n → K))) = δ • ((Lm ξ)ᵀ *ᵥ (h : n → K)) :=
      blk_response hδ hrk _ (hφ ξ h)
    refine LinearMap.ext fun v => ?_
    rw [hL0, hLv, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.mulVec_smul, hR, smul_smul,
      inv_mul_cancel₀ hδ, one_smul, key]
  have hβval : ∀ a (h l : LinearMap.ker (L ξ₀)),
      β a h l = -δ⁻¹ * ((h : n → K) ⬝ᵥ ((Lm (p a) * A * (Lm (q a))ᵀ) *ᵥ (l : n → K))) := by
    intro a h l
    rw [hβ a h l _ _ (hresp (p a) h) (hresp (q a) l)]
    have hR : Mᵀ *ᵥ (Aᵀ *ᵥ ((Lm (q a))ᵀ *ᵥ (l : n → K))) = δ • ((Lm (q a))ᵀ *ᵥ (l : n → K)) :=
      blk_response hδ hrk _ (hφ (q a) l)
    rw [halt, Matrix.neg_mulVec] at hR
    have hR' : M *ᵥ (Aᵀ *ᵥ ((Lm (q a))ᵀ *ᵥ (l : n → K))) = -(δ • ((Lm (q a))ᵀ *ᵥ (l : n → K))) := by
      rw [← hR, neg_neg]
    rw [hL0, Matrix.mulVec_smul, hR', smul_neg, smul_smul, inv_mul_cancel₀ hδ, one_smul, dotProduct_neg,
      smul_dotProduct, Matrix.mulVec_mulVec, ← Matrix.transpose_mul, key, Matrix.mulVec_mulVec,
      smul_eq_mul, ← neg_mul]
  have hκu : ∀ u, ((κ u : LinearMap.ker (L ξ₀)) : n → K) = Kb *ᵥ u := fun _ => rfl
  -- the identity `toLinearMap₂' gMat = δ • (∑ coefₐ βₐ) ∘ κ`
  have hid : Matrix.toLinearMap₂' K (gMat M r c coef (fun a => Lm (p a)) (fun a => Lm (q a))) =
      δ • (∑ a, coef a • β a).compl₁₂ κ κ := by
    refine LinearMap.ext fun u => LinearMap.ext fun u' => ?_
    rw [Matrix.toLinearMap₂'_apply', LinearMap.smul_apply, LinearMap.smul_apply,
      LinearMap.compl₁₂_apply]
    simp only [LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul, hβval, hκu]
    simp only [gMat, Matrix.neg_mulVec, dotProduct_neg, ← Matrix.mulVec_mulVec, key', Matrix.sum_mulVec,
      Matrix.smul_mulVec, dotProduct_sum, dotProduct_smul, smul_eq_mul]
    rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    field_simp
    rfl
  obtain ⟨u', rfl⟩ := hκ h
  have e := LinearMap.congr_fun (LinearMap.congr_fun hid u') w
  rw [Matrix.toLinearMap₂'_apply', hw, dotProduct_zero, LinearMap.smul_apply, LinearMap.smul_apply,
    LinearMap.compl₁₂_apply, smul_eq_mul] at e
  exact (mul_eq_zero.1 e.symm).resolve_left hδ

end field

end Claim4
