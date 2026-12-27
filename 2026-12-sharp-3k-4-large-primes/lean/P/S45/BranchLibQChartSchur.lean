import P.S45.BranchLibQBase
import P.S45.BranchLibQChartPencil
import Mathlib.LinearAlgebra.QuadraticForm.Basic
import Mathlib.LinearAlgebra.Matrix.SchurComplement

/-!
# Linear algebra for B3.6 (b): rank bounds on lines give an isotropic radical

w2-a6.tex, proof of Lemma `w2-central`(a),(b). `Kv` a vector space, `H ≤ Kv`, `β` symmetric bilinear.

* `LineBound β H b`: every `(b+1) × (b+1)` Gram minor of `β` on `H ⊕ ℂ w` vanishes, for every `w`;
* `schur_zero`: if `β` has `LineBound` and a nonsingular principal `b × b` minor on vectors `g` of `H`, the Schur
  residual of `β` with respect to `g` vanishes on all of `Kv` (polarization);
* `isotropic`: if moreover every `β₀ + λ B` has `LineBound`, then `B` vanishes on the `β₀`-orthogonal of the `g`;
* `exists_principal_sym`: a symmetric form with a nonsingular `b × b` minor on `H` has a nonsingular principal one.
-/

open Matrix Module Filter Topology

noncomputable section

set_option linter.unusedSectionVars false

namespace S3Q
open S3

variable {Kv : Type*} [AddCommGroup Kv] [Module ℂ Kv]

/-- Gram matrix -/
def Gm {ι : Type*} (β : Kv →ₗ[ℂ] Kv →ₗ[ℂ] ℂ) (g g' : ι → Kv) : Matrix ι ι ℂ := Matrix.of fun i j => β (g i) (g' j)

/-- rank at most `b` on every `H ⊕ ℂ w` -/
def LineBound (β : Kv →ₗ[ℂ] Kv →ₗ[ℂ] ℂ) (H : Submodule ℂ Kv) (b : ℕ) : Prop :=
  ∀ (w : Kv) (h h' : Fin b ⊕ Unit → Kv), (∀ i, h i ∈ H ⊔ ℂ ∙ w) → (∀ i, h' i ∈ H ⊔ ℂ ∙ w) →
    (Gm β h h').det = 0

theorem dot_mulVec_symm {b : ℕ} (M : Matrix (Fin b) (Fin b) ℂ) (hM : Mᵀ = M) (x y : Fin b → ℂ) :
    x ⬝ᵥ (M *ᵥ y) = y ⬝ᵥ (M *ᵥ x) := by
  rw [dotProduct_mulVec, dotProduct_comm, ← vecMul_transpose, hM]

variable (β : Kv →ₗ[ℂ] Kv →ₗ[ℂ] ℂ) (H : Submodule ℂ Kv) {b : ℕ}

/-- the Schur residual -/
def schurR (g : Fin b → Kv) (a a' : Kv) : ℂ :=
  β a a' - (fun j => β a (g j)) ⬝ᵥ ((Gm β g g)⁻¹ *ᵥ fun i => β (g i) a')

theorem gram_block (g : Fin b → Kv) (hG : (Gm β g g).det ≠ 0) (a a' : Kv) :
    (Gm β (Sum.elim g fun _ : Unit => a) (Sum.elim g fun _ : Unit => a')).det =
      (Gm β g g).det * schurR β g a a' := by
  have : Invertible (Gm β g g) := (Gm β g g).invertibleOfIsUnitDet (Ne.isUnit hG)
  have e : Gm β (Sum.elim g fun _ : Unit => a) (Sum.elim g fun _ : Unit => a') =
      fromBlocks (Gm β g g) (Matrix.of fun i (_ : Unit) => β (g i) a')
        (Matrix.of fun (_ : Unit) j => β a (g j)) (Matrix.of fun _ _ => β a a') := by
    ext i j
    rcases i with i | i <;> rcases j with j | j <;> rfl
  rw [e, det_fromBlocks₁₁, Matrix.det_unique (n := Unit), invOf_eq_nonsing_inv]
  congr 1
  simp only [Matrix.sub_apply, Matrix.of_apply, schurR, Matrix.mul_apply, dotProduct, mulVec]
  congr 1
  simp only [Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

variable {β H}

theorem schurR_add_left (g : Fin b → Kv) (a₁ a₂ a' : Kv) :
    schurR β g (a₁ + a₂) a' = schurR β g a₁ a' + schurR β g a₂ a' := by
  simp only [schurR, map_add, LinearMap.add_apply]
  rw [show (fun j => β a₁ (g j) + β a₂ (g j)) = (fun j => β a₁ (g j)) + (fun j => β a₂ (g j)) from rfl,
    add_dotProduct]
  ring

theorem schurR_add_right (g : Fin b → Kv) (a a'₁ a'₂ : Kv) :
    schurR β g a (a'₁ + a'₂) = schurR β g a a'₁ + schurR β g a a'₂ := by
  simp only [schurR, map_add]
  rw [show (fun i => β (g i) a'₁ + β (g i) a'₂) = (fun i => β (g i) a'₁) + (fun i => β (g i) a'₂) from rfl,
    mulVec_add, dotProduct_add]
  ring

/-- **the Schur residual vanishes** -/
theorem schur_zero (hsym : ∀ a a', β a a' = β a' a) (hA1 : LineBound β H b) (g : Fin b → Kv)
    (hg : ∀ i, g i ∈ H) (hG : (Gm β g g).det ≠ 0) (a a' : Kv) : schurR β g a a' = 0 := by
  have hS : ∀ w a a', a ∈ H ⊔ ℂ ∙ w → a' ∈ H ⊔ ℂ ∙ w → schurR β g a a' = 0 := by
    intro w a a' ha ha'
    have h1 := hA1 w (Sum.elim g fun _ => a) (Sum.elim g fun _ => a')
      (by rintro (i | i); exacts [Submodule.mem_sup_left (hg i), ha])
      (by rintro (i | i); exacts [Submodule.mem_sup_left (hg i), ha'])
    rw [gram_block β g hG] at h1
    exact (mul_eq_zero.1 h1).resolve_left hG
  have hsymS : ∀ a a', schurR β g a a' = schurR β g a' a := by
    intro a a'
    have hGt : (Gm β g g)ᵀ = Gm β g g := by ext i j; exact hsym _ _
    have hGinv : ((Gm β g g)⁻¹)ᵀ = (Gm β g g)⁻¹ := by rw [transpose_nonsing_inv, hGt]
    simp only [schurR]
    rw [hsym a a', show (fun i => β (g i) a') = fun i => β a' (g i) from funext fun i => hsym _ _,
      show (fun i => β (g i) a) = fun i => β a (g i) from funext fun i => hsym _ _,
      dot_mulVec_symm _ hGinv]
  have hmem : ∀ w : Kv, w ∈ H ⊔ ℂ ∙ w := fun w => Submodule.mem_sup_right (Submodule.mem_span_singleton_self w)
  have h1 := hS (a + a') (a + a') (a + a') (hmem _) (hmem _)
  rw [schurR_add_left, schurR_add_right, schurR_add_right, hS a a a (hmem a) (hmem a),
    hS a' a' a' (hmem a') (hmem a'), hsymS a' a] at h1
  have : 2 * schurR β g a a' = 0 := by linear_combination h1
  simpa using this

/-- the decomposition `Kv = span g ⊕ (span g)^⊥` -/
theorem exists_orth_decomp (hsym : ∀ a a', β a a' = β a' a) (g : Fin b → Kv) (hG : (Gm β g g).det ≠ 0)
    (k : Kv) : ∃ c : Fin b → ℂ, ∀ j, β (k - ∑ i, c i • g i) (g j) = 0 := by
  refine ⟨(Gm β g g)⁻¹ *ᵥ fun i => β k (g i), fun j => ?_⟩
  have key : Gm β g g *ᵥ ((Gm β g g)⁻¹ *ᵥ fun i => β k (g i)) = fun i => β k (g i) := by
    rw [mulVec_mulVec, mul_nonsing_inv _ (Ne.isUnit hG), one_mulVec]
  have h := congrFun key j
  simp only [mulVec, dotProduct, Gm, Matrix.of_apply] at h
  rw [map_sub, LinearMap.sub_apply, map_sum, LinearMap.sum_apply]
  simp only [map_smul, LinearMap.smul_apply, smul_eq_mul]
  rw [sub_eq_zero, ← h]
  exact Finset.sum_congr rfl fun i _ => by rw [hsym (g j) (g i)]; simp only [mulVec, dotProduct, Gm]; ring

/-- **isotropy of the radical** -/
theorem isotropic (β₀ Bs : Kv →ₗ[ℂ] Kv →ₗ[ℂ] ℂ) (hsym : ∀ (lam : ℂ) a a', (β₀ + lam • Bs) a a' = (β₀ + lam • Bs) a' a)
    (hA1 : ∀ lam : ℂ, LineBound (β₀ + lam • Bs) H b) (g : Fin b → Kv) (hg : ∀ i, g i ∈ H)
    (hG : (Gm β₀ g g).det ≠ 0) {r r' : Kv} (hr : ∀ j, β₀ r (g j) = 0) (hr' : ∀ j, β₀ r' (g j) = 0) :
    Bs r r' = 0 := by
  have hsym0 : ∀ a a', β₀ a a' = β₀ a' a := fun a a' => by simpa using hsym 0 a a'
  have hsymB : ∀ a a', Bs a a' = Bs a' a := fun a a' => by
    have := hsym 1 a a'
    simp only [LinearMap.add_apply, LinearMap.smul_apply, one_smul, hsym0 a a'] at this
    exact add_left_cancel this
  -- `β₀ r r' = 0`
  have h0 : β₀ r r' = 0 := by
    have := schur_zero (fun a a' => hsym0 a a') (by simpa using hA1 0) g hg hG r r'
    rw [schurR, show (fun j => β₀ r (g j)) = 0 from funext hr, zero_dotProduct, sub_zero] at this
    exact this
  set Gl : ℂ → Matrix (Fin b) (Fin b) ℂ := fun lam => Gm (β₀ + lam • Bs) g g
  have hGl : ∀ i j, ContDiffAt ℂ 0 (fun lam => Gl lam i j) 0 := fun i j => by
    have : (fun lam => Gl lam i j) = fun lam => β₀ (g i) (g j) + lam * Bs (g i) (g j) := by
      funext lam; simp [Gl, Gm]
    rw [this]; exact contDiffAt_const.add (contDiffAt_id.mul contDiffAt_const)
  have hGl0 : (Gl 0).det ≠ 0 := by simpa [Gl] using hG
  have cdet : ContinuousAt (fun lam => (Gl lam).det) 0 :=
    (contDiffAt_det' (f := Gl) hGl).continuousAt
  set u : Fin b → ℂ := fun j => Bs r (g j)
  set u' : Fin b → ℂ := fun i => Bs (g i) r'
  set φ : ℂ → ℂ := fun lam => lam * (u ⬝ᵥ ((Gl lam)⁻¹ *ᵥ u'))
  have cφ : ContinuousAt φ 0 := by
    refine continuousAt_id.mul ?_
    simp only [dotProduct, mulVec]
    exact tendsto_finsetSum _ fun j _ => continuousAt_const.mul (tendsto_finsetSum _ fun i _ =>
      (contDiffAt_inv_apply hGl hGl0 j i).continuousAt.mul continuousAt_const)
  have hev : ∀ᶠ lam in 𝓝[≠] (0 : ℂ), φ lam = Bs r r' := by
    filter_upwards [(cdet.eventually_ne hGl0).filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin]
      with lam hlam hlam0
    have hS := schur_zero (hsym lam) (hA1 lam) g hg hlam r r'
    simp only [schurR, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, hr, zero_add, h0] at hS
    have e1 : (fun j => lam * Bs r (g j)) = lam • u := rfl
    have e2 : (fun i => β₀ (g i) r' + lam * Bs (g i) r') = lam • u' := by
      funext i; simp [u', hsym0 (g i) r', hr' i]
    rw [e1, e2, mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, sub_eq_zero] at hS
    show lam * (u ⬝ᵥ ((Gl lam)⁻¹ *ᵥ u')) = Bs r r'
    have : lam * Bs r r' = lam * (lam * (u ⬝ᵥ ((Gl lam)⁻¹ *ᵥ u'))) := by rw [hS]
    exact (mul_left_cancel₀ hlam0 this).symm
  have h1 : Tendsto φ (𝓝[≠] 0) (𝓝 (φ 0)) := cφ.tendsto.mono_left nhdsWithin_le_nhds
  have h2 : Tendsto φ (𝓝[≠] 0) (𝓝 (Bs r r')) := tendsto_const_nhds.congr' (hev.mono fun _ h => h.symm)
  have := tendsto_nhds_unique h2 h1
  simpa [φ] using this

/-- **a nonsingular principal minor** of a symmetric form -/
theorem exists_principal_sym [FiniteDimensional ℂ Kv] (hsym : ∀ a ∈ H, ∀ a' ∈ H, β a a' = β a' a)
    (g g' : Fin b → Kv) (hg : ∀ i, g i ∈ H) (hg' : ∀ i, g' i ∈ H) (hG : (Gm β g g').det ≠ 0) :
    ∃ g'' : Fin b → Kv, (∀ i, g'' i ∈ H) ∧ (Gm β g'' g'').det ≠ 0 := by
  classical
  set B : LinearMap.BilinForm ℂ H := β.compl₁₂ H.subtype H.subtype
  have hB : LinearMap.IsSymm B := ⟨fun a a' => hsym _ a.2 _ a'.2⟩
  have : Invertible (2 : ℂ) := invertibleOfNonzero two_ne_zero
  obtain ⟨v, hv⟩ := LinearMap.BilinForm.exists_orthogonal_basis hB
  set d : Fin (finrank ℂ H) → ℂ := fun k => B (v k) (v k)
  set C : Matrix (Fin (finrank ℂ H)) (Fin b) ℂ := fun k i => v.repr ⟨g i, hg i⟩ k
  set C' : Matrix (Fin (finrank ℂ H)) (Fin b) ℂ := fun k i => v.repr ⟨g' i, hg' i⟩ k
  have hBv : ∀ k l, B (v k) (v l) = if k = l then d k else 0 := fun k l => by
    split_ifs with h
    · rw [h]
    · exact hv h
  have hexp : ∀ x x' : H, B x x' = ∑ k, v.repr x k * d k * v.repr x' k := by
    intro x x'
    conv_lhs => rw [← v.sum_repr x, ← v.sum_repr x']
    simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul, hBv,
      mul_ite, mul_zero, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true, Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ => by ring
  have hfac : Gm β g g' = Cᵀ * diagonal d * C' := by
    ext i j
    have := hexp ⟨g i, hg i⟩ ⟨g' j, hg' j⟩
    simp only [B, LinearMap.compl₁₂_apply, Submodule.subtype_apply] at this
    simp only [Gm, Matrix.of_apply, Matrix.mul_apply, Matrix.mul_diagonal, transpose_apply, this]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [C, C', diagonal_apply, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.sum_ite_eq, Finset.mem_univ,
      ite_true]
    try ring
  have hrank : b ≤ Fintype.card {k // d k ≠ 0} := by
    have h1 : (Gm β g g').rank = b := by
      rw [rank_of_isUnit _ ((Matrix.isUnit_iff_isUnit_det _).2 (Ne.isUnit hG)), Fintype.card_fin]
    rw [← rank_diagonal d, ← h1, hfac]
    exact (rank_mul_le_left _ _).trans (rank_mul_le_right _ _)
  obtain ⟨e⟩ : Nonempty (Fin b ↪ {k // d k ≠ 0}) := Function.Embedding.nonempty_of_card_le (by simpa using hrank)
  refine ⟨fun i => (v (e i).1 : Kv), fun i => (v (e i).1).2, ?_⟩
  have hdiag : Gm β (fun i => (v (e i).1 : Kv)) (fun i => (v (e i).1 : Kv)) = diagonal fun i => d (e i).1 := by
    ext i j
    simp only [Gm, Matrix.of_apply]
    have := hBv (e i).1 (e j).1
    simp only [B, LinearMap.compl₁₂_apply, Submodule.subtype_apply] at this
    rw [this]
    by_cases hij : i = j
    · subst hij; simp
    · have : (e i).1 ≠ (e j).1 := fun h => hij (e.injective (Subtype.ext h))
      simp [this, diagonal_apply_ne _ hij]
  rw [hdiag, det_diagonal]
  exact Finset.prod_ne_zero_iff.2 fun i _ => (e i).2

end S3Q
