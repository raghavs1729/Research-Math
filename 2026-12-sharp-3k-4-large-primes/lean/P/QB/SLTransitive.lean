import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.Basic.Complex.Basic

/-!
# QB/SLTransitive — DC3: with a spare dimension `SL(b)` is transitive on independent `k`-tuples

LARGEPRIMES §9.4 (quarter/orbit.md, geometry/companion.md; w3 paper part `lem:w3-cp`): for `k < b`,
any two linearly independent `k`-tuples of `ℂ^b` are related by an element of `SL(b, ℂ)`. Proof: extend
both tuples to bases (`Basis.sumExtend`), match the complements (same cardinality `b − k > 0`), and divide
one complementary vector by the determinant of the resulting change of basis.

Proved for any field `K` (the original statement is `K = ℂ`, `sl_transitive_spare'` below).
-/

open Module Matrix

noncomputable section

namespace Circle.QB

lemma sumExtend_inl {K V ι : Type*} [Field K] [AddCommGroup V] [Module K V] {v : ι → V}
    (hv : LinearIndependent K v) (i : ι) : Basis.sumExtend hv (Sum.inl i) = v i := by
  simp only [Basis.sumExtend, Basis.reindex_apply, Basis.coe_extend]
  rfl

/-- **DC3**, over any field. -/
theorem sl_transitive_spare_field {K : Type*} [Field K] {b k : ℕ} (hk : k < b)
    (v w : Fin k → Fin b → K) (hv : LinearIndependent K v) (hw : LinearIndependent K w) :
    ∃ g : Matrix.SpecialLinearGroup (Fin b) K, ∀ i, (g : Matrix (Fin b) (Fin b) K) *ᵥ v i = w i := by
  classical
  let Bv := Basis.sumExtend hv
  let Bw := Basis.sumExtend hw
  have hfin : ∀ {I : Type _} (B : Basis (Fin k ⊕ I) K (Fin b → K)), Finite I ∧ Nat.card I = b - k := by
    intro I B
    have : Finite (Fin k ⊕ I) := Module.Finite.finite_basis B
    have hI : Finite I := Finite.of_injective (Sum.inr : I → Fin k ⊕ I) Sum.inr_injective
    refine ⟨hI, ?_⟩
    have h := Module.finrank_eq_nat_card_basis B
    rw [Module.finrank_fin_fun, Nat.card_sum, Nat.card_eq_fintype_card, Fintype.card_fin] at h
    omega
  obtain ⟨hIv, hcV⟩ := hfin Bv
  obtain ⟨hIw, hcW⟩ := hfin Bw
  obtain ⟨e⟩ : Nonempty ((Basis.sumExtendIndex hw) ≃ (Basis.sumExtendIndex hv)) :=
    Finite.card_eq.1 (hcW.trans hcV.symm)
  have hne : Nonempty (Basis.sumExtendIndex hv) := by
    exact Finite.card_pos_iff.1 (by omega)
  obtain ⟨j₀⟩ := hne
  have := Fintype.ofFinite (Basis.sumExtendIndex hv)
  let Bw' : Basis (Fin k ⊕ (Basis.sumExtendIndex hv)) K (Fin b → K) :=
    Bw.reindex (Equiv.sumCongr (Equiv.refl _) e)
  have hBw' : ∀ i, Bw' (Sum.inl i) = w i := fun i => by
    simp only [Bw', Basis.reindex_apply, Equiv.sumCongr_symm, Equiv.sumCongr_apply, Sum.map_inl,
      Equiv.refl_symm, Equiv.refl_apply]
    exact sumExtend_inl hw i
  set δ := Bv.det Bw'
  have hδ : IsUnit δ := Bv.isUnit_det Bw'
  let u : Fin k ⊕ (Basis.sumExtendIndex hv) → Kˣ := fun j => if j = Sum.inr j₀ then hδ.unit⁻¹ else 1
  let Bw'' := Bw'.unitsSMul u
  let f : (Fin b → K) ≃ₗ[K] (Fin b → K) := Bv.equiv Bw'' (Equiv.refl _)
  have hfB : (f : (Fin b → K) →ₗ[K] (Fin b → K)) ∘ Bv = Bw'' := by
    funext j; simp [f, Basis.equiv_apply]
  have hdet : LinearMap.det (f : (Fin b → K) →ₗ[K] (Fin b → K)) = 1 := by
    have h := Bv.det_comp (f : (Fin b → K) →ₗ[K] (Fin b → K)) Bv
    rw [hfB, Bv.det_self, mul_one] at h
    rw [← h]
    have : (Bw'' : Fin k ⊕ (Basis.sumExtendIndex hv) → Fin b → K) = fun j => (u j : K) • Bw' j := by
      funext j; exact Basis.unitsSMul_apply j
    rw [this, AlternatingMap.map_smul_univ, smul_eq_mul]
    have hprod : ∏ j, (u j : K) = δ⁻¹ := by
      simp only [u]
      rw [Finset.prod_eq_single (Sum.inr j₀)]
      · simp
      · intro j _ hj; simp [hj]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [hprod, inv_mul_cancel₀ hδ.ne_zero]
  refine ⟨⟨LinearMap.toMatrix' (f : (Fin b → K) →ₗ[K] (Fin b → K)), by
    rw [LinearMap.det_toMatrix', hdet]⟩, fun i => ?_⟩
  change LinearMap.toMatrix' (f : (Fin b → K) →ₗ[K] (Fin b → K)) *ᵥ v i = w i
  rw [LinearMap.toMatrix'_mulVec, ← sumExtend_inl hv i]
  change f (Bv (Sum.inl i)) = w i
  rw [Basis.equiv_apply, Equiv.refl_apply, Basis.unitsSMul_apply, hBw']
  simp [u]

/-- **DC3** exactly as stated by outline (`Circle.sl_transitive_spare`, `QSmallStatements.lean`). -/
theorem sl_transitive_spare' {b k : ℕ} (hk : k < b) (v w : Fin k → Fin b → ℂ)
    (hv : LinearIndependent ℂ v) (hw : LinearIndependent ℂ w) :
    ∃ g : Matrix.SpecialLinearGroup (Fin b) ℂ, ∀ i, (g : Matrix (Fin b) (Fin b) ℂ) *ᵥ v i = w i :=
  sl_transitive_spare_field hk v w hv hw

end Circle.QB
