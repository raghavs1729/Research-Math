import Mathlib

/-!
# S3/Mult17Det — determinants of polynomial matrices: kernels at a point and roots

Linear algebra for `InputsGeneric` (w2-a6.tex, Lemma `lem:w2-inputs`(a)–(b): the zeros of `det G_i` are simple,
so `G_i(T_n)ᵀ` has corank one).
* `pow_card_dvd_det_of_cols`: if `p` divides every entry of the columns in `S`, then `p ^ |S|` divides `det A`.
* `pow_finrank_ker_dvd_det`: `(X − c) ^ dim ker M(c) ∣ det M` for a square matrix `M` over `ℂ[X]`.
* `natDegree_det_le`: `natDegree (det M) ≤ Σ_j` (column degree bound).
* `sum_rootMultiplicity_le`: `Σ_{c ∈ S} mult_c p ≤ natDegree p`.
-/

open Polynomial Matrix Module

noncomputable section

namespace S3.M17

theorem pow_card_dvd_det_of_cols {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommRing R] (A : Matrix ι ι R)
    (p : R) (S : Finset ι) (h : ∀ j ∈ S, ∀ i, p ∣ A i j) : p ^ S.card ∣ A.det := by
  rw [det_apply]
  refine Finset.dvd_sum fun σ _ => ?_
  rw [Units.smul_def, zsmul_eq_mul]
  refine dvd_mul_of_dvd_right ?_ _
  rw [← Finset.prod_mul_prod_compl S, ← Finset.prod_const]
  exact dvd_mul_of_dvd_left (Finset.prod_dvd_prod_of_dvd _ _ fun j hj => h j hj (σ j)) _

theorem pow_finrank_ker_dvd_det {ι : Type*} [Fintype ι] [DecidableEq ι] (M : Matrix ι ι ℂ[X]) (c : ℂ) :
    (X - C c) ^ finrank ℂ (LinearMap.ker (M.map (eval c)).mulVecLin) ∣ M.det := by
  classical
  set K := LinearMap.ker (M.map (eval c)).mulVecLin
  obtain ⟨K', hK⟩ := Submodule.exists_isCompl K
  let b1 := Module.finBasis ℂ K
  let b2 := Module.finBasis ℂ K'
  let B := (b1.prod b2).map (Submodule.prodEquivOfIsCompl K K' hK)
  have hcard : Fintype.card (Fin (finrank ℂ K) ⊕ Fin (finrank ℂ K')) = Fintype.card ι := by
    rw [← Module.finrank_eq_card_basis B, Module.finrank_fintype_fun_eq_card]
  let e := Fintype.equivOfCardEq hcard
  let B' := B.reindex e
  have hB1 : ∀ i, B (Sum.inl i) = (b1 i : ι → ℂ) := by
    intro i; simp [B, Submodule.coe_prodEquivOfIsCompl']
  let P : Matrix ι ι ℂ := fun i j => B' j i
  have hP : P = (Pi.basisFun ℂ ι).toMatrix B' := by
    ext i j; simp [P, Basis.toMatrix_apply]
  have hPu : IsUnit P.det := by
    rw [hP, ← Basis.det_apply]; exact Basis.isUnit_det _ _
  set S : Finset ι := Finset.univ.image fun i => e (Sum.inl i)
  have hS : S.card = finrank ℂ K := by
    rw [Finset.card_image_of_injective _ (show Function.Injective (fun i => e (Sum.inl i)) from
      e.injective.comp Sum.inl_injective), Finset.card_univ, Fintype.card_fin]
  have hdvd : (X - C c) ^ S.card ∣ (M * P.map C).det := by
    refine pow_card_dvd_det_of_cols _ _ S fun j hj i => ?_
    obtain ⟨t, -, rfl⟩ := Finset.mem_image.1 hj
    rw [dvd_iff_isRoot, IsRoot, Matrix.mul_apply, eval_finsetSum]
    have hmem : (b1 t : ι → ℂ) ∈ K := (b1 t).2
    rw [LinearMap.mem_ker, mulVecLin_apply] at hmem
    have := congrFun hmem i
    simp only [mulVec, dotProduct, map_apply, Pi.zero_apply] at this
    convert this using 2 with l
    rw [Matrix.map_apply, eval_mul, eval_C]
    simp only [P, B', Basis.reindex_apply, Equiv.symm_apply_apply, hB1]
  rw [hS, det_mul, show P.map C = (C : ℂ →+* ℂ[X]).mapMatrix P from rfl, ← RingHom.map_det] at hdvd
  exact (IsUnit.dvd_mul_right (hPu.map C)).1 hdvd

theorem natDegree_det_le {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommRing R] (M : Matrix ι ι R[X])
    (d : ι → ℕ) (h : ∀ i j, (M i j).natDegree ≤ d j) : M.det.natDegree ≤ ∑ j, d j := by
  rw [det_apply]
  refine natDegree_sum_le_of_forall_le _ _ fun σ _ => ?_
  rw [Units.smul_def, zsmul_eq_mul]
  refine (natDegree_mul_le).trans ?_
  rw [natDegree_intCast, zero_add]
  exact (natDegree_prod_le _ _).trans (Finset.sum_le_sum fun j _ => h _ _)

theorem sum_rootMultiplicity_le (p : ℂ[X]) (S : Finset ℂ) :
    ∑ c ∈ S, rootMultiplicity c p ≤ p.natDegree := by
  classical
  calc ∑ c ∈ S, rootMultiplicity c p = ∑ c ∈ S, p.roots.count c := by simp [count_roots]
    _ ≤ ∑ c ∈ S ∪ p.roots.toFinset, p.roots.count c :=
        Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_left fun _ _ _ => Nat.zero_le _
    _ = ∑ c ∈ p.roots.toFinset, p.roots.count c := by
        refine (Finset.sum_subset Finset.subset_union_right fun c _ hc => ?_).symm
        exact Multiset.count_eq_zero.2 fun h => hc (Multiset.mem_toFinset.2 h)
    _ = Multiset.card p.roots := Multiset.toFinset_sum_count_eq _
    _ ≤ p.natDegree := card_roots' p

end S3.M17
