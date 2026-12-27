import P.Claim4.R1Univ

/-!
# (R1): `rank Γ` as the rank of one `gMat`; adapted bases of Kronecker pencils; maps of Kronecker products

* `Adapted.rank_Γ_eq_gMat`: for an adapted basis `D` of `M₀ + δ M` (`M₀` alternating, block `M₀[r, c]` nonsingular of
  size `rank M₀`), `rank D.Γ = rank gMat(M₀, r, c, 1, M, Mᵀ)` (`= rank Kᵀ M blkA M K`);
* `kron_exists_adapted`: the Kronecker pencil of `kron_rank_Γ` has an adapted basis (same hypotheses);
* `kron_map`, `kronDirSum_map`: ring homomorphisms commute with `⊗ₖ` and fix `P_j`, `Q_j`.
-/

open Matrix Polynomial Module Kronecker

set_option linter.unusedSectionVars false

noncomputable section

namespace Claim4

open Circle

variable {K : Type*} [Field K]

section

variable {ι k : Type*} [Fintype ι] [DecidableEq ι] [Fintype k] [DecidableEq k]

/-- **`rank Γ` is the rank of one `gMat`** -/
theorem Adapted.rank_Γ_eq_gMat {M₀ M : Matrix ι ι K} (D : Adapted M₀ M) (r c : k → ι)
    (hδ : (M₀.submatrix r c).det ≠ 0) (hrk : M₀.rank = Fintype.card k) :
    D.Γ.rank = (gMat M₀ r c (fun _ : Unit => (1 : K)) (fun _ => M) (fun _ => Mᵀ)).rank := by
  set δ := (M₀.submatrix r c).det
  set Gi : Matrix ι ι K := δ⁻¹ • blkA M₀ r c
  have hGi : M₀ * Gi * M₀ = M₀ := by
    rw [Matrix.mul_smul, Matrix.smul_mul, mul_blkA_mul hδ hrk, smul_smul, inv_mul_cancel₀ hδ, one_smul]
  have hK : M₀ * blkK M₀ r c = 0 := mul_blkK hδ hrk
  have hspan : ∀ h, M₀ *ᵥ h = 0 → ∃ u, blkK M₀ r c *ᵥ u = h := fun h hh =>
    ⟨δ⁻¹ • h, by rw [Matrix.mulVec_smul, blkK_mulVec_of_ker hh, smul_smul, inv_mul_cancel₀ hδ, one_smul]⟩
  rw [← D.rank_Γ_eq_form Gi hGi (blkK M₀ r c) hK hspan]
  have e : gMat M₀ r c (fun _ : Unit => (1 : K)) (fun _ => M) (fun _ => Mᵀ) =
      (-δ) • ((blkK M₀ r c)ᵀ * (M * Gi * M) * blkK M₀ r c) := by
    simp only [gMat, Fintype.univ_unit, Finset.sum_singleton, one_smul, Matrix.transpose_transpose, Gi,
      Matrix.mul_smul, Matrix.smul_mul, smul_smul, neg_smul, neg_mul, mul_inv_cancel₀ hδ, one_smul]
  rw [e, rank_smul_of_isUnit (isUnit_iff_ne_zero.2 (neg_ne_zero.2 hδ))]

end

section kron

variable [CharZero K] {n k : Type*} [Fintype n] [DecidableEq n] [Fintype k] [DecidableEq k] {N : ℕ}

theorem kron_first' {o : Type*} [Fintype o] {κ : Type*} [Fintype κ] [DecidableEq κ] (M₀ : Matrix n n K)
    (Ms : o → Matrix n n K) (Xs : o → Matrix κ κ K)
    (h : ∀ α (z z' : n → K), M₀ *ᵥ z = 0 → M₀ *ᵥ z' = 0 → z ⬝ᵥ (Ms α *ᵥ z') = 0)
    (Z Z' : n × κ → K) (hZ : (M₀ ⊗ₖ (1 : Matrix κ κ K)) *ᵥ Z = 0)
    (hZ' : (M₀ ⊗ₖ (1 : Matrix κ κ K)) *ᵥ Z' = 0) :
    Z ⬝ᵥ ((∑ α, Ms α ⊗ₖ Xs α) *ᵥ Z') = 0 := by
  rw [Matrix.sum_mulVec, dotProduct_sum]
  refine Finset.sum_eq_zero fun α _ => ?_
  rw [dot_kron_mulVec]
  refine Finset.sum_eq_zero fun e _ => Finset.sum_eq_zero fun e' _ => ?_
  rw [h α _ _ (kron_slice_ker M₀ Z hZ e) (kron_slice_ker M₀ Z' hZ' e'), mul_zero]

/-- **the Kronecker pencil has an adapted basis** -/
theorem kron_exists_adapted (M₀ : Matrix n n K) (A B : Fin N → Matrix n n K) (hM₀ : M₀ᵀ = -M₀)
    (hA : ∀ j, (A j)ᵀ = -A j) (hB : ∀ j, (B j)ᵀ = -B j) (r c : k → n) (hδ : (M₀.submatrix r c).det ≠ 0)
    (hrk : M₀.rank = Fintype.card k)
    (hpair : ∀ (x y : Fin N × Fin 2) (s : K), (M₀ + s • (dirOf A B x + dirOf A B y)).rank ≤ M₀.rank) :
    Nonempty (Adapted (M₀ ⊗ₖ (1 : Matrix (Aux N) (Aux N) K))
      (∑ j, (A j ⊗ₖ (secP j : Matrix (Aux N) (Aux N) K) + B j ⊗ₖ (secQ j : Matrix (Aux N) (Aux N) K)))) := by
  set δ := (M₀.submatrix r c).det
  set Gi : Matrix n n K := δ⁻¹ • blkA M₀ r c
  have hGi : M₀ * Gi * M₀ = M₀ := by
    rw [Matrix.mul_smul, Matrix.smul_mul, mul_blkA_mul hδ hrk, smul_smul, inv_mul_cancel₀ hδ, one_smul]
  have hrange : ∀ φ : n → K, (∀ v, M₀ *ᵥ v = 0 → φ ⬝ᵥ v = 0) → ∃ w, M₀ *ᵥ w = φ := fun φ hφ => by
    refine ⟨-(δ⁻¹ • ((blkA M₀ r c)ᵀ *ᵥ φ)), ?_⟩
    have := blk_response hδ hrk φ hφ
    rw [hM₀, Matrix.neg_mulVec] at this
    rw [Matrix.mulVec_neg, Matrix.mulVec_smul, ← smul_neg, this, smul_smul, inv_mul_cancel₀ hδ, one_smul]
  have hXalt : ∀ x, (dirOf A B x)ᵀ = -dirOf A B x := fun x => by
    simp only [dirOf]; split_ifs; exacts [hA _, hB _]
  have hone : ∀ x (s : K), (M₀ + s • dirOf A B x).rank ≤ M₀.rank := fun x s => by
    have := hpair x x (s / 2)
    rwa [show (s / 2) • (dirOf A B x + dirOf A B x) = s • dirOf A B x by
      rw [← two_smul K (dirOf A B x), smul_smul]; congr 1; field_simp] at this
  rw [kronDir_eq A B]
  refine exists_adapted _ _ (kron_ker_iff M₀ hM₀) (kron_first' M₀ _ _ fun x z z' hz hz' => ?_)
  exact (sec_self M₀ (dirOf A B x) Gi hM₀ (hXalt x) hGi hrange (hone x) hz hz').1

end kron

section maps

variable {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)

theorem kron_map {a b c d : Type*} (A : Matrix a b R) (B : Matrix c d R) :
    (A ⊗ₖ B).map f = A.map f ⊗ₖ B.map f := by
  ext; simp [kroneckerMap_apply]

theorem secP_map' {N : ℕ} (j : Fin N) : (secP j : Matrix (Aux N) (Aux N) R).map f = secP j := by
  ext; simp only [Matrix.map_apply]; exact secP_apply_map f j _ _

theorem secQ_map' {N : ℕ} (j : Fin N) : (secQ j : Matrix (Aux N) (Aux N) R).map f = secQ j := by
  ext; simp only [Matrix.map_apply]; exact secQ_apply_map f j _ _

theorem one_map' {a : Type*} [DecidableEq a] : (1 : Matrix a a R).map f = 1 :=
  Matrix.map_one _ (map_zero f) (map_one f)

theorem kronDirSum_map {n : Type*} {N : ℕ} (A B : Fin N → Matrix n n R) :
    (∑ j, (A j ⊗ₖ (secP j : Matrix (Aux N) (Aux N) R) + B j ⊗ₖ (secQ j : Matrix (Aux N) (Aux N) R))).map f =
      ∑ j, ((A j).map f ⊗ₖ (secP j : Matrix (Aux N) (Aux N) S) + (B j).map f ⊗ₖ (secQ j : Matrix (Aux N) (Aux N) S)) := by
  ext a b
  simp only [Matrix.map_apply, Matrix.sum_apply, Matrix.add_apply, map_sum, map_add, kroneckerMap_apply, map_mul,
    secP_apply_map, secQ_apply_map]

end maps

end Claim4
