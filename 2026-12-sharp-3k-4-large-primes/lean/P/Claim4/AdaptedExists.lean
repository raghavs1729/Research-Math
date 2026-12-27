import P.Claim4.Adapted
import P.Claim4.ColBasis

/-!
# Existence of an adapted basis (paper Lemma schur2: "Choose a complement `V'` of `H'`")

If the left and right kernels of `M₀` agree (e.g. `M₀` alternating) and `M` vanishes on pairs of kernel vectors
(first-order vanishing, Lemma schur2(a); from rank maximality by `Commuting.core`), then the pencil `M₀ + δ M` has an
adapted basis (`exists_adapted`): a basis of a complement of `ker M₀` followed by a basis of `ker M₀`.
-/

open Matrix Module

noncomputable section

namespace Claim4

variable {K : Type*} [Field K] {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- the matrix with the vectors of a basis as columns, and its inverse -/
theorem basis_mats {κ : Type*} [Fintype κ] [DecidableEq κ] (B : Basis κ K (ι → K)) :
    (Matrix.of fun i j => B j i) * (Matrix.of fun j i => B.repr (Pi.single i 1) j) = 1 ∧
      (Matrix.of fun j i => B.repr (Pi.single i 1) j) * (Matrix.of fun i j => B j i) = 1 := by
  constructor
  · ext i i'
    have h := congrFun (B.sum_repr (Pi.single i' 1)) i
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at h
    simp only [Matrix.mul_apply, Matrix.of_apply, Matrix.one_apply]
    rw [Pi.single_apply] at h
    rw [← h]; exact Finset.sum_congr rfl fun j _ => mul_comm _ _
  · ext j k
    have hx : ∑ i, B k i • (Pi.single i 1 : ι → K) = B k := by
      funext i'; simp [Finset.sum_apply, Pi.single_apply]
    have h : ∑ i, B k i * B.coord j (Pi.single i 1) = B.coord j (B k) := by
      conv_rhs => rw [← hx]
      rw [map_sum]; simp only [map_smul, smul_eq_mul]
    simp only [Basis.coord_apply, Basis.repr_self, Finsupp.single_apply] at h
    simp only [Matrix.mul_apply, Matrix.of_apply, Matrix.one_apply]
    rw [show ∑ i, B.repr (Pi.single i 1) j * B k i = ∑ i, B k i * B.repr (Pi.single i 1) j from
      Finset.sum_congr rfl fun i _ => mul_comm _ _, h]

/-- **an adapted basis exists** -/
theorem exists_adapted (M₀ M : Matrix ι ι K) (hker : ∀ Y, M₀ *ᵥ Y = 0 ↔ M₀ᵀ *ᵥ Y = 0)
    (hfirst : ∀ Z Z', M₀ *ᵥ Z = 0 → M₀ *ᵥ Z' = 0 → Z ⬝ᵥ (M *ᵥ Z') = 0) :
    Nonempty (Adapted M₀ M) := by
  classical
  set N := LinearMap.ker M₀.mulVecLin
  obtain ⟨C, hC⟩ := Submodule.exists_isCompl N
  set r := finrank K C
  set s := finrank K N
  let Bc : Basis (Fin r) K C := Module.finBasis K C
  let Bk : Basis (Fin s) K N := Module.finBasis K N
  let B : Basis (Fin r ⊕ Fin s) K (ι → K) :=
    (Bc.prod Bk).map (Submodule.prodEquivOfIsCompl C N hC.symm)
  have hBl : ∀ j, B (Sum.inl j) = (Bc j : ι → K) := fun j => by
    simp [B, Basis.prod_apply, Submodule.coe_prodEquivOfIsCompl']
  have hBr : ∀ j, B (Sum.inr j) = (Bk j : ι → K) := fun j => by
    simp [B, Basis.prod_apply, Submodule.coe_prodEquivOfIsCompl']
  have hBk : ∀ j, M₀ *ᵥ B (Sum.inr j) = 0 := fun j => by rw [hBr]; exact (Bk j).2
  set G : Matrix ι (Fin r ⊕ Fin s) K := Matrix.of fun i j => B j i
  set H : Matrix (Fin r ⊕ Fin s) ι K := Matrix.of fun j i => B.repr (Pi.single i 1) j
  obtain ⟨hGH, hHG⟩ := basis_mats B
  have hGcol : ∀ j, G.col j = B j := fun j => rfl
  -- entries of `Gᵀ N G`
  have hent : ∀ (N' : Matrix ι ι K) j k, (Gᵀ * N' * G) j k = B j ⬝ᵥ (N' *ᵥ B k) := by
    intro N' j k
    simp only [Matrix.mul_apply, Matrix.transpose_apply, G, Matrix.of_apply, dotProduct, Matrix.mulVec,
      Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  have h₀ : Gᵀ * M₀ * G = fromBlocks ((Gᵀ * M₀ * G).toBlocks₁₁) 0 0 0 := by
    conv_lhs => rw [← fromBlocks_toBlocks (Gᵀ * M₀ * G)]
    congr 1
    · ext j k; simp only [toBlocks₁₂, Matrix.of_apply, hent, hBk, dotProduct_zero, Matrix.zero_apply]
    · ext j k
      simp only [toBlocks₂₁, Matrix.of_apply, hent, Matrix.zero_apply]
      rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, (hker _).1 (hBk j), zero_dotProduct]
    · ext j k; simp only [toBlocks₂₂, Matrix.of_apply, hent, hBk, dotProduct_zero, Matrix.zero_apply]
  have h₁ : Gᵀ * M * G = fromBlocks ((Gᵀ * M * G).toBlocks₁₁) ((Gᵀ * M * G).toBlocks₁₂)
      ((Gᵀ * M * G).toBlocks₂₁) 0 := by
    conv_lhs => rw [← fromBlocks_toBlocks (Gᵀ * M * G)]
    congr 1
    ext j k; simp only [toBlocks₂₂, Matrix.of_apply, hent, Matrix.zero_apply]
    exact hfirst _ _ (hBk j) (hBk k)
  -- `A` is invertible: rank count
  set A := (Gᵀ * M₀ * G).toBlocks₁₁
  have hA : IsUnit A.det := by
    by_contra hA
    have hA0 : A.det = 0 := by simpa [isUnit_iff_ne_zero] using hA
    have h1 := rank_lt_of_det_eq_zero A hA0
    -- rank of `Gᵀ M₀ G` is `rank M₀ = r`
    have hr : M₀.rank = r := by
      have h2 := LinearMap.finrank_range_add_finrank_ker M₀.mulVecLin
      rw [Matrix.finrank_range_mulVecLin, Module.finrank_fintype_fun_eq_card] at h2
      change M₀.rank + finrank K N = _ at h2
      have h3 := Submodule.finrank_add_eq_of_isCompl hC
      rw [Module.finrank_fintype_fun_eq_card] at h3
      omega
    have h4 : M₀.rank ≤ A.rank := by
      have e : M₀ = Hᵀ * (Gᵀ * M₀ * G) * H := by
        have h1 : Hᵀ * Gᵀ = 1 := by rw [← transpose_mul, hGH, transpose_one]
        rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, h1, Matrix.one_mul, Matrix.mul_assoc, hGH,
          Matrix.mul_one]
      have h5 : (fromBlocks A 0 0 (0 : Matrix (Fin s) (Fin s) K)).rank ≤ A.rank := by
        have : fromBlocks A 0 0 (0 : Matrix (Fin s) (Fin s) K) =
            fromRows (1 : Matrix (Fin r) (Fin r) K) (0 : Matrix (Fin s) (Fin r) K) * A *
              fromCols (1 : Matrix (Fin r) (Fin r) K) (0 : Matrix (Fin r) (Fin s) K) := by
          rw [fromRows_mul, Matrix.one_mul, Matrix.zero_mul, fromRows_mul_fromCols]; simp
        rw [this]
        exact (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_right _ _)
      calc M₀.rank = (Hᵀ * (Gᵀ * M₀ * G) * H).rank := by rw [← e]
        _ ≤ (Gᵀ * M₀ * G).rank := (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_right _ _)
        _ = (fromBlocks A 0 0 (0 : Matrix (Fin s) (Fin s) K)).rank := by rw [h₀]
        _ ≤ A.rank := h5
    omega
  exact ⟨⟨r, s, G, H, hGH, hHG, A, (Gᵀ * M * G).toBlocks₁₁, (Gᵀ * M * G).toBlocks₁₂,
    (Gᵀ * M * G).toBlocks₂₁, hA, h₀, h₁⟩⟩

end Claim4
