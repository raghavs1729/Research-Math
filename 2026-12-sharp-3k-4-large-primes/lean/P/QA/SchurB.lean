import P.QA.SchurA

/-!
# QA/SchurB — `lem:schur2` (b): `B'_{M,M} = 0` on the radical, and antisymmetry

w1-second.tex l.42–56. Same hypotheses as `QA.schur_a` (`rank (M₀ + εM) ≤ r` for all `ε`, an invertible
compression `A = U₁ᵀ M₀ W₁` of size `r`). For radical columns `U'`, `W'` of `M₀`, the compression of `M₀ + εM` to
`[U₁ | U'] × [W₁ | W']` is `[[A + εa, εβ], [εγ, 0]]` (`schur_a`), whose `ε^{2s}` coefficient is
`det A · det(−γ A⁻¹ β)` (`QA.coeff_det_compress`); so `γ A⁻¹ β = U'ᵀ M W₁ A⁻¹ U₁ᵀ M W'` is singular whenever `s ≥ 1`.
For `s = 1` this is `B'_{M,M}(u, v) = 0`; applied to `M + M'` it gives `B'_{M,M'} = −B'_{M',M}` (`schur_b_antisymm`),
where `B'_{M,M'}(u, v) = (uᵀ M W₁) A⁻¹ (U₁ᵀ M' v)` (up to the sign convention of the source).
-/

open Matrix Polynomial

noncomputable section

namespace QA

variable {K : Type*} [Field K] [Infinite K] {n : Type*} [Fintype n] [DecidableEq n] {r : ℕ}

/-- a nonzero compressed determinant of size `card ρ` contradicts `rank (M₀ + εM) < card ρ` -/
theorem rank_contra (M₀ M : Matrix n n K) {ρ : Type} [Fintype ρ] [DecidableEq ρ] (P Q : Matrix n ρ K)
    (hrk : ∀ ε : K, (M₀ + ε • M).rank < Fintype.card ρ)
    (hp : det ((P.map C)ᵀ * (M₀.map C + (X : K[X]) • M.map C) * Q.map C) ≠ 0) : False := by
  set p := det ((P.map C)ᵀ * (M₀.map C + (X : K[X]) • M.map C) * Q.map C)
  obtain ⟨ε, hε⟩ : ∃ ε : K, p.eval ε ≠ 0 := by
    by_contra hall
    push_neg at hall
    exact hp (Polynomial.funext fun ε => by simp [hall ε])
  have hev : p.eval ε = det (Pᵀ * (M₀ + ε • M) * Q) := by
    simp only [p]
    rw [← coe_evalRingHom, RingHom.map_det, RingHom.mapMatrix_apply]
    congr 1
    rw [Matrix.map_mul, Matrix.map_mul, transpose_map]
    simp only [Matrix.map_map]
    congr 2 <;> ext <;> simp <;> ring
  rw [hev] at hε
  have hrank : (Pᵀ * (M₀ + ε • M) * Q).rank = Fintype.card ρ :=
    rank_of_isUnit _ ((isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hε))
  have hle := (rank_mul_le_left (Pᵀ * (M₀ + ε • M)) Q).trans (rank_mul_le_right Pᵀ (M₀ + ε • M))
  rw [hrank] at hle
  exact absurd (hle.trans_lt (hrk ε)) (lt_irrefl _)

/-- radical columns are killed by every rank-preserving direction (`schur_a` for blocks) -/
theorem schur_a_block (M₀ M : Matrix n n K) (U₁ W₁ : Matrix n (Fin r) K) (hA : IsUnit (U₁ᵀ * M₀ * W₁).det)
    (hrk : ∀ ε : K, (M₀ + ε • M).rank ≤ r) {σ τ' : Type} [Fintype σ] [Fintype τ'] (U' : Matrix n σ K)
    (W' : Matrix n τ' K) (hU : U'ᵀ * M₀ = 0) (hW : M₀ * W' = 0) : U'ᵀ * M * W' = 0 := by
  ext i j
  have h := schur_a M₀ M U₁ W₁ hA hrk (u := fun p => U' p i) (v := fun p => W' p j)
    (by funext q; simpa [vecMul, dotProduct, Matrix.mul_apply] using congrFun (congrFun hU i) q)
    (by funext q; simpa [mulVec, dotProduct, Matrix.mul_apply] using congrFun (congrFun hW q) j)
  simp only [mulVec, dotProduct] at h
  simp only [Matrix.mul_apply, transpose_apply, Matrix.zero_apply, Finset.sum_mul]
  rw [← h, Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun x _ => by ring

/-- **`lem:schur2` (b)**, block form -/
theorem schur_b (M₀ M : Matrix n n K) (U₁ W₁ : Matrix n (Fin r) K) (hA : IsUnit (U₁ᵀ * M₀ * W₁).det)
    (hrk : ∀ ε : K, (M₀ + ε • M).rank ≤ r) {σ : Type} [Fintype σ] [DecidableEq σ] [Nonempty σ]
    (U' W' : Matrix n σ K) (hU : U'ᵀ * M₀ = 0) (hW : M₀ * W' = 0) :
    det ((U'ᵀ * M * W₁) * (U₁ᵀ * M₀ * W₁)⁻¹ * (U₁ᵀ * M * W')) = 0 := by
  by_contra hd
  have h11 := schur_a_block M₀ M U₁ W₁ hA hrk U' W' hU hW
  have hc := coeff_det_compress M₀ M U₁ W₁ U' W' hA hU hW h11
  refine rank_contra M₀ M (fromCols U₁ U') (fromCols W₁ W') (fun ε => ?_) (fun h0 => ?_)
  · have := hrk ε
    have : 0 < Fintype.card σ := Fintype.card_pos
    simp only [Fintype.card_sum, Fintype.card_fin]
    omega
  · rw [h0, coeff_zero, det_neg] at hc
    exact mul_ne_zero hA.ne_zero (mul_ne_zero (pow_ne_zero _ (by simp)) hd) hc.symm

/-- the second form `B'_{M,M'}(u, v)` (a `1 × 1` block) -/
def Bpr (M₀ M M' : Matrix n n K) (U₁ W₁ : Matrix n (Fin r) K) (u v : n → K) : K :=
  ((Matrix.of fun i (_ : Fin 1) => u i : Matrix n (Fin 1) K)ᵀ * M * W₁ * (U₁ᵀ * M₀ * W₁)⁻¹ *
    (U₁ᵀ * M' * (Matrix.of fun i (_ : Fin 1) => v i : Matrix n (Fin 1) K))) 0 0

theorem Bpr_self (M₀ M : Matrix n n K) (U₁ W₁ : Matrix n (Fin r) K) (hA : IsUnit (U₁ᵀ * M₀ * W₁).det)
    (hrk : ∀ ε : K, (M₀ + ε • M).rank ≤ r) {u v : n → K} (hu : u ᵥ* M₀ = 0) (hv : M₀ *ᵥ v = 0) :
    Bpr M₀ M M U₁ W₁ u v = 0 := by
  have h := schur_b M₀ M U₁ W₁ hA hrk (σ := Fin 1) (Matrix.of fun i _ => u i) (Matrix.of fun i _ => v i)
    (by ext i j; simpa [Matrix.mul_apply, vecMul, dotProduct] using congrFun hu j)
    (by ext i j; simpa [Matrix.mul_apply, mulVec, dotProduct] using congrFun hv i)
  rw [det_unique] at h
  simpa [Bpr, Matrix.mul_assoc] using h

theorem Bpr_add (M₀ M M' N : Matrix n n K) (U₁ W₁ : Matrix n (Fin r) K) (u v : n → K) :
    Bpr M₀ (M + M') N U₁ W₁ u v = Bpr M₀ M N U₁ W₁ u v + Bpr M₀ M' N U₁ W₁ u v ∧
      Bpr M₀ N (M + M') U₁ W₁ u v = Bpr M₀ N M U₁ W₁ u v + Bpr M₀ N M' U₁ W₁ u v := by
  constructor <;>
    simp [Bpr, Matrix.mul_add, Matrix.add_mul, Matrix.add_apply]

/-- **antisymmetry `B'_{M,M'} = −B'_{M',M}`** (polarization of `Bpr_self`) -/
theorem schur_b_antisymm (M₀ M M' : Matrix n n K) (U₁ W₁ : Matrix n (Fin r) K)
    (hA : IsUnit (U₁ᵀ * M₀ * W₁).det) (hrk : ∀ N : Matrix n n K, N ∈ ({M, M', M + M'} : Set _) →
      ∀ ε : K, (M₀ + ε • N).rank ≤ r) {u v : n → K} (hu : u ᵥ* M₀ = 0) (hv : M₀ *ᵥ v = 0) :
    Bpr M₀ M M' U₁ W₁ u v = -Bpr M₀ M' M U₁ W₁ u v := by
  have h1 := Bpr_self M₀ M U₁ W₁ hA (hrk M (by simp)) hu hv
  have h2 := Bpr_self M₀ M' U₁ W₁ hA (hrk M' (by simp)) hu hv
  have h3 := Bpr_self M₀ (M + M') U₁ W₁ hA (hrk (M + M') (by simp)) hu hv
  rw [(Bpr_add M₀ M M' (M + M') U₁ W₁ u v).1, (Bpr_add M₀ M M' M U₁ W₁ u v).2,
    (Bpr_add M₀ M M' M' U₁ W₁ u v).2, h1, h2] at h3
  rw [zero_add, add_zero] at h3
  exact eq_neg_of_add_eq_zero_left h3

end QA
