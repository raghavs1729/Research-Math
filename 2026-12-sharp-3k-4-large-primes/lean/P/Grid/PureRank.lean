import P.Poly.GenericRank

/-!
# Grid/PureRank — the rank on a pure tensor (w1-second.tex, "The rank on a pure tensor")

For pairwise commuting `ν × ν` matrices `X₀, X₁, X₂` over a field, the `3ν × 3ν` block matrix
`𝔐 = [[0, X₂, −X₁], [−X₂, 0, X₀], [X₁, −X₀, 0]]` (`crossBlock`) has rank at most `2ν`
(`rank_crossBlock_le`). Proof: `𝔐` kills the stacked matrix `[X₀; X₁; X₂]` (commutations), which has
rank `ν` when `X₀` is invertible; in general replace `X₀` by `X₀ + tI` over `K(t)` (`det(X₀ + tI)` is a
characteristic polynomial, monic) and specialize `t = 0` (a nonzero minor at `t = 0` is a nonzero
minor over `K(t)`).

This is the rank bound behind (O1) of identity (5): at a root of unity the grid matrix is
`Σ_v (ι_{e_v} J) ⊗ X_v = (u ⊗ I)ᵗ 𝔐 (u ⊗ I)` with `X_l = Σ_{v ∈ list l} X_v`.
-/

open Matrix Polynomial

noncomputable section

namespace Circle.Grid

variable {R : Type*} [CommRing R] {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- the blocks of `𝔐` -/
def crossBlocks (X : Fin 3 → Matrix ι ι R) : Fin 3 → Fin 3 → Matrix ι ι R :=
  ![![0, X 2, -X 1], ![-X 2, 0, X 0], ![X 1, -X 0, 0]]

/-- `𝔐` -/
def crossBlock (X : Fin 3 → Matrix ι ι R) :
    Matrix (Fin 3 × ι) (Fin 3 × ι) R :=
  fun p q => crossBlocks X p.1 q.1 p.2 q.2

/-- the stacked matrix `[X₀; X₁; X₂]` -/
def stackX (X : Fin 3 → Matrix ι ι R) : Matrix (Fin 3 × ι) ι R :=
  fun p β => X p.1 p.2 β

theorem crossBlock_mul_stackX (X : Fin 3 → Matrix ι ι R)
    (hc : ∀ i j, X i * X j = X j * X i) : crossBlock X * stackX X = 0 := by
  ext ⟨i, α⟩ β
  have h1 : (crossBlock X * stackX X) (i, α) β = (∑ j, crossBlocks X i j * X j) α β := by
    simp only [Matrix.mul_apply, crossBlock, stackX, Fintype.sum_prod_type, Matrix.sum_apply]
  rw [h1, Matrix.zero_apply]
  fin_cases i <;>
    simp [crossBlocks, Fin.sum_univ_three, hc 2 1, hc 2 0, hc 1 0, Matrix.neg_mul]

theorem map_crossBlock {S : Type*} [CommRing S] (f : R →+* S) (X : Fin 3 → Matrix ι ι R) :
    (crossBlock X).map f = crossBlock (fun l => (X l).map f) := by
  ext ⟨i, α⟩ ⟨j, β⟩
  fin_cases i <;> fin_cases j <;> simp [crossBlock, crossBlocks]

variable {K : Type*} [Field K]

theorem rank_crossBlock_le_of_det (X : Fin 3 → Matrix ι ι K)
    (hc : ∀ i j, X i * X j = X j * X i) (hdet : (X 0).det ≠ 0) : (crossBlock X).rank ≤ 2 * Fintype.card ι := by
  have h := rank_add_rank_le_card_of_mul_eq_zero (crossBlock_mul_stackX X hc)
  have hs : Fintype.card ι ≤ (stackX X).rank := by
    set e := (Fintype.equivFin ι).symm
    have := CirclePlan.Poly.le_rank_of_det_submatrix_ne_zero (stackX X) (fun α => ((0 : Fin 3), e α))
      (fun α => e α) (by
        rw [show (stackX X).submatrix (fun α => ((0 : Fin 3), e α)) (fun α => e α) =
          (X 0).submatrix e e from rfl, Matrix.det_submatrix_equiv_self]
        exact hdet)
    exact this
  simp only [Fintype.card_prod, Fintype.card_fin] at h
  omega

/-- **the rank on a pure tensor**: `rank 𝔐 ≤ 2ν` for pairwise commuting blocks -/
theorem rank_crossBlock_le (X : Fin 3 → Matrix ι ι K)
    (hc : ∀ i j, X i * X j = X j * X i) : (crossBlock X).rank ≤ 2 * Fintype.card ι := by
  classical
  -- perturb `X₀` to `X₀ + tI` over `K[t]`
  set Y : Fin 3 → Matrix ι ι K[X] := fun l =>
    if l = 0 then (X 0).map C + (Polynomial.X : K[X]) • 1 else (X l).map C
  have hY : ∀ i j, Y i * Y j = Y j * Y i := by
    have hm : ∀ i j, (X i).map C * (X j).map C = (X j).map C * (X i).map C := by
      intro i j; rw [← Matrix.map_mul, hc i j, Matrix.map_mul]
    intro i j
    by_cases hi : i = 0 <;> by_cases hj : j = 0 <;>
      simp only [Y, hi, hj, if_true, if_false, add_mul, mul_add, Matrix.smul_mul, Matrix.mul_smul,
        one_mul, mul_one, hm]
  have hdetY : (Y 0).det ≠ 0 := by
    have : Y 0 = (Polynomial.X : K[X]) • 1 - (-(X 0)).map C := by
      simp only [Y, if_true]
      ext α β
      simp [Matrix.sub_apply, Matrix.add_apply]
      ring
    rw [this]
    have hcp := Matrix.charpoly_monic (-(X 0))
    rw [Matrix.charpoly, Matrix.charmatrix] at hcp
    intro h0
    apply hcp.ne_zero
    rw [← h0]
    congr 1
    ext α β
    by_cases hab : α = β
    · subst hab; simp [Matrix.scalar_apply]
    · simp [hab, Matrix.scalar_apply, Matrix.one_apply_ne hab]
  -- rank over the fraction field
  set F := FractionRing K[X]
  set φ := algebraMap K[X] F
  have hφ : Function.Injective φ := IsFractionRing.injective K[X] F
  have hYF : ∀ i j, (Y i).map φ * (Y j).map φ = (Y j).map φ * (Y i).map φ := by
    intro i j; rw [← Matrix.map_mul, hY i j, Matrix.map_mul]
  have hdetF : ((Y 0).map φ).det ≠ 0 := by
    have := RingHom.map_det φ (Y 0)
    rw [RingHom.mapMatrix_apply] at this
    rw [← this]
    exact (map_ne_zero_iff _ hφ).2 hdetY
  have hrF := rank_crossBlock_le_of_det (fun l => (Y l).map φ) hYF hdetF
  -- specialize `t = 0`
  obtain ⟨r, c, hrc⟩ := CirclePlan.Poly.exists_submatrix_det_ne_zero (crossBlock X)
  have hY0 : (crossBlock Y).map (Polynomial.evalRingHom 0) = crossBlock X := by
    rw [map_crossBlock]
    congr 1
    funext l
    ext α β
    by_cases hl : l = 0
    · subst hl; simp [Y, Matrix.one_apply]; split_ifs <;> simp
    · simp [Y, hl]
  have e : ∀ a b, Polynomial.evalRingHom 0 (crossBlock Y a b) = crossBlock X a b := fun a b => by
    rw [← hY0]; rfl
  have key : Polynomial.evalRingHom 0 ((crossBlock Y).submatrix r c).det =
      ((crossBlock X).submatrix r c).det := by
    rw [RingHom.map_det]
    congr 1
    ext a b
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.submatrix_apply, e]
  have hminor : ((crossBlock Y).submatrix r c).det ≠ 0 := by
    intro h0
    apply hrc
    rw [← key, h0, map_zero]
  have hle := CirclePlan.Poly.le_rank_of_det_submatrix_ne_zero ((crossBlock Y).map φ) r c (by
    have : (((crossBlock Y).map φ).submatrix r c).det = φ ((crossBlock Y).submatrix r c).det := by
      rw [RingHom.map_det]; rfl
    rw [this]
    exact (map_ne_zero_iff _ hφ).2 hminor)
  rw [map_crossBlock] at hle
  exact hle.trans hrF

end Circle.Grid
