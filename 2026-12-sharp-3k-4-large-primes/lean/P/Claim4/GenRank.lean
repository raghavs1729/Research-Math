import P.Claim4.Alt
import P.Circle.Generic

/-!
# The generic point has maximal rank (for linear matrix families)

`rank_lin_le`: for complex matrices `A_d` (`d ∈ σ`) and any point `y` with coordinates in `ℂ(σ)`,
`rank (∑ y_d A_d) ≤ rank (∑ X_d A_d)` (the variables `X_d = genPt d`). Proof: a nonzero minor at `y` is the value
of a polynomial minor, which is then nonzero, hence nonzero at the generic point.

The two minor lemmas are copied from `P/Poly/GenericRank.lean`, whose import of all of mathlib is avoided here.
-/

open Matrix MvPolynomial

noncomputable section

namespace Circle.GenRank

variable {F m n : Type*} [Field F] [Fintype m] [Fintype n]

omit [Fintype m] in
theorem le_rank_of_det_submatrix_ne_zero (A : Matrix m n F) {k : ℕ} (r : Fin k → m)
    (c : Fin k → n) (h : (A.submatrix r c).det ≠ 0) : k ≤ A.rank := by
  have hu : IsUnit (A.submatrix r c) := (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr h)
  have := Matrix.rank_of_isUnit _ hu
  rw [Fintype.card_fin] at this
  rw [← this]
  exact Matrix.rank_submatrix_le A r c

theorem exists_submatrix_det_ne_zero (A : Matrix m n F) :
    ∃ (r : Fin A.rank → m) (c : Fin A.rank → n), (A.submatrix r c).det ≠ 0 := by
  classical
  obtain ⟨κ, a, ha, hspa, hlia⟩ := exists_linearIndependent' F A.row
  have : Finite κ := Finite.of_injective a ha
  have : Fintype κ := Fintype.ofFinite κ
  set B : Matrix κ n F := A.submatrix a id
  have hBrow : B.row = A.row ∘ a := rfl
  have hrankA : A.rank = Fintype.card κ := by
    rw [← A.finrank_span_range_row, ← hspa, ← hBrow, B.finrank_span_range_row]
    exact (LinearIndependent.rank_matrix (M := B) hlia)
  obtain ⟨lam, c, hc, hspc, hlic⟩ := exists_linearIndependent' F B.col
  have : Finite lam := Finite.of_injective c hc
  have : Fintype lam := Fintype.ofFinite lam
  set C : Matrix κ lam F := B.submatrix id c
  have hCcol : C.col = B.col ∘ c := rfl
  have hcard : Fintype.card lam = Fintype.card κ := by
    have h1 : Cᵀ.rank = Fintype.card lam := by
      apply LinearIndependent.rank_matrix
      rw [Matrix.row_transpose]; exact hlic
    have h2 : B.rank = Fintype.card κ := LinearIndependent.rank_matrix (M := B) hlia
    rw [← h1, ← h2, Matrix.rank_transpose, ← C.finrank_span_range_col, hCcol, hspc,
      B.finrank_span_range_col]
  set e : lam ≃ κ := Fintype.equivOfCardEq hcard
  set C' : Matrix κ κ F := C.submatrix id e.symm
  have hC' : C'.det ≠ 0 := by
    have hli : LinearIndependent F C'.col := hlic.comp _ e.symm.injective
    have hu := (Matrix.linearIndependent_col_iff_isUnit).mp hli
    exact ((Matrix.isUnit_iff_isUnit_det _).mp hu).ne_zero
  set g : κ ≃ Fin A.rank := Fintype.equivFinOfCardEq hrankA.symm
  refine ⟨a ∘ g.symm, c ∘ e.symm ∘ g.symm, ?_⟩
  have : A.submatrix (a ∘ g.symm) (c ∘ e.symm ∘ g.symm) = C'.submatrix g.symm g.symm := rfl
  rw [this, Matrix.det_submatrix_equiv_self]
  exact hC'

variable {σ ι : Type*} [Fintype σ] [Fintype ι]

/-- the polynomial matrix `∑ X_d A_d` -/
def linMat (A : σ → Matrix ι ι ℂ) : Matrix ι ι (MvPolynomial σ ℂ) :=
  Matrix.of fun i j => ∑ d, C (A d i j) * X d

omit [Fintype ι] in
theorem map_linMat {K : Type*} [Field K] [Algebra ℂ K] (A : σ → Matrix ι ι ℂ)
    (f : MvPolynomial σ ℂ →+* K) (hf : ∀ a, f (C a) = algebraMap ℂ K a) :
    (linMat A).map f = ∑ d, f (X d) • (A d).map (algebraMap ℂ K) := by
  ext i j
  simp only [linMat, Matrix.map_apply, Matrix.of_apply, map_sum, map_mul, hf, Matrix.sum_apply,
    Matrix.smul_apply, smul_eq_mul]
  exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

/-- **the generic point has maximal rank** in a linear family of matrices -/
theorem rank_lin_le (A : σ → Matrix ι ι ℂ) (y : σ → GenField σ ℂ) :
    (∑ d, y d • (A d).map (algebraMap ℂ (GenField σ ℂ))).rank ≤
      (∑ d, (genPt d : GenField σ ℂ) • (A d).map (algebraMap ℂ (GenField σ ℂ))).rank := by
  set f₁ : MvPolynomial σ ℂ →+* GenField σ ℂ := eval₂Hom (algebraMap ℂ (GenField σ ℂ)) y
  set f₂ : MvPolynomial σ ℂ →+* GenField σ ℂ := algebraMap (MvPolynomial σ ℂ) (GenField σ ℂ)
  have h₁ : (linMat A).map f₁ = ∑ d, y d • (A d).map (algebraMap ℂ (GenField σ ℂ)) := by
    rw [map_linMat A f₁ (fun a => by simp [f₁])]
    simp [f₁]
  have h₂ : (linMat A).map f₂ = ∑ d, (genPt d : (GenField σ ℂ)) • (A d).map (algebraMap ℂ (GenField σ ℂ)) := by
    rw [map_linMat A f₂ (fun a => by
      rw [IsScalarTower.algebraMap_apply ℂ (MvPolynomial σ ℂ) (GenField σ ℂ), MvPolynomial.algebraMap_eq])]
    rfl
  rw [← h₁, ← h₂]
  obtain ⟨r, c, h⟩ := exists_submatrix_det_ne_zero ((linMat A).map f₁)
  apply le_rank_of_det_submatrix_ne_zero _ r c
  have hp : ((linMat A).submatrix r c).det ≠ 0 := by
    intro h0
    apply h
    rw [show ((linMat A).map f₁).submatrix r c = ((linMat A).submatrix r c).map f₁ from rfl,
      show (((linMat A).submatrix r c).map f₁).det = f₁ ((linMat A).submatrix r c).det from
        (RingHom.map_det _ _).symm, h0, map_zero]
  rw [show ((linMat A).map f₂).submatrix r c = ((linMat A).submatrix r c).map f₂ from rfl,
    show (((linMat A).submatrix r c).map f₂).det = f₂ ((linMat A).submatrix r c).det from
        (RingHom.map_det _ _).symm]
  exact (map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr hp

end Circle.GenRank
