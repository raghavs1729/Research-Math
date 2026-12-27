import P.Circle.Generic
import Mathlib

/-!
# M8: rank via minors, and the generic rank

For `Circle.genRank` of `P/Circle/Generic.lean` (rank over the function field):

* `CirclePlan.Poly.exists_submatrix_det_ne_zero` — a matrix over a field of rank `r` has a nonzero
  `r × r` minor;
* `CirclePlan.Poly.le_rank_of_det_submatrix_ne_zero` — a nonzero `k × k` minor gives rank `≥ k`;
* `Circle.rank_eval_le_genRank` — at every point the rank is at most the generic rank;
* `Circle.generically_rank_eval_eq_genRank` — generically (off one hypersurface) it is equal.
-/

open Matrix

namespace CirclePlan.Poly

variable {F m n : Type*} [Field F] [Fintype m] [Fintype n]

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
  -- independent rows
  obtain ⟨κ, a, ha, hspa, hlia⟩ := exists_linearIndependent' F A.row
  have : Finite κ := Finite.of_injective a ha
  have : Fintype κ := Fintype.ofFinite κ
  set B : Matrix κ n F := A.submatrix a id
  have hBrow : B.row = A.row ∘ a := rfl
  have hrankA : A.rank = Fintype.card κ := by
    rw [← A.finrank_span_range_row, ← hspa, ← hBrow, B.finrank_span_range_row]
    exact (LinearIndependent.rank_matrix (M := B) hlia)
  -- independent columns of `B`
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

end CirclePlan.Poly

namespace Circle

open MvPolynomial

variable {σ K ι κ : Type*} [Field K] [Fintype ι] [Fintype κ]

theorem det_submatrix_map {S : Type*} [CommRing S] (M : Matrix ι κ (MvPolynomial σ K))
    (f : MvPolynomial σ K →+* S) {k : ℕ} (r : Fin k → ι) (c : Fin k → κ) :
    ((M.map f).submatrix r c).det = f (M.submatrix r c).det := by
  rw [RingHom.map_det]; rfl

theorem rank_eval_le_genRank (M : Matrix ι κ (MvPolynomial σ K)) (x : σ → K) :
    (M.map (eval x)).rank ≤ genRank M := by
  obtain ⟨r, c, h⟩ := CirclePlan.Poly.exists_submatrix_det_ne_zero (M.map (eval x))
  apply CirclePlan.Poly.le_rank_of_det_submatrix_ne_zero _ r c
  have hp : (M.submatrix r c).det ≠ 0 := by
    intro h0
    apply h
    rw [det_submatrix_map M (eval x), h0, map_zero]
  rw [det_submatrix_map M (algebraMap _ _)]
  exact (map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr hp

/-- **Generic rank.** Off one proper hypersurface, the rank at a point equals the rank over the
function field. -/
theorem generically_rank_eval_eq_genRank (M : Matrix ι κ (MvPolynomial σ K)) :
    Generically fun x => (M.map (eval x)).rank = genRank M := by
  obtain ⟨r, c, h⟩ := CirclePlan.Poly.exists_submatrix_det_ne_zero
    (M.map (algebraMap (MvPolynomial σ K) (GenField σ K)))
  refine ⟨(M.submatrix r c).det, ?_, fun x hx => le_antisymm (rank_eval_le_genRank M x) ?_⟩
  · intro h0
    apply h
    rw [det_submatrix_map M (algebraMap _ _), h0, map_zero]
  · apply CirclePlan.Poly.le_rank_of_det_submatrix_ne_zero _ r c
    rwa [det_submatrix_map M (eval x)]

end Circle
