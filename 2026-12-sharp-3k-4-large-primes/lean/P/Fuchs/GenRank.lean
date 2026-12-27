import P.Circle.Generic
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Analysis.Complex.Basic

/-!
# Ranks at points versus the generic rank

For a matrix `P` of polynomials in the variables `σ` over `ℂ`:
* `exists_det_submatrix_ne_zero`: over a field, a matrix of rank `≥ n` has a nonzero `n × n` minor;
* `rank_eval_le_genRank`: the rank at any point is at most the rank over the function field;
* `exists_eval_rank_ge`: if the rank over the function field is `≥ n`, a nonzero polynomial `q`
  controls the points with rank `≥ n`.
-/

open Matrix Module MvPolynomial

namespace Fuchs

open Circle

theorem exists_linearIndependent_rows {K : Type*} [Field K] {ι κ : Type*} [Fintype ι] [Fintype κ]
    (M : Matrix ι κ K) (n : ℕ) (hn : n ≤ M.rank) :
    ∃ r : Fin n → ι, LinearIndependent K (fun i => M (r i)) := by
  classical
  obtain ⟨κ', a, ha, hsp, hli⟩ := exists_linearIndependent' K M.row
  have : Finite κ' := Finite.of_injective a ha
  have := Fintype.ofFinite κ'
  have hc : Fintype.card κ' = M.rank := by
    rw [← M.finrank_span_range_row, ← hsp, finrank_span_eq_card hli]
  have e : Fin M.rank ≃ κ' := (Fintype.equivFinOfCardEq hc).symm
  refine ⟨fun i => a (e (Fin.castLE hn i)), ?_⟩
  have := hli.comp (fun i => e (Fin.castLE hn i))
    (e.injective.comp (Fin.castLE_injective hn))
  exact this

theorem exists_det_submatrix_ne_zero {K : Type*} [Field K] {ι κ : Type*} [Fintype ι] [Fintype κ]
    (M : Matrix ι κ K) (n : ℕ) (hn : n ≤ M.rank) :
    ∃ (r : Fin n → ι) (c : Fin n → κ), (M.submatrix r c).det ≠ 0 := by
  classical
  obtain ⟨r, hr⟩ := exists_linearIndependent_rows M n hn
  set M' : Matrix (Fin n) κ K := M.submatrix r id
  have hM' : M'.rank = n := by
    have : LinearIndependent K M'.row := hr
    rw [this.rank_matrix, Fintype.card_fin]
  obtain ⟨c, hc⟩ := exists_linearIndependent_rows M'ᵀ n (by rw [rank_transpose, hM'])
  refine ⟨r, c, ?_⟩
  have hu : IsUnit (M'ᵀ.submatrix c id) := linearIndependent_row_iff_isUnit.mp hc
  have h := (isUnit_iff_isUnit_det _).mp hu
  have e : M'ᵀ.submatrix c id = (M.submatrix r c)ᵀ := by
    ext i j; rfl
  rw [e, det_transpose] at h
  exact h.ne_zero

theorem le_rank_of_det_submatrix_ne_zero {K : Type*} [Field K] {ι κ : Type*} [Fintype ι]
    [Fintype κ] (M : Matrix ι κ K) {n : ℕ} (r : Fin n → ι) (c : Fin n → κ)
    (h : (M.submatrix r c).det ≠ 0) : n ≤ M.rank := by
  have := rank_submatrix_le M r c
  rw [rank_of_det_ne_zero h, Fintype.card_fin] at this
  exact this

variable {σ : Type*}

theorem det_map_ringHom {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) {n : Type*}
    [Fintype n] [DecidableEq n] (M : Matrix n n R) : (M.map f).det = f M.det :=
  (RingHom.map_det f M).symm

/-- lower semicontinuity of rank -/
theorem rank_eval_le_genRank {ι κ : Type*} [Fintype ι] [Fintype κ]
    (P : Matrix ι κ (MvPolynomial σ ℂ)) (x : σ → ℂ) :
    (P.map (eval x)).rank ≤ (P.map (algebraMap (MvPolynomial σ ℂ) (GenField σ ℂ))).rank := by
  classical
  obtain ⟨r, c, h⟩ := exists_det_submatrix_ne_zero (P.map (eval x)) _ le_rfl
  refine le_rank_of_det_submatrix_ne_zero _ r c ?_
  have e1 : (P.map (eval x)).submatrix r c = (P.submatrix r c).map (eval x) := rfl
  have e2 : (P.map (algebraMap (MvPolynomial σ ℂ) (GenField σ ℂ))).submatrix r c =
      (P.submatrix r c).map (algebraMap (MvPolynomial σ ℂ) (GenField σ ℂ)) := rfl
  rw [e1, det_map_ringHom] at h
  rw [e2, det_map_ringHom]
  intro h0
  have : (P.submatrix r c).det = 0 :=
    (IsFractionRing.injective (MvPolynomial σ ℂ) (GenField σ ℂ)) (by rw [h0, map_zero])
  rw [this, map_zero] at h
  exact h rfl

/-- a generic rank bound is witnessed by a nonzero polynomial -/
theorem exists_eval_rank_ge {ι κ : Type*} [Fintype ι] [Fintype κ]
    (P : Matrix ι κ (MvPolynomial σ ℂ)) {n : ℕ}
    (hn : n ≤ (P.map (algebraMap (MvPolynomial σ ℂ) (GenField σ ℂ))).rank) :
    ∃ q : MvPolynomial σ ℂ, q ≠ 0 ∧ ∀ x, eval x q ≠ 0 → n ≤ (P.map (eval x)).rank := by
  classical
  obtain ⟨r, c, h⟩ := exists_det_submatrix_ne_zero _ n hn
  have e2 : (P.map (algebraMap (MvPolynomial σ ℂ) (GenField σ ℂ))).submatrix r c =
      (P.submatrix r c).map (algebraMap (MvPolynomial σ ℂ) (GenField σ ℂ)) := rfl
  rw [e2, det_map_ringHom] at h
  refine ⟨(P.submatrix r c).det, fun h0 => h (by rw [h0, map_zero]), fun x hx => ?_⟩
  refine le_rank_of_det_submatrix_ne_zero _ r c ?_
  have e1 : (P.map (eval x)).submatrix r c = (P.submatrix r c).map (eval x) := rfl
  rw [e1, det_map_ringHom]
  exact hx

/-- a nonzero polynomial is nonzero somewhere -/
theorem exists_eval_ne_zero {q : MvPolynomial σ ℂ} (hq : q ≠ 0) : ∃ x, eval x q ≠ 0 := by
  by_contra h
  push Not at h
  exact hq (MvPolynomial.funext fun x => by rw [h x, map_zero])

end Fuchs
