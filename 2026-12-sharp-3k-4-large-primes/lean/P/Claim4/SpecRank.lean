import P.Claim4.GenRank
import Mathlib.Algebra.MvPolynomial.Funext

/-!
# Ranks under ring homomorphisms (specialization tools for `g ≤ b`)

* `rank_map_le_rank_fraction`: for a domain `R` and any ring hom `φ : R → F` to a field, the rank of `φ(M)` is at
  most the rank of `M` over the fraction field (the one-variable case is `rank_eval_le_rank_fraction`, GLeB.lean);
* `exists_det_ne_zero_of_rank_fraction`: the rank over the fraction field is attained by a minor that is nonzero
  in `R`;
* `rank_smul_of_isUnit`: scaling by a unit keeps the rank;
* `MvPolynomial.exists_eval_ne_zero`: a nonzero polynomial over an infinite field has a nonvanishing point.
-/

open Matrix

noncomputable section

namespace Claim4

variable {R : Type*} [CommRing R] [IsDomain R] {F : Type*} [Field F] {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- the rank of a specialization is at most the rank over the fraction field -/
theorem rank_map_le_rank_fraction (φ : R →+* F) (M : Matrix ι κ R) :
    (M.map φ).rank ≤ (M.map (algebraMap R (FractionRing R))).rank := by
  obtain ⟨r, c, h⟩ := Circle.GenRank.exists_submatrix_det_ne_zero (M.map φ)
  apply Circle.GenRank.le_rank_of_det_submatrix_ne_zero _ r c
  have hp : (M.submatrix r c).det ≠ 0 := by
    intro h0
    apply h
    rw [show (M.map φ).submatrix r c = (M.submatrix r c).map φ from rfl,
      show ((M.submatrix r c).map φ).det = φ (M.submatrix r c).det from (RingHom.map_det _ _).symm, h0,
      map_zero]
  rw [show (M.map (algebraMap R (FractionRing R))).submatrix r c =
      (M.submatrix r c).map (algebraMap R (FractionRing R)) from rfl,
    show ((M.submatrix r c).map (algebraMap R (FractionRing R))).det =
      algebraMap R (FractionRing R) (M.submatrix r c).det from (RingHom.map_det _ _).symm]
  exact (map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr hp

/-- the rank over the fraction field is attained by a minor that is nonzero in `R` -/
theorem exists_det_ne_zero_of_rank_fraction (M : Matrix ι κ R) :
    ∃ (r : Fin (M.map (algebraMap R (FractionRing R))).rank → ι)
      (c : Fin (M.map (algebraMap R (FractionRing R))).rank → κ), (M.submatrix r c).det ≠ 0 := by
  obtain ⟨r, c, h⟩ := Circle.GenRank.exists_submatrix_det_ne_zero (M.map (algebraMap R (FractionRing R)))
  refine ⟨r, c, fun h0 => h ?_⟩
  rw [show (M.map (algebraMap R (FractionRing R))).submatrix r c =
      (M.submatrix r c).map (algebraMap R (FractionRing R)) from rfl,
    show ((M.submatrix r c).map (algebraMap R (FractionRing R))).det =
      algebraMap R (FractionRing R) (M.submatrix r c).det from (RingHom.map_det _ _).symm, h0, map_zero]

/-- a minor that survives a specialization bounds its rank from below -/
theorem le_rank_map_of_det (ψ : R →+* F) (M : Matrix ι κ R) {N : ℕ} (r : Fin N → ι) (c : Fin N → κ)
    (h : ψ (M.submatrix r c).det ≠ 0) : N ≤ (M.map ψ).rank := by
  apply Circle.GenRank.le_rank_of_det_submatrix_ne_zero _ r c
  rwa [show (M.map ψ).submatrix r c = (M.submatrix r c).map ψ from rfl,
    show ((M.submatrix r c).map ψ).det = ψ (M.submatrix r c).det from (RingHom.map_det _ _).symm]

omit [IsDomain R] in
theorem rank_smul_of_isUnit [DecidableEq ι] {u : R} (hu : IsUnit u) (M : Matrix ι κ R) :
    (u • M).rank = M.rank := by
  have : u • M = (u • (1 : Matrix ι ι R)) * M := by rw [Matrix.smul_mul, Matrix.one_mul]
  rw [this, Matrix.rank_mul_eq_right_of_isUnit_det]
  rw [Matrix.det_smul, Matrix.det_one, mul_one]
  exact hu.pow _

end Claim4

namespace MvPolynomial

/-- a nonzero polynomial over an infinite field does not vanish everywhere -/
theorem exists_eval_ne_zero' {K σ : Type*} [Field K] [Infinite K] {p : MvPolynomial σ K} (hp : p ≠ 0) :
    ∃ x : σ → K, eval x p ≠ 0 := by
  by_contra h
  push Not at h
  exact hp (MvPolynomial.funext fun x => by rw [h x, map_zero])

end MvPolynomial
