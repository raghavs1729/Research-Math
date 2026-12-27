import P.Claim4.KronRank
import P.Claim4.RankMax

/-!
# Algebra for (R1): diagonal congruence of `gMat`, sign absorption, ranks under field maps, generic transfer

* `rank_gMat_diag_conj`: `gMat` of the congruent family `Δ M Δ`, `Δ Φ Δ`, `Δ Ψ Δ` (`Δ` invertible diagonal) has
  the rank of `gMat M Φ Ψ` (same block): `blkA(ΔMΔ) = e Δ⁻¹ blkA(M) Δ⁻¹`, `blkK(ΔMΔ) = e Δ⁻¹ blkK(M) Δ`;
* `gMat_sign`: signs `σ_j = ±1` in the coefficients are absorbed into the directions;
* `rank_map_field`: an (injective) field homomorphism keeps the rank;
* `generic_of_spec`: a polynomial matrix over `(ℂ[σ])[T]` whose image under some ring homomorphism to a field has
  rank `≥ β` (and a polynomial `d` that survives it) has, for generic `c ∈ ℂ^σ`, rank `≥ β` over `ℂ(T)` after
  specializing the variables to `c` (and `d(c) ≠ 0`).
-/

open Matrix Polynomial

set_option linter.unusedSectionVars false

noncomputable section

namespace Claim4

section field

variable {K : Type*} [Field K] {n k m : Type*} [Fintype n] [DecidableEq n] [Fintype k] [DecidableEq k]
  [Fintype m]

theorem adjugate_diagonal_of_ne (d : k → K) (hd : ∀ i, d i ≠ 0) :
    adjugate (diagonal d) = (∏ i, d i) • diagonal fun i => (d i)⁻¹ := by
  rw [adjugate_diagonal]
  ext i j
  simp only [diagonal_apply, Matrix.smul_apply, smul_eq_mul]
  split_ifs with h
  · subst h
    rw [← Finset.mul_prod_erase Finset.univ d (Finset.mem_univ i)]
    field_simp [hd i]
  · simp

theorem submatrix_diag_conj (Δ : n → K) (M : Matrix n n K) (r c : k → n) :
    (diagonal Δ * M * diagonal Δ).submatrix r c =
      diagonal (fun i => Δ (r i)) * M.submatrix r c * diagonal (fun i => Δ (c i)) := by
  ext i j; simp [diagonal_mul, mul_diagonal]

theorem one_sub_mul_diag (Δ : n → K) (c : k → n) :
    (1 : Matrix n n K).submatrix id c * diagonal (fun i => (Δ (c i))⁻¹) =
      diagonal (fun v => (Δ v)⁻¹) * (1 : Matrix n n K).submatrix id c := by
  ext v i
  rw [mul_diagonal, diagonal_mul, submatrix_apply, Matrix.one_apply]
  split_ifs with h
  · simp only [id_eq] at h; subst h; simp
  · simp

theorem diag_mul_one_sub (Δ : n → K) (r : k → n) :
    diagonal (fun i => (Δ (r i))⁻¹) * (1 : Matrix n n K).submatrix r id =
      (1 : Matrix n n K).submatrix r id * diagonal (fun v => (Δ v)⁻¹) := by
  ext i v
  rw [mul_diagonal, diagonal_mul, submatrix_apply, Matrix.one_apply]
  split_ifs with h
  · simp only [id_eq] at h; subst h; simp
  · simp

variable (Δ : n → K) (hΔ : ∀ v, Δ v ≠ 0) (M : Matrix n n K) (r c : k → n)

include hΔ in
theorem blkA_diag_conj :
    blkA (diagonal Δ * M * diagonal Δ) r c =
      ((∏ i, Δ (c i)) * ∏ i, Δ (r i)) • (diagonal (fun v => (Δ v)⁻¹) * blkA M r c *
        diagonal (fun v => (Δ v)⁻¹)) := by
  rw [blkA, submatrix_diag_conj, adjugate_mul_distrib, adjugate_mul_distrib,
    adjugate_diagonal_of_ne (fun i => Δ (c i)) fun i => hΔ _,
    adjugate_diagonal_of_ne (fun i => Δ (r i)) fun i => hΔ _]
  simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  congr 1
  · ring
  have h1 := one_sub_mul_diag Δ c
  have h2 := diag_mul_one_sub Δ r
  calc (1 : Matrix n n K).submatrix id c * ((diagonal fun i => (Δ (c i))⁻¹) * ((M.submatrix r c).adjugate *
        diagonal fun i => (Δ (r i))⁻¹)) * (1 : Matrix n n K).submatrix r id
      = ((1 : Matrix n n K).submatrix id c * diagonal fun i => (Δ (c i))⁻¹) * (M.submatrix r c).adjugate *
          ((diagonal fun i => (Δ (r i))⁻¹) * (1 : Matrix n n K).submatrix r id) := by
        simp only [Matrix.mul_assoc]
    _ = (diagonal fun v => (Δ v)⁻¹) * ((1 : Matrix n n K).submatrix id c * (M.submatrix r c).adjugate *
          (1 : Matrix n n K).submatrix r id) * diagonal fun v => (Δ v)⁻¹ := by
        rw [h1, h2]; simp only [Matrix.mul_assoc]

include hΔ in
theorem det_diag_conj :
    ((diagonal Δ * M * diagonal Δ).submatrix r c).det =
      ((∏ i, Δ (c i)) * ∏ i, Δ (r i)) * (M.submatrix r c).det := by
  rw [submatrix_diag_conj, det_mul, det_mul, det_diagonal, det_diagonal]
  ring

theorem diag_inv_mul (hΔ : ∀ v, Δ v ≠ 0) : diagonal (fun v => (Δ v)⁻¹) * diagonal Δ = 1 := by
  rw [diagonal_mul_diagonal, ← diagonal_one]; congr 1; funext v; exact inv_mul_cancel₀ (hΔ v)

theorem diag_mul_inv (hΔ : ∀ v, Δ v ≠ 0) : diagonal Δ * diagonal (fun v => (Δ v)⁻¹) = 1 := by
  rw [diagonal_mul_diagonal, ← diagonal_one]; congr 1; funext v; exact mul_inv_cancel₀ (hΔ v)

include hΔ in
theorem blkK_diag_conj :
    blkK (diagonal Δ * M * diagonal Δ) r c =
      ((∏ i, Δ (c i)) * ∏ i, Δ (r i)) • (diagonal (fun v => (Δ v)⁻¹) * blkK M r c * diagonal Δ) := by
  rw [blkK, blkK, det_diag_conj Δ hΔ M r c, blkA_diag_conj Δ hΔ M r c]
  set e := (∏ i, Δ (c i)) * ∏ i, Δ (r i)
  have h1 : diagonal (fun v => (Δ v)⁻¹) * blkA M r c * diagonal (fun v => (Δ v)⁻¹) *
      (diagonal Δ * M * diagonal Δ) = diagonal (fun v => (Δ v)⁻¹) * (blkA M r c * M) * diagonal Δ := by
    simp only [← Matrix.mul_assoc]
    rw [Matrix.mul_assoc _ (diagonal fun v => (Δ v)⁻¹) (diagonal Δ), diag_inv_mul Δ hΔ, Matrix.mul_one]
  rw [Matrix.smul_mul, h1, Matrix.mul_sub, Matrix.sub_mul, smul_sub]
  congr 1
  rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, diag_inv_mul Δ hΔ, smul_smul]

include hΔ in
/-- **`gMat` under a diagonal congruence** -/
theorem rank_gMat_diag_conj (coef : m → K) (Φ Ψ : m → Matrix n n K) :
    (gMat (diagonal Δ * M * diagonal Δ) r c coef (fun a => diagonal Δ * Φ a * diagonal Δ)
      (fun a => diagonal Δ * Ψ a * diagonal Δ)).rank = (gMat M r c coef Φ Ψ).rank := by
  set e := (∏ i, Δ (c i)) * ∏ i, Δ (r i)
  have he : e ≠ 0 := mul_ne_zero (Finset.prod_ne_zero_iff.2 fun i _ => hΔ _)
    (Finset.prod_ne_zero_iff.2 fun i _ => hΔ _)
  have hDt : (diagonal Δ)ᵀ = diagonal Δ := diagonal_transpose _
  have hDit : (diagonal fun v => (Δ v)⁻¹)ᵀ = diagonal fun v => (Δ v)⁻¹ := diagonal_transpose _
  have hDiD' : ∀ X : Matrix n n K, (diagonal fun v => (Δ v)⁻¹) * (diagonal Δ * X) = X := fun X => by
    rw [← Matrix.mul_assoc, diag_inv_mul Δ hΔ, Matrix.one_mul]
  have hDDi' : ∀ X : Matrix n n K, diagonal Δ * ((diagonal fun v => (Δ v)⁻¹) * X) = X := fun X => by
    rw [← Matrix.mul_assoc, diag_mul_inv Δ hΔ, Matrix.one_mul]
  have key : gMat (diagonal Δ * M * diagonal Δ) r c coef (fun a => diagonal Δ * Φ a * diagonal Δ)
      (fun a => diagonal Δ * Ψ a * diagonal Δ) =
      (e * e * e) • (diagonal Δ * gMat M r c coef Φ Ψ * diagonal Δ) := by
    rw [gMat, gMat, blkA_diag_conj Δ hΔ M r c, blkK_diag_conj Δ hΔ M r c]
    simp only [Matrix.transpose_smul, Matrix.transpose_mul, hDt, hDit, Matrix.smul_mul, Matrix.mul_smul,
      Finset.smul_sum, Matrix.sum_mul, Matrix.mul_sum, smul_smul, Matrix.mul_assoc, hDiD', hDDi',
      Matrix.neg_mul, Matrix.mul_neg, smul_neg]
    congr 1
    refine Finset.sum_congr rfl fun a _ => ?_
    congr 1
    ring
  have hD : IsUnit (diagonal Δ).det := by
    rw [det_diagonal]; exact isUnit_iff_ne_zero.2 (Finset.prod_ne_zero_iff.2 fun v _ => hΔ v)
  rw [key, rank_smul_of_isUnit (isUnit_iff_ne_zero.2 (mul_ne_zero (mul_ne_zero he he) he))]
  rw [Matrix.rank_mul_eq_left_of_isUnit_det _ _ hD, Matrix.rank_mul_eq_right_of_isUnit_det _ _ hD]

/-- **signs in the coefficients** -/
theorem gMat_sign (M : Matrix n n K) (r c : k → n) (σ a : m → K) (hσ : ∀ j, σ j * σ j = 1)
    (Φ Ψ : m → Matrix n n K) :
    gMat M r c σ (fun j => (σ j * a j) • Φ j) Ψ = gMat M r c a Φ Ψ := by
  simp only [gMat, Matrix.smul_mul, smul_smul]
  congr 3
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [show σ j * (σ j * a j) = (σ j * σ j) * a j by ring, hσ j, one_mul]

/-- an injective homomorphism of fields keeps the rank -/
theorem rank_map_field {L : Type*} [Field L] (f : K →+* L) {p q : Type*} [Fintype p] [Fintype q]
    (A : Matrix p q K) : (A.map f).rank = A.rank := by
  apply le_antisymm
  · obtain ⟨r', c', h⟩ := Circle.GenRank.exists_submatrix_det_ne_zero (A.map f)
    apply Circle.GenRank.le_rank_of_det_submatrix_ne_zero A r' c'
    intro h0; apply h
    rw [show (A.map f).submatrix r' c' = (A.submatrix r' c').map f from rfl,
      show ((A.submatrix r' c').map f).det = f (A.submatrix r' c').det from (RingHom.map_det f _).symm, h0,
      map_zero]
  · obtain ⟨r', c', h⟩ := Circle.GenRank.exists_submatrix_det_ne_zero A
    apply Circle.GenRank.le_rank_of_det_submatrix_ne_zero _ r' c'
    rw [show (A.map f).submatrix r' c' = (A.submatrix r' c').map f from rfl,
      show ((A.submatrix r' c').map f).det = f (A.submatrix r' c').det from (RingHom.map_det f _).symm]
    exact (map_ne_zero f).2 h

end field

/-! ### generic transfer -/

section generic

open Circle

variable {σ : Type*} [Fintype σ] [DecidableEq σ] {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- **a specialization of a polynomial matrix with rank `≥ β` gives rank `≥ β` generically over `ℂ(T)`** -/
theorem generic_of_spec {F : Type*} [Field F] (U : Matrix ι κ (MvPolynomial σ ℂ)[X])
    (d : (MvPolynomial σ ℂ)[X]) (ψ : (MvPolynomial σ ℂ)[X] →+* F) (β : ℕ) (hd : ψ d ≠ 0)
    (hU : β ≤ (U.map ψ).rank) :
    Generically fun c : σ → ℂ => algebraMap ℂ[X] (FractionRing ℂ[X]) (specC c d) ≠ 0 ∧
      β ≤ ((U.map (specC c)).map (algebraMap ℂ[X] (FractionRing ℂ[X]))).rank := by
  classical
  obtain ⟨r', c', h⟩ := Circle.GenRank.exists_submatrix_det_ne_zero (U.map ψ)
  set f := (U.submatrix r' c').det * d
  have hψf : ψ f ≠ 0 := by
    rw [map_mul]
    refine mul_ne_zero ?_ hd
    rw [RingHom.map_det]; exact h
  have hf : f ≠ 0 := fun h0 => hψf (by rw [h0, map_zero])
  obtain ⟨k, hk⟩ : ∃ k, f.coeff k ≠ 0 := by
    by_contra hc; push_neg at hc; exact hf (Polynomial.ext fun k => by simp [hc k])
  have hinj : Function.Injective (algebraMap ℂ[X] (FractionRing ℂ[X])) := IsFractionRing.injective _ _
  refine ⟨f.coeff k, hk, fun c hc => ?_⟩
  have hs : specC c f ≠ 0 := by
    intro h0
    apply hc
    have := congrArg (fun p : ℂ[X] => p.coeff k) h0
    simpa [specC, Polynomial.coeff_map] using this
  rw [map_mul] at hs
  refine ⟨(map_ne_zero_iff _ hinj).2 (right_ne_zero_of_mul hs), ?_⟩
  refine hU.trans (Circle.GenRank.le_rank_of_det_submatrix_ne_zero _ r' c' ?_)
  · rw [show ((U.map (specC c)).map (algebraMap ℂ[X] (FractionRing ℂ[X]))).submatrix r' c' =
        ((U.submatrix r' c').map (specC c)).map (algebraMap ℂ[X] (FractionRing ℂ[X])) from rfl,
      show (((U.submatrix r' c').map (specC c)).map (algebraMap ℂ[X] (FractionRing ℂ[X]))).det =
        algebraMap ℂ[X] (FractionRing ℂ[X]) ((U.submatrix r' c').map (specC c)).det from
        (RingHom.map_det _ _).symm,
      show ((U.submatrix r' c').map (specC c)).det = specC c (U.submatrix r' c').det from
        (RingHom.map_det _ _).symm]
    exact (map_ne_zero_iff _ hinj).2 (left_ne_zero_of_mul hs)

end generic

end Claim4
