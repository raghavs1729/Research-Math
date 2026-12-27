import P.Poly.UnitaryLog

/-!
# `det (exp X) = exp (tr X)` for skew-Hermitian `X`

Not in mathlib at this revision (listed as a TODO in `MatrixExponential`). For skew-Hermitian `X` the
Hermitian spectral theorem for `−iX` gives `X = U diag(iλ) U*`, so both sides are `exp(i Σ λ)`.
-/

open Matrix

namespace CirclePlan.Poly

variable {n : Type*} [Fintype n] [DecidableEq n]

theorem det_exp_skew (X : Matrix n n ℂ) (hX : Xᴴ = -X) :
    (NormedSpace.exp X).det = Complex.exp X.trace := by
  set H : Matrix n n ℂ := (-Complex.I) • X
  have hH : H.IsHermitian := by
    show Hᴴ = H
    rw [conjTranspose_smul, hX, Complex.star_def, Complex.conj_neg_I, smul_neg]
    exact (neg_smul _ _).symm
  set U : Matrix n n ℂ := (hH.eigenvectorUnitary : Matrix n n ℂ)
  have hU : U ∈ unitary (Matrix n n ℂ) := hH.eigenvectorUnitary.2
  set u := unitOfUnitary U hU
  have hu : (u : Matrix n n ℂ) = U := rfl
  have hu' : ((u⁻¹ : (Matrix n n ℂ)ˣ) : Matrix n n ℂ) = star U := rfl
  set lam := hH.eigenvalues
  have hspec : H = U * diagonal (fun j => (lam j : ℂ)) * star U := by
    have := hH.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply] at this
    exact this
  have hX' : X = (u : Matrix n n ℂ) * diagonal (fun j => Complex.I * lam j) *
      ((u⁻¹ : (Matrix n n ℂ)ˣ) : Matrix n n ℂ) := by
    have : X = Complex.I • H := by
      rw [smul_smul, mul_neg, Complex.I_mul_I, neg_neg, one_smul]
    rw [this, hspec, hu, hu', ← smul_mul_assoc, ← mul_smul_comm, ← diagonal_smul]
    rfl
  have hexpdiag : ∀ v : n → ℂ, NormedSpace.exp (diagonal v) = diagonal fun j => Complex.exp (v j) := by
    intro v
    rw [Matrix.exp_diagonal]
    congr 1
    funext j
    rw [Pi.exp_def, Complex.exp_eq_exp_ℂ]
  rw [hX', Matrix.exp_units_conj, hexpdiag, det_units_conj, det_diagonal, trace_units_conj,
    trace_diagonal, Complex.exp_sum]

end CirclePlan.Poly
