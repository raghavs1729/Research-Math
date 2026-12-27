import P.Poly.UnitaryReduce

/-!
# M12: algebraic steps of the connectivity argument (quarter/unitary.md l.32–50)

* `conj_reflQuarter`: `g R_p g* = R_{g p}` for unitary `g` ("for every unit vector `v` on an orbit line the
  group contains `R_v` by conjugation").
* `linearIndependent_pow_mulVec`: the vectors `U^j p`, `0 ≤ j < b`, are a basis when the entries of `U`
  are distinct and all `p_i ≠ 0` ("the lines of `U^j p` span `D` by Vandermonde").
* `mul_mem_spectrum_of_cyclic`: a matrix sending each summand of a `ZMod r`-graded decomposition to the
  next has spectrum invariant under multiplication by any `r`-th root of unity ("a matrix cycling `r`
  summands is similar to itself times `exp(2πi/r)`"). Stated for coordinate gradings; the source applies
  it to the orthogonal spans of the components, i.e. after a unitary change of basis, which preserves
  spectra.
-/

open Matrix

namespace CirclePlan.Poly

variable {b : ℕ}

/-- `g R_p g* = R_{g p}` for unitary `g`. -/
theorem conj_reflQuarter (g : Matrix (Fin b) (Fin b) ℂ) (hg : g ∈ unitary (Matrix (Fin b) (Fin b) ℂ))
    (p : Fin b → ℂ) : g * reflQuarter p * star g = reflQuarter (g *ᵥ p) := by
  have h1 : g * star g = 1 := Matrix.mem_unitaryGroup_iff.mp hg
  rw [reflQuarter, reflQuarter, mul_add, add_mul, mul_one, h1, mul_smul_comm, smul_mul_assoc]
  congr 2
  ext i j
  rw [star_eq_conjTranspose]
  simp only [Matrix.mul_apply, vecMulVec_apply, mulVec, dotProduct, conjTranspose_apply, Pi.star_apply,
    star_sum, star_mul', Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
  ring

/-- the vectors `U^j p` (`j < b`) are linearly independent -/
theorem linearIndependent_pow_mulVec (u : Fin b → ℂ) (hinj : Function.Injective u) (p : Fin b → ℂ)
    (hp0 : ∀ i, p i ≠ 0) :
    LinearIndependent ℂ (fun j : Fin b => (diagonal u) ^ (j : ℕ) *ᵥ p) := by
  have hM : (diagonal p * vandermonde u).det ≠ 0 := by
    rw [det_mul, det_diagonal]
    exact mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun i _ => hp0 i)
      (det_vandermonde_ne_zero_iff.mpr hinj)
  have hcols : (fun j : Fin b => (diagonal u) ^ (j : ℕ) *ᵥ p) = (diagonal p * vandermonde u).col := by
    funext j i
    simp [diagonal_pow, mulVec_diagonal, Matrix.col, diagonal_mul, vandermonde_apply, mul_comm]
  rw [hcols, linearIndependent_col_iff_isUnit, isUnit_iff_isUnit_det]
  exact isUnit_iff_ne_zero.mpr hM

/-- `z ∈ σ(A) ↔ det (z − A) = 0` -/
theorem mem_spectrum_iff_det {n : Type*} [Fintype n] [DecidableEq n] (A : Matrix n n ℂ) (z : ℂ) :
    z ∈ spectrum ℂ A ↔ (z • (1 : Matrix n n ℂ) - A).det = 0 := by
  rw [spectrum.mem_iff, Algebra.algebraMap_eq_smul_one, isUnit_iff_isUnit_det, isUnit_iff_ne_zero,
    not_not]

/-- A matrix mapping the `k`-th coordinate summand of a `ZMod r`-grading to the `(k+1)`-st has
spectrum invariant under multiplication by `r`-th roots of unity. -/
theorem mul_mem_spectrum_of_cyclic {n : Type*} [Fintype n] [DecidableEq n] {r : ℕ} [NeZero r]
    (A : Matrix n n ℂ) (c : n → ZMod r) (hA : ∀ i j, A i j ≠ 0 → c i = c j + 1)
    (ζ : ℂ) (hζ : ζ ^ r = 1) {z : ℂ} (hz : z ∈ spectrum ℂ A) : ζ * z ∈ spectrum ℂ A := by
  have hζ0 : ζ ≠ 0 := by
    rintro rfl; rw [zero_pow (NeZero.ne r)] at hζ; exact zero_ne_one hζ
  have hmod : ∀ m : ℕ, ζ ^ (m % r) = ζ ^ m := fun m => by
    conv_rhs => rw [← Nat.mod_add_div m r, pow_add, pow_mul, hζ, one_pow, mul_one]
  -- `S = diag(ζ^{-c_i})` satisfies `S A = ζ⁻¹ A S`
  set S : Matrix n n ℂ := diagonal fun i => ζ⁻¹ ^ (c i).val
  have hS : S * A = ζ⁻¹ • (A * S) := by
    ext i j
    simp only [S, diagonal_mul]
    by_cases h : A i j = 0
    · simp [h]
    rw [hA i j h, ZMod.val_add, ZMod.val_one_eq_one_mod]
    have hmod' : ∀ m : ℕ, ζ⁻¹ ^ (m % r) = ζ⁻¹ ^ m := fun m => by
      rw [inv_pow, inv_pow, hmod]
    rw [hmod', Matrix.smul_apply, Matrix.mul_diagonal, smul_eq_mul, pow_add, hmod' 1, pow_one]
    ring
  have hSdet : S.det ≠ 0 := by
    rw [det_diagonal]
    exact Finset.prod_ne_zero_iff.mpr fun i _ => pow_ne_zero _ (inv_ne_zero hζ0)
  rw [mem_spectrum_iff_det] at hz ⊢
  have key : S * (z • (1 : Matrix n n ℂ) - A) = (ζ⁻¹ • ((ζ * z) • (1 : Matrix n n ℂ) - A)) * S := by
    rw [mul_sub, hS, smul_sub, sub_mul, smul_smul, inv_mul_cancel_left₀ hζ0]
    simp
  have h := congrArg Matrix.det key
  rw [det_mul, det_mul, hz, mul_zero, det_smul] at h
  rcases mul_eq_zero.mp h.symm with h | h
  · rcases mul_eq_zero.mp h with h | h
    · exact absurd h (pow_ne_zero _ (inv_ne_zero hζ0))
    · exact h
  · exact absurd h hSdet

/-- the form used in the aperiodicity hypothesis of M12: invariance under `exp(2πi/r)` -/
theorem exp_mul_mem_spectrum_of_cyclic {n : Type*} [Fintype n] [DecidableEq n] {r : ℕ} [NeZero r]
    (A : Matrix n n ℂ) (c : n → ZMod r) (hA : ∀ i j, A i j ≠ 0 → c i = c j + 1)
    {z : ℂ} (hz : z ∈ spectrum ℂ A) :
    Complex.exp (2 * Real.pi * Complex.I / r) * z ∈ spectrum ℂ A :=
  mul_mem_spectrum_of_cyclic A c hA _ (Complex.isPrimitiveRoot_exp r (NeZero.ne r)).pow_eq_one hz

end CirclePlan.Poly
