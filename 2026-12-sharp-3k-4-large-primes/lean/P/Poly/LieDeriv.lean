import P.Poly.LieBracket
import P.Poly.DetExp

/-!
# Lie algebra elements: derivatives of `t ↦ exp(tX)` at `0`

In a real Banach algebra: if `exp(tX) A = A` for all `t` then `X A = 0` (`mul_eq_zero_of_exp_mul`), and
symmetrically; if every `exp(tX)` is unitary then `X* = −X` (`star_eq_neg_of_exp_unitary`). For matrices: if
moreover `det exp(tX) = 1` for all `t`, then `tr X = 0` (`trace_eq_zero_of_det_exp`).
-/

open Filter Topology

namespace CirclePlan.Poly

section General

variable {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A]

theorem mul_eq_zero_of_exp_mul (X M : A) (h : ∀ t : ℝ, NormedSpace.exp (t • X) * M = M) :
    X * M = 0 := by
  have hd := (hasDerivAt_exp_smul_const (𝕂 := ℝ) X 0).mul_const M
  simp only [zero_smul, NormedSpace.exp_zero, one_mul] at hd
  have hc : HasDerivAt (fun t : ℝ => NormedSpace.exp (t • X) * M) 0 0 := by
    simp only [h]; exact hasDerivAt_const _ _
  exact hd.unique hc

theorem mul_eq_zero_of_mul_exp (X M : A) (h : ∀ t : ℝ, M * NormedSpace.exp (t • X) = M) :
    M * X = 0 := by
  have hd := (hasDerivAt_exp_smul_const (𝕂 := ℝ) X 0).const_mul M
  simp only [zero_smul, NormedSpace.exp_zero, one_mul] at hd
  have hc : HasDerivAt (fun t : ℝ => M * NormedSpace.exp (t • X)) 0 0 := by
    simp only [h]; exact hasDerivAt_const _ _
  exact hd.unique hc

theorem star_eq_neg_of_exp_unitary [StarRing A] [StarModule ℝ A] [ContinuousStar A] (X : A)
    (h : ∀ t : ℝ, star (NormedSpace.exp (t • X)) * NormedSpace.exp (t • X) = 1) : star X = -X := by
  have hd := ((hasDerivAt_exp_smul_const (𝕂 := ℝ) X 0).star).mul
    (hasDerivAt_exp_smul_const (𝕂 := ℝ) X 0)
  simp only [zero_smul, NormedSpace.exp_zero, one_mul, star_one, mul_one] at hd
  have hc : HasDerivAt (fun t : ℝ => star (NormedSpace.exp (t • X)) * NormedSpace.exp (t • X)) 0 0 := by
    simp only [h]; exact hasDerivAt_const _ _
  exact eq_neg_of_add_eq_zero_left (hd.unique hc)

end General

theorem eq_zero_of_exp_real_mul (z : ℂ) (h : ∀ t : ℝ, Complex.exp (t * z) = 1) : z = 0 := by
  by_contra hz
  have hpos : 0 < ‖z‖ := norm_pos_iff.mpr hz
  set t : ℝ := 1 / (‖z‖ + 1)
  have ht0 : t ≠ 0 := by positivity
  obtain ⟨k, hk⟩ := Complex.exp_eq_one_iff.mp (h t)
  have hnorm : ‖(t : ℂ) * z‖ < 1 := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity : (0 : ℝ) < t)]
    rw [show t * ‖z‖ = ‖z‖ / (‖z‖ + 1) by simp [t]; ring]
    rw [div_lt_one (by positivity)]; linarith
  rw [hk] at hnorm
  have hk0 : k = 0 := by
    by_contra hk0
    have h1 : (1 : ℝ) ≤ |(k : ℝ)| := by
      have : (1 : ℤ) ≤ |k| := Int.one_le_abs hk0
      exact_mod_cast this
    have h2 : ‖(k : ℂ) * (2 * Real.pi * Complex.I)‖ = |(k : ℝ)| * (2 * Real.pi) := by
      rw [norm_mul, norm_mul, norm_mul, Complex.norm_I, Complex.norm_intCast, Complex.norm_real,
        Real.norm_eq_abs, abs_of_pos Real.pi_pos, Complex.norm_two, mul_one]
    rw [h2] at hnorm
    nlinarith [Real.pi_gt_three]
  rw [hk0, Int.cast_zero, zero_mul] at hk
  exact hz ((mul_eq_zero.mp hk).resolve_left (by exact_mod_cast ht0))

variable {n : Type*} [Fintype n] [DecidableEq n]

theorem trace_eq_zero_of_det_exp (X : Matrix n n ℂ) (hX : X.conjTranspose = -X)
    (h : ∀ t : ℝ, (NormedSpace.exp (t • X)).det = 1) : X.trace = 0 := by
  apply eq_zero_of_exp_real_mul
  intro t
  have hskew : (t • X).conjTranspose = -(t • X) := by
    rw [Matrix.conjTranspose_smul, hX, star_trivial, smul_neg]
  rw [← h t, det_exp_skew _ hskew, Matrix.trace_smul, RCLike.real_smul_eq_coe_smul (K := ℂ),
    smul_eq_mul]
  rfl

end CirclePlan.Poly
