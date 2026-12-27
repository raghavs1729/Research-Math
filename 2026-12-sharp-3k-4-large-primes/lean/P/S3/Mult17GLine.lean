import P.S3.Mult17GSpec

/-!
# S3/Mult17GLine — the glue at one point

At a point `(z, x)` with `x = y + w`, `y ∈ H₀`, `f(z, ·) = 0` on `H₀`, and a vector `h = q + c w` (`q ∈ H₀`):
`ε ↦ f(z, h + εx)` has the root `−c` (as `h − cx = q − cy ∈ H₀`), and it is simple as soon as
`d_x f(z, h − cx) · w ≠ 0` (the derivative along `x = y + w` equals the derivative along `w`, because the
derivative along `H₀` of a polynomial vanishing on `H₀` is zero at points of `H₀`). w2-a6.tex l.1017–1022.
-/

open Polynomial Circle

noncomputable section

namespace S3.M17

section Calc

variable {σ : Type*}

/-- derivative of a polynomial along a line (same statement and proof as `S3.hasDerivAt_eval_line`) -/
theorem hasDerivAt_eval_line' (p : MvPolynomial σ ℂ) (x h : σ → ℂ) [Fintype σ] :
    HasDerivAt (fun s : ℂ => MvPolynomial.eval (x + s • h) p)
      (∑ o, MvPolynomial.eval x (MvPolynomial.pderiv o p) * h o) 0 := by
  classical
  induction p using MvPolynomial.induction_on with
  | C c => simpa using hasDerivAt_const (0 : ℂ) c
  | add p q hp hq =>
    simp only [map_add, add_mul, Finset.sum_add_distrib]
    exact hp.add hq
  | mul_X p o hp =>
    have hl : HasDerivAt (fun s : ℂ => (x + s • h) o) (h o) 0 := by
      have := ((hasDerivAt_id (0 : ℂ)).mul_const (h o)).const_add (x o)
      simpa using this
    have := hp.mul hl
    simp only [map_mul, MvPolynomial.eval_X, zero_smul, add_zero] at this ⊢
    refine this.congr_deriv ?_
    have key : ∀ o', MvPolynomial.eval x (MvPolynomial.pderiv o' (p * MvPolynomial.X o)) =
        MvPolynomial.eval x (MvPolynomial.pderiv o' p) * x o + MvPolynomial.eval x p *
        (if o' = o then 1 else 0) := by
      intro o'
      rw [Derivation.leibniz, MvPolynomial.pderiv_X]
      by_cases h : o' = o
      · subst h; simp [mul_comm]; ring
      · simp [h, Pi.single_apply, Ne.symm h, mul_comm]
    simp only [key, add_mul, Finset.sum_add_distrib, mul_ite, mul_one, mul_zero, ite_mul, zero_mul,
      Finset.sum_ite_eq', Finset.mem_univ, if_true, Finset.sum_mul]
    congr 1
    exact Finset.sum_congr rfl fun o' _ => by ring

end Calc

variable {m₁ m₂ m₃ : ℕ}

/-- the point `(z, v)` as a function on `ZX` -/
def ptZX (z : ℂ) (v : Idx m₁ m₂ m₃ → ℂ) : ZX m₁ m₂ m₃ → ℂ := fun o => Option.elim o z v

theorem evalZX_eq (z : ℂ) (v : Idx m₁ m₂ m₃ → ℂ) (f : MvPolynomial (ZX m₁ m₂ m₃) ℂ) :
    evalZX (z, v) f = MvPolynomial.eval (ptZX z v) f := rfl

theorem eval_lineC (f : MvPolynomial (ZX m₁ m₂ m₃) ℂ) (z : ℂ) (A B : Idx m₁ m₂ m₃ → ℂ) (t : ℂ) :
    (lineC f z A B).eval t = MvPolynomial.eval (ptZX z (A + t • B)) f := by
  induction f using MvPolynomial.induction_on with
  | C c =>
    rw [lineC, MvPolynomial.aeval_C, MvPolynomial.eval_C, Polynomial.algebraMap_apply, Algebra.algebraMap_self,
      RingHom.id_apply, Polynomial.eval_C]
  | add f g hf hg => rw [lineC] at hf hg ⊢; rw [map_add, eval_add, hf, hg, map_add]
  | mul_X f o hf =>
    rw [lineC] at hf ⊢
    rw [map_mul, eval_mul, hf, map_mul, MvPolynomial.aeval_X, MvPolynomial.eval_X]
    congr 1
    rcases o with _ | a
    · simp [ptZX]
    · simp only [ptZX, Option.elim, eval_add, eval_mul, eval_C, eval_X, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      try ring

theorem eval_derivative_lineC (f : MvPolynomial (ZX m₁ m₂ m₃) ℂ) (z : ℂ) (A B : Idx m₁ m₂ m₃ → ℂ) (t : ℂ) :
    (derivative (lineC f z A B)).eval t =
      ∑ a, MvPolynomial.eval (ptZX z (A + t • B)) (MvPolynomial.pderiv (some a) f) * B a := by
  have h1 : HasDerivAt (fun s => (lineC f z A B).eval (t + s)) ((derivative (lineC f z A B)).eval t) 0 := by
    have := (Polynomial.hasDerivAt (lineC f z A B) (t + 0)).comp_const_add t 0
    simpa using this
  have h2 := hasDerivAt_eval_line' f (ptZX z (A + t • B)) (ptZX 0 B)
  have e : (fun s : ℂ => MvPolynomial.eval (ptZX z (A + t • B) + s • ptZX 0 B) f) =
      fun s => (lineC f z A B).eval (t + s) := by
    funext s
    rw [eval_lineC]
    refine congrArg (fun q => MvPolynomial.eval q f) ?_
    funext o
    rcases o with _ | a
    · simp [ptZX]
    · simp [ptZX, add_smul, add_assoc]
  rw [e] at h2
  rw [h1.unique h2, Fintype.sum_option]
  simp [ptZX]

theorem rootMultiplicity_eq_one_of {P : ℂ[X]} {t : ℂ} (h0 : P.IsRoot t) (h1 : (derivative P).eval t ≠ 0) :
    P.rootMultiplicity t = 1 := by
  have hP : P ≠ 0 := by rintro rfl; simp at h1
  have hpos := (rootMultiplicity_pos hP).2 h0
  have hle : ¬ 1 < P.rootMultiplicity t := fun h => h1 ((one_lt_rootMultiplicity_iff_isRoot hP).1 h).2
  omega

/-- the derivative along a subspace of a polynomial vanishing on it is zero at its points -/
theorem dir_deriv_zero (f : MvPolynomial (ZX m₁ m₂ m₃) ℂ) (z : ℂ) (S : Submodule ℂ (Idx m₁ m₂ m₃ → ℂ))
    (hvan : ∀ g ∈ S, MvPolynomial.eval (ptZX z g) f = 0) {g h : Idx m₁ m₂ m₃ → ℂ} (hg : g ∈ S) (hh : h ∈ S) :
    ∑ a, MvPolynomial.eval (ptZX z g) (MvPolynomial.pderiv (some a) f) * h a = 0 := by
  have hz : lineC f z g h = 0 := by
    refine Polynomial.funext fun t => ?_
    rw [eval_lineC, eval_zero]
    exact hvan _ (S.add_mem hg (S.smul_mem t hh))
  have := eval_derivative_lineC f z g h 0
  rw [hz, derivative_zero, eval_zero, zero_smul, add_zero] at this
  exact this.symm

/-- **the glue at one point** -/
theorem simple_root_at_point (f : MvPolynomial (ZX m₁ m₂ m₃) ℂ) (z : ℂ) (H₀ : Submodule ℂ (Idx m₁ m₂ m₃ → ℂ))
    {x y w h q : Idx m₁ m₂ m₃ → ℂ} {c : ℂ} (hx : x = y + w) (hy : y ∈ H₀) (hq : q ∈ H₀) (hh : h = q + c • w)
    (hvan : ∀ g ∈ H₀, MvPolynomial.eval (ptZX z g) f = 0)
    (hφ : ∑ a, MvPolynomial.eval (ptZX z (h - c • x)) (MvPolynomial.pderiv (some a) f) * w a ≠ 0) :
    (lineC f z h x).rootMultiplicity (-c) = 1 := by
  have hg : h + (-c) • x = q - c • y := by rw [hh, hx]; module
  have hg0 : h + (-c) • x ∈ H₀ := by rw [hg]; exact H₀.sub_mem hq (H₀.smul_mem c hy)
  have hsub : h - c • x = h + (-c) • x := by module
  refine rootMultiplicity_eq_one_of ?_ ?_
  · rw [IsRoot, eval_lineC]; exact hvan _ hg0
  · rw [eval_derivative_lineC]
    have hd := dir_deriv_zero f z H₀ hvan hg0 hy
    have e : ∀ a, MvPolynomial.eval (ptZX z (h + (-c) • x)) (MvPolynomial.pderiv (some a) f) * x a =
        MvPolynomial.eval (ptZX z (h + (-c) • x)) (MvPolynomial.pderiv (some a) f) * y a +
        MvPolynomial.eval (ptZX z (h + (-c) • x)) (MvPolynomial.pderiv (some a) f) * w a := fun a => by
      rw [hx, Pi.add_apply, mul_add]
    rw [Finset.sum_congr rfl fun a _ => e a, Finset.sum_add_distrib, hd, zero_add, ← hsub]
    exact hφ

end S3.M17
