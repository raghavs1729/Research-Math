import P.Grid.LineSpec

/-!
# Grid/HomogAux — homogeneous components and specialization of polynomials

* `exists_specialize`: a nonzero polynomial in `σ ⊕ τ` stays nonzero after substituting suitable
  constants for the `τ` variables.
* `eval_smul_sum`: `p(λx) = Σ_{i<R} λ^i p_i(x)` for `R > totalDegree p`.
* `coeff_ext`: equal polynomial functions of `λ` have equal coefficients.
* `component_mul_of_scaling`: if `N(λx) D(x) = λ N(x) D(λx)` for all `x, λ`, then
  `N_{d+1} D = N D_d` for every `d` (top components of a degree-one homogeneous fraction).
* `component_comp`: homogeneous components commute with a homogeneous substitution that fixes `p`.
-/

open MvPolynomial Finset

noncomputable section

namespace Circle.Grid

variable {σ τ : Type*}

/-- substitute constants `w` for the `τ` variables -/
def specialize (w : τ → ℂ) : MvPolynomial (σ ⊕ τ) ℂ →ₐ[ℂ] MvPolynomial σ ℂ :=
  aeval (Sum.elim X (fun t => C (w t)))

theorem eval_specialize (w : τ → ℂ) (x : σ → ℂ) (p : MvPolynomial (σ ⊕ τ) ℂ) :
    eval x (specialize w p) = eval (Sum.elim x w) p := by
  induction p using MvPolynomial.induction_on with
  | C a => simp [specialize]
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p i hp =>
    simp only [map_mul, hp]
    rcases i with i | i <;> simp [specialize]

theorem exists_eval_ne_zero'' {ι : Type*} (p : MvPolynomial ι ℂ) (hp : p ≠ 0) :
    ∃ x, eval x p ≠ 0 := by
  by_contra h
  push Not at h
  exact hp (MvPolynomial.funext fun x => by simp [h x])

theorem exists_specialize (p : MvPolynomial (σ ⊕ τ) ℂ) (hp : p ≠ 0) :
    ∃ w : τ → ℂ, specialize w p ≠ 0 := by
  obtain ⟨z, hz⟩ := exists_eval_ne_zero'' p hp
  refine ⟨fun t => z (Sum.inr t), fun h0 => hz ?_⟩
  have := congrArg (eval (fun s => z (Sum.inl s))) h0
  rw [eval_specialize, map_zero] at this
  have hz' : Sum.elim (fun s => z (Sum.inl s)) (fun t => z (Sum.inr t)) = z := by
    funext s; rcases s with s | s <;> rfl
  rwa [hz'] at this

variable {ι : Type*}

/-- `p(λx) = Σ_{i<R} λ^i p_i(x)` -/
theorem eval_smul_sum (p : MvPolynomial ι ℂ) (R : ℕ) (hR : p.totalDegree < R) (c : ℂ)
    (x : ι → ℂ) :
    eval (c • x) p = ∑ i ∈ range R, c ^ i * eval x (homogeneousComponent i p) := by
  conv_lhs => rw [← sum_homogeneousComponent p]
  rw [map_sum]
  have hsub : range (p.totalDegree + 1) ⊆ range R := by
    intro i hi; simp only [mem_range] at hi ⊢; omega
  rw [← Finset.sum_subset hsub]
  · exact Finset.sum_congr rfl fun i _ =>
      (homogeneousComponent_isHomogeneous i p).eval_smul c x
  · intro i hi hni
    simp only [mem_range, not_lt] at hi hni
    rw [homogeneousComponent_eq_zero i p (by omega), map_zero, mul_zero]

/-- coefficients of a polynomial function of `λ` -/
theorem coeff_ext (R : ℕ) (a b : ℕ → ℂ)
    (h : ∀ c : ℂ, ∑ i ∈ range R, c ^ i * a i = ∑ i ∈ range R, c ^ i * b i) :
    ∀ i < R, a i = b i := by
  set PA : _root_.Polynomial ℂ := ∑ i ∈ range R, _root_.Polynomial.C (a i) * _root_.Polynomial.X ^ i
  set PB : _root_.Polynomial ℂ := ∑ i ∈ range R, _root_.Polynomial.C (b i) * _root_.Polynomial.X ^ i
  have hP : PA = PB := by
    apply _root_.Polynomial.funext
    intro c
    simp only [PA, PB, _root_.Polynomial.eval_finsetSum, _root_.Polynomial.eval_mul,
      _root_.Polynomial.eval_C, _root_.Polynomial.eval_pow, _root_.Polynomial.eval_X]
    simpa only [mul_comm] using h c
  intro i hi
  have := congrArg (fun P : _root_.Polynomial ℂ => P.coeff i) hP
  simp only [PA, PB, _root_.Polynomial.finsetSum_coeff, _root_.Polynomial.coeff_C_mul_X_pow] at this
  rwa [Finset.sum_ite_eq, Finset.sum_ite_eq, if_pos (mem_range.2 hi),
    if_pos (mem_range.2 hi)] at this

/-- **top components of a degree-one fraction** -/
theorem component_mul_of_scaling (N D : MvPolynomial ι ℂ)
    (h : ∀ (c : ℂ) (x : ι → ℂ), eval (c • x) N * eval x D = c * eval x N * eval (c • x) D)
    (d : ℕ) : homogeneousComponent (d + 1) N * D = N * homogeneousComponent d D := by
  apply MvPolynomial.funext
  intro x
  set R := N.totalDegree + D.totalDegree + d + 3
  have hD : D.totalDegree < R := by omega
  set a : ℕ → ℂ := fun i => eval x (homogeneousComponent i N) * eval x D
  set b : ℕ → ℂ := fun i => if i = 0 then 0 else eval x N * eval x (homogeneousComponent (i - 1) D)
  have key : ∀ c : ℂ, ∑ i ∈ range (R + 1), c ^ i * a i = ∑ i ∈ range (R + 1), c ^ i * b i := by
    intro c
    have e := h c x
    rw [eval_smul_sum N (R + 1) (by omega), eval_smul_sum D R hD, Finset.sum_mul,
      Finset.mul_sum] at e
    have e1 : ∑ i ∈ range (R + 1), c ^ i * a i =
        ∑ i ∈ range (R + 1), c ^ i * eval x (homogeneousComponent i N) * eval x D := by
      refine Finset.sum_congr rfl (fun i _ => ?_)
      simp only [a]; ring
    have e2 : ∑ i ∈ range R, c * eval x N * (c ^ i * eval x (homogeneousComponent i D)) =
        ∑ i ∈ range R, c ^ (i + 1) * b (i + 1) := by
      refine Finset.sum_congr rfl (fun i _ => ?_)
      simp only [b, Nat.succ_ne_zero, ite_false, Nat.add_sub_cancel]; ring
    have e3 : ∑ i ∈ range R, c ^ (i + 1) * b (i + 1) = ∑ i ∈ range (R + 1), c ^ i * b i := by
      rw [Finset.sum_range_succ' _ R]; simp [b]
    rw [e1, e, e2, e3]
  have := coeff_ext (R + 1) a b key (d + 1) (by omega)
  simp only [a, b, Nat.succ_ne_zero, ite_false, Nat.add_sub_cancel] at this
  simp only [map_mul]
  exact this

/-- homogeneous components commute with a homogeneous substitution fixing `p` -/
theorem component_comp (p : MvPolynomial ι ℂ) (L : (ι → ℂ) → (ι → ℂ))
    (hL : ∀ (c : ℂ) (x : ι → ℂ), L (c • x) = c • L x) (hp : ∀ x, eval (L x) p = eval x p)
    (i : ℕ) (x : ι → ℂ) : eval (L x) (homogeneousComponent i p) = eval x (homogeneousComponent i p) := by
  set R := p.totalDegree + i + 1
  have hR : p.totalDegree < R := by omega
  have key : ∀ c : ℂ, ∑ j ∈ range R, c ^ j * eval (L x) (homogeneousComponent j p) =
      ∑ j ∈ range R, c ^ j * eval x (homogeneousComponent j p) := by
    intro c
    rw [← eval_smul_sum p R hR, ← eval_smul_sum p R hR, ← hL, hp]
  exact coeff_ext R _ _ key i (by omega)

end Circle.Grid
