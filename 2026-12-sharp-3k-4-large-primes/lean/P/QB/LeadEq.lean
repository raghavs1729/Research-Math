import Mathlib.RingTheory.MvPolynomial.MonomialOrder
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Tactic.LinearCombination

/-!
# QB/LeadEq — `P θ_v R = R θ_v P` for all `v` forces equal leading monomials (Q39 connectedness)

`θ_v = x_v ∂_v`. For any monomial order, the coefficient of `P θ_v R` at `deg P + deg R` is
`lc P · (deg R)_v · lc R`, and symmetrically, so `(deg P)_v = (deg R)_v` for every `v` (characteristic 0).
Consequence: two nonzero polynomials with disjoint supports cannot satisfy all these relations. This
replaces the source's "the quotient has zero partial derivatives, hence is constant" (reduced.md l.57–59).
-/

open MvPolynomial MonomialOrder

noncomputable section

namespace Circle.QB

variable {σ K : Type*} [Field K] [CharZero K]

/-- the coefficients of `x_v ∂_v p` -/
lemma coeff_theta [DecidableEq σ] (v : σ) (p : MvPolynomial σ K) (c : σ →₀ ℕ) :
    (X v * pderiv v p).coeff c = (c v : K) * p.coeff c := by
  rw [coeff_X_mul']
  split_ifs with h
  · rw [coeff_pderiv, tsub_add_cancel_of_le (by simpa [Finsupp.single_le_iff,
      Nat.one_le_iff_ne_zero] using Finsupp.mem_support_iff.1 h)]
    rw [Finsupp.tsub_apply, Finsupp.single_eq_same]
    have : 1 ≤ c v := Nat.one_le_iff_ne_zero.2 (Finsupp.mem_support_iff.1 h)
    rw [mul_comm]; congr 1; push_cast [Nat.cast_sub this]; ring
  · rw [Finsupp.notMem_support_iff.1 h]; simp

lemma support_theta_subset [DecidableEq σ] (v : σ) (p : MvPolynomial σ K) :
    (X v * pderiv v p).support ⊆ p.support := by
  intro c hc
  rw [mem_support_iff, coeff_theta] at hc
  exact mem_support_iff.2 (right_ne_zero_of_mul hc)

/-- **equal leading monomials** -/
theorem degree_eq_of_theta (m : MonomialOrder σ) (P R : MvPolynomial σ K) (hP : P ≠ 0) (hR : R ≠ 0)
    (h : ∀ v, P * (X v * pderiv v R) = R * (X v * pderiv v P)) : m.degree P = m.degree R := by
  classical
  have hdeg : ∀ (v : σ) (p : MvPolynomial σ K), m.degree (X v * pderiv v p) ≼[m] m.degree p :=
    fun v p => m.degree_le_iff.2 fun c hc => m.le_degree (support_theta_subset v p hc)
  have hlcP : P.coeff (m.degree P) ≠ 0 := m.coeff_degree_ne_zero_iff.2 hP
  have hlcR : R.coeff (m.degree R) ≠ 0 := m.coeff_degree_ne_zero_iff.2 hR
  ext v
  have e := congrArg (fun q => q.coeff (m.degree P + m.degree R)) (h v)
  rw [m.coeff_mul_of_add_of_degree_le le_rfl (hdeg v R), add_comm,
    m.coeff_mul_of_add_of_degree_le le_rfl (hdeg v P), coeff_theta, coeff_theta] at e
  have : ((m.degree R v : ℕ) : K) = ((m.degree P v : ℕ) : K) := by
    have h2 : P.coeff (m.degree P) * R.coeff (m.degree R) ≠ 0 := mul_ne_zero hlcP hlcR
    apply mul_right_cancel₀ h2
    linear_combination e
  exact (Nat.cast_injective this).symm

/-- nonzero polynomials with disjoint supports violate one of the relations -/
theorem not_theta_of_disjoint (m : MonomialOrder σ) (P R : MvPolynomial σ K) (hP : P ≠ 0)
    (hR : R ≠ 0) (hd : Disjoint P.support R.support) :
    ¬ ∀ v, P * (X v * pderiv v R) = R * (X v * pderiv v P) := by
  intro h
  have := degree_eq_of_theta m P R hP hR h
  exact Finset.disjoint_left.1 hd (m.degree_mem_support hP) (this ▸ m.degree_mem_support hR)

end Circle.QB
