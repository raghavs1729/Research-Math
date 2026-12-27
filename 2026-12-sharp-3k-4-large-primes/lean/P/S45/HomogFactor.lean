import Mathlib.Data.Complex.Basic
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Algebra.Polynomial.Degree.TrailingDegree
import Mathlib.Algebra.MvPolynomial.Polynomial
import Mathlib.RingTheory.Polynomial.Basic

/-!
# S45/HomogFactor — factors of polynomials homogeneous in a set of variables

For a finite set `S` of variables, `HomS S δ p`: every monomial of `p` has degree `δ` in the variables of
`S`. `homS_of_dvd`: a factor of a nonzero `HomS S δ` polynomial is `HomS S δ'` for some `δ' ≤ δ` (so
`δ = 0`, "does not involve `S`", passes to factors). Proof by the scaling `x_i ↦ t x_i` (`i ∈ S`) into
`R[t]`: a product equal to `C r · t^δ` has monomial factors (trailing degree = degree). Used for: factors of
`f(w^d, x)` lie in one list and are homogeneous in `x` (`S45/CoverSource.lean`), and the source's
"all factors of `S_*` are multihomogeneous".
-/

open MvPolynomial

noncomputable section

namespace Circle

namespace S45

namespace HF

variable {σ : Type*} [Fintype σ] [DecidableEq σ]

/-- homogeneous of degree `δ` in the variables of `S` -/
def HomS (S : Finset σ) (δ : ℕ) (p : MvPolynomial σ ℂ) : Prop :=
  ∀ c ∈ p.support, ∑ i ∈ S, c i = δ

/-- `x_i ↦ t x_i` for `i ∈ S` -/
def scaleS (S : Finset σ) : MvPolynomial σ ℂ →ₐ[ℂ] Polynomial (MvPolynomial σ ℂ) :=
  aeval fun i => Polynomial.C (X i) * Polynomial.X ^ (if i ∈ S then 1 else 0)

theorem scaleS_monomial (S : Finset σ) (c : σ →₀ ℕ) (r : ℂ) :
    scaleS S (monomial c r) = Polynomial.C (monomial c r) * Polynomial.X ^ (∑ i ∈ S, c i) := by
  rw [scaleS, aeval_monomial, Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
  simp only [mul_pow, Finset.prod_mul_distrib, ← pow_mul, Finset.prod_pow_eq_pow_sum]
  have hs : ∑ i, (if i ∈ S then 1 else 0) * c i = ∑ i ∈ S, c i := by
    simp only [ite_mul, one_mul, zero_mul]
    rw [Finset.sum_ite_mem, Finset.univ_inter]
  rw [hs]
  have hm : monomial c r = C r * ∏ i, X i ^ c i := by
    rw [MvPolynomial.monomial_eq, Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
  rw [hm, map_mul, map_prod]
  simp only [map_pow, MvPolynomial.algebraMap_eq, Polynomial.algebraMap_apply]
  ring

theorem coeff_scaleS (S : Finset σ) (p : MvPolynomial σ ℂ) (k : ℕ) :
    (scaleS S p).coeff k = ∑ c ∈ p.support.filter (fun c => ∑ i ∈ S, c i = k), monomial c (p.coeff c) := by
  classical
  conv_lhs => rw [p.as_sum, map_sum]
  rw [Polynomial.finsetSum_coeff, Finset.sum_filter]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [scaleS_monomial, Polynomial.coeff_C_mul_X_pow]
  split_ifs with h1 h2 h2 <;> first | rfl | exact absurd h1.symm h2 | exact absurd h2.symm h1

theorem coeff_scaleS_ne_zero (S : Finset σ) {p : MvPolynomial σ ℂ} {c : σ →₀ ℕ} (hc : c ∈ p.support) :
    (scaleS S p).coeff (∑ i ∈ S, c i) ≠ 0 := by
  intro h0
  have := congrArg (fun q : MvPolynomial σ ℂ => q.coeff c) h0
  rw [coeff_scaleS, coeff_sum, Finset.sum_eq_single c] at this
  · rw [coeff_monomial, if_pos rfl] at this
    exact (mem_support_iff.1 hc) (by simpa using this)
  · intro c' _ hc'; rw [coeff_monomial, if_neg (Ne.symm hc')]
  · intro hc'; simp [hc] at hc'

theorem scaleS_of_homS {S : Finset σ} {δ : ℕ} {r : MvPolynomial σ ℂ} (h : HomS S δ r) :
    scaleS S r = Polynomial.C r * Polynomial.X ^ δ := by
  refine Polynomial.ext fun k => ?_
  rw [coeff_scaleS, Polynomial.coeff_C_mul_X_pow]
  split_ifs with hk
  · subst hk
    conv_rhs => rw [r.as_sum]
    exact Finset.sum_congr (Finset.filter_true_of_mem fun c hc => h c hc) fun _ _ => rfl
  · exact Finset.sum_eq_zero fun c hc =>
      absurd ((Finset.mem_filter.1 hc).2.symm.trans (h c (Finset.mem_filter.1 hc).1)) hk

theorem homS_of_monomial {S : Finset σ} {p : MvPolynomial σ ℂ} {k : ℕ}
    (h : ∀ j, j ≠ k → (scaleS S p).coeff j = 0) : HomS S k p := by
  intro c hc
  by_contra hne
  exact coeff_scaleS_ne_zero S hc (h _ hne)

/-- **factors of `S`-homogeneous polynomials are `S`-homogeneous** -/
theorem homS_of_dvd {S : Finset σ} {δ : ℕ} {p r : MvPolynomial σ ℂ} (hr : r ≠ 0) (hrh : HomS S δ r)
    (hpr : p ∣ r) : ∃ δ' ≤ δ, HomS S δ' p := by
  obtain ⟨q, rfl⟩ := hpr
  have hp : p ≠ 0 := left_ne_zero_of_mul hr
  have hq : q ≠ 0 := right_ne_zero_of_mul hr
  have hP : scaleS S p ≠ 0 := fun h0 => hp (by
    have := coeff_scaleS_ne_zero S (Finsupp.mem_support_iff.2 ((MvPolynomial.ne_zero_iff.1 hp).choose_spec))
    exact absurd (by rw [h0, Polynomial.coeff_zero]) this)
  have hQ : scaleS S q ≠ 0 := fun h0 => hq (by
    have := coeff_scaleS_ne_zero S (Finsupp.mem_support_iff.2 ((MvPolynomial.ne_zero_iff.1 hq).choose_spec))
    exact absurd (by rw [h0, Polynomial.coeff_zero]) this)
  have key := scaleS_of_homS hrh
  rw [map_mul, Polynomial.C_mul_X_pow_eq_monomial] at key
  have h1 := Polynomial.natDegree_mul hP hQ
  have h2 := Polynomial.natTrailingDegree_mul hP hQ
  rw [key, Polynomial.natDegree_monomial, if_neg hr] at h1
  rw [key, Polynomial.natTrailingDegree_monomial hr] at h2
  have h3 := Polynomial.natTrailingDegree_le_natDegree (p := scaleS S p)
  have h4 := Polynomial.natTrailingDegree_le_natDegree (p := scaleS S q)
  refine ⟨(scaleS S p).natDegree, by omega, homS_of_monomial fun j hj => ?_⟩
  rcases lt_or_gt_of_ne hj with hlt | hgt
  · exact Polynomial.coeff_eq_zero_of_lt_natTrailingDegree (by omega)
  · exact Polynomial.coeff_eq_zero_of_natDegree_lt hgt

theorem homS_mul {S : Finset σ} {δ δ' : ℕ} {p q : MvPolynomial σ ℂ} (hp : HomS S δ p)
    (hq : HomS S δ' q) : HomS S (δ + δ') (p * q) := by
  intro c hc
  obtain ⟨a, ha, b, hb, rfl⟩ := Finset.mem_add.1 (support_mul p q hc)
  simp only [Finsupp.add_apply, Finset.sum_add_distrib, hp a ha, hq b hb]

end HF

end S45

end Circle
