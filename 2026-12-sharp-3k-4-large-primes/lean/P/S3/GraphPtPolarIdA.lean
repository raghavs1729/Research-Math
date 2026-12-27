import P.S3.GraphPtSeedSel
import P.S3.Graph16Lift

/-!
# S3/GraphPtPolarIdA — `PolarIdent`, general lemmas

* `root_small`: a root of a monic polynomial with small lower coefficients is small;
* `coeff_scale`: coefficients of `∏ (X − c a_u)` against those of `∏ (X − a_u)`;
* `val_coeff_lt`: the lower coefficients of `∏ (X − b_u)` with all `v (b_u) < 1` have `v < 1`;
* `exists_near_ne`: a nonzero polynomial does not vanish identically near a point.
-/

open Polynomial

noncomputable section

namespace S3.GPt.PolarId

/-- a root of `x^n + Σ_{k<n} a_k x^k` with `Σ ‖a_k‖ ≤ 2^{-n}`, `n ≥ 1`, has `‖x‖ ≤ 1/2` -/
theorem root_small {n : ℕ} (hn : 0 < n) (a : ℕ → ℂ) (x : ℂ)
    (hx : x ^ n + ∑ k ∈ Finset.range n, a k * x ^ k = 0)
    (ha : ∑ k ∈ Finset.range n, ‖a k‖ ≤ (1 / 2 : ℝ) ^ n) : ‖x‖ ≤ 1 / 2 := by
  by_contra h
  push Not at h
  have h0 : x ^ n = -∑ k ∈ Finset.range n, a k * x ^ k := eq_neg_of_add_eq_zero_left hx
  have h1 : ‖x‖ ^ n ≤ ∑ k ∈ Finset.range n, ‖a k‖ * ‖x‖ ^ k := by
    rw [← norm_pow, h0, norm_neg]
    refine le_trans (norm_sum_le _ _) (le_of_eq ?_)
    exact Finset.sum_congr rfl fun k _ => by rw [norm_mul, norm_pow]
  have hpos : (0 : ℝ) < ‖x‖ := lt_trans (by norm_num) h
  have hhalf : (1 / 2 : ℝ) ^ n < ‖x‖ ^ n := pow_lt_pow_left₀ h (by norm_num) hn.ne'
  rcases le_or_gt ‖x‖ 1 with h1x | h1x
  · have h2 : ∑ k ∈ Finset.range n, ‖a k‖ * ‖x‖ ^ k ≤ ∑ k ∈ Finset.range n, ‖a k‖ :=
      Finset.sum_le_sum fun k _ => mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ hpos.le h1x)
    linarith
  · have h2 : ∑ k ∈ Finset.range n, ‖a k‖ * ‖x‖ ^ k ≤ (∑ k ∈ Finset.range n, ‖a k‖) * ‖x‖ ^ (n - 1) := by
      rw [Finset.sum_mul]
      refine Finset.sum_le_sum fun k hk => mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
      exact pow_le_pow_right₀ h1x.le (by have := Finset.mem_range.1 hk; omega)
    have h3 : (∑ k ∈ Finset.range n, ‖a k‖) * ‖x‖ ^ (n - 1) ≤ 1 * ‖x‖ ^ (n - 1) :=
      mul_le_mul_of_nonneg_right (le_trans ha (pow_le_one₀ (by norm_num) (by norm_num))) (by positivity)
    have h4 : ‖x‖ ^ (n - 1) < ‖x‖ ^ n := pow_lt_pow_right₀ h1x (by omega)
    linarith

variable {K : Type*} [Field K] {ι : Type*} [DecidableEq ι]

theorem coeff_X_sub_C_mul' (b : K) (p : K[X]) (k : ℕ) :
    ((X - C b) * p).coeff (k + 1) = p.coeff k - b * p.coeff (k + 1) := by
  rw [sub_mul, coeff_sub, coeff_X_mul, coeff_C_mul]

theorem coeff_X_sub_C_mul_zero' (b : K) (p : K[X]) :
    ((X - C b) * p).coeff 0 = -(b * p.coeff 0) := by
  rw [sub_mul, coeff_sub, coeff_X_mul_zero, coeff_C_mul, zero_sub]

/-- coefficients of the product with scaled roots -/
theorem coeff_scale (c : K) (a : ι → K) (S : Finset ι) (k : ℕ) :
    (∏ u ∈ S, (X - C (c * a u))).coeff k * c ^ k = c ^ S.card * (∏ u ∈ S, (X - C (a u))).coeff k := by
  induction S using Finset.induction_on generalizing k with
  | empty =>
    simp only [Finset.prod_empty, Finset.card_empty, pow_zero, one_mul, coeff_one]
    split_ifs with h
    · subst h; simp
    · simp
  | insert i S hi ih =>
    rw [Finset.prod_insert hi, Finset.prod_insert hi, Finset.card_insert_of_notMem hi]
    cases k with
    | zero =>
      rw [coeff_X_sub_C_mul_zero', coeff_X_sub_C_mul_zero']
      have := ih 0
      simp only [pow_zero, mul_one] at this ⊢
      rw [this]; ring
    | succ k =>
      rw [coeff_X_sub_C_mul', coeff_X_sub_C_mul']
      have h1 := ih k
      have h2 := ih (k + 1)
      linear_combination c * h1 - c * a i * h2

/-- lower coefficients of a product of `X − b_u` with small `b_u` are small -/
theorem val_coeff_lt {Γ : Type*} [LinearOrderedCommGroupWithZero Γ] (v : Valuation K Γ) (b : ι → K)
    (S : Finset ι) (hb : ∀ u ∈ S, v (b u) < 1) (k : ℕ) :
    v ((∏ u ∈ S, (X - C (b u))).coeff k) ≤ 1 ∧ (k < S.card → v ((∏ u ∈ S, (X - C (b u))).coeff k) < 1) := by
  induction S using Finset.induction_on generalizing k with
  | empty =>
    simp only [Finset.prod_empty, Finset.card_empty, coeff_one, Nat.not_lt_zero, false_imp_iff, and_true]
    split_ifs <;> simp
  | insert i S hi ih =>
    have hbi : v (b i) < 1 := hb i (Finset.mem_insert_self i S)
    have ih' := fun k => ih (fun u hu => hb u (Finset.mem_insert_of_mem hu)) k
    rw [Finset.prod_insert hi, Finset.card_insert_of_notMem hi]
    cases k with
    | zero =>
      rw [coeff_X_sub_C_mul_zero', Valuation.map_neg, map_mul]
      have h1 : v (b i) * v ((∏ u ∈ S, (X - C (b u))).coeff 0) < 1 :=
        lt_of_le_of_lt (mul_le_of_le_one_right' (ih' 0).1) hbi
      exact ⟨h1.le, fun _ => h1⟩
    | succ k =>
      rw [coeff_X_sub_C_mul']
      have h1 : v (b i * (∏ u ∈ S, (X - C (b u))).coeff (k + 1)) < 1 := by
        rw [map_mul]; exact lt_of_le_of_lt (mul_le_of_le_one_right' (ih' (k + 1)).1) hbi
      refine ⟨le_trans (Valuation.map_sub _ _ _) (max_le (ih' k).1 h1.le), fun hk => ?_⟩
      exact lt_of_le_of_lt (Valuation.map_sub _ _ _) (max_lt ((ih' k).2 (by omega)) h1)

omit [DecidableEq ι] in
/-- the product is monic of degree `|S|` -/
theorem natDegree_prod_X_sub_C' (b : ι → K) (S : Finset ι) :
    (∏ u ∈ S, (X - C (b u))).natDegree = S.card ∧ (∏ u ∈ S, (X - C (b u))).Monic := by
  have hm : (∏ u ∈ S, (X - C (b u))).Monic := monic_prod_of_monic _ _ fun u _ => monic_X_sub_C _
  refine ⟨?_, hm⟩
  rw [natDegree_prod_of_monic _ _ fun u _ => monic_X_sub_C _]
  simp

/-- a nonzero polynomial does not vanish identically near a point -/
theorem exists_near_ne {σ : Type*} [Fintype σ] {P : MvPolynomial σ ℂ} (hP : P ≠ 0) (x₀ : σ → ℂ)
    {U : Set (σ → ℂ)} (hU : U ∈ nhds x₀) : ∃ x ∈ U, MvPolynomial.eval x P ≠ 0 := by
  obtain ⟨V, hVU, hVo, hxV⟩ := mem_nhds_iff.1 hU
  obtain ⟨x, hx1, hx2⟩ := (S3.dense_eval_ne_zero hP).inter_open_nonempty V hVo ⟨x₀, hxV⟩
  exact ⟨x, hVU hx1, hx2⟩

end S3.GPt.PolarId
