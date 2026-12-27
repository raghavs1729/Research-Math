import P.S3.OrdRoots

/-!
# S3/Graph16Roots — roots of a monic product congruent to `X^{N−2}(X − g)²`

Over a field `K` with a valuation subring `A`: if `P = ∏ᵢ (X − βᵢ)^{2dᵢ}` (`N = Σ 2dᵢ`) has
`P_k ≡ [X^{N−2}(X − g)²]_k` for every `k` (`g` integral), then every `βᵢ` with `dᵢ ≥ 1` is integral and
congruent to `0` or to `g` (`roots_cong`); if moreover `g` is a unit, exactly one index `i₀` has `βᵢ₀ ≡ g`, with
`dᵢ₀ = 1`, and all other `βᵢ` (`dᵢ ≥ 1`) are `≡ 0` (`roots_cong_unit`). (No `s²`-integrality is needed; compare
`PV.roots_polar`.)
-/

open Polynomial

noncomputable section

namespace S3.G16

variable {K : Type*} [Field K] (A : ValuationSubring K)

local notation "v" => A.valuation

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem prod_monic (b : ι → K) (e : ι → ℕ) : (∏ i, (X - C (b i)) ^ e i : K[X]).Monic :=
  monic_prod_of_monic _ _ fun i _ => (monic_X_sub_C _).pow _

/-- **roots of a monic product congruent to `X^{N−2}(X − g)²`** -/
theorem roots_cong (β : ι → K) (d : ι → ℕ) {g : K} (hg : v g ≤ 1)
    (h : ∀ k, v ((∏ i, (X - C (β i)) ^ (2 * d i)).coeff k -
      (X ^ (∑ i, 2 * d i - 2) * (X - C g) ^ 2 : K[X]).coeff k) < 1) :
    (∀ i, v (β i) ≤ 1 ∨ d i = 0) ∧
    ∀ i, 1 ≤ d i → v (β i) < 1 ∨ v (β i - g) < 1 := by
  classical
  set N := ∑ i, 2 * d i
  set P : K[X] := ∏ i, (X - C (β i)) ^ (2 * d i)
  set gA : A := ⟨g, (A.valuation_le_one_iff g).1 hg⟩
  set Q' : A[X] := X ^ (N - 2) * (X - C gA) ^ 2
  have hQ : Q'.map A.subtype = (X ^ (N - 2) * (X - C g) ^ 2 : K[X]) := by
    simp [Q', Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_sub, gA]
  have hQint : ∀ k, v ((X ^ (N - 2) * (X - C g) ^ 2 : K[X]).coeff k) ≤ 1 := fun k => by
    rw [← hQ]; exact PV.integral_of_A A _ k
  have hPint : ∀ k, v (P.coeff k) ≤ 1 := fun k => by
    have e : P.coeff k = (P.coeff k - (X ^ (N - 2) * (X - C g) ^ 2 : K[X]).coeff k) +
        (X ^ (N - 2) * (X - C g) ^ 2 : K[X]).coeff k := by ring
    rw [e]; exact le_trans (Valuation.map_add _ _ _) (max_le (h k).le (hQint k))
  have hβ : ∀ i, v (β i) ≤ 1 ∨ d i = 0 := by
    intro i
    by_cases hd : d i = 0
    · exact Or.inr hd
    refine Or.inl (PV.val_root_le A (prod_monic _ _) hPint ?_)
    rw [eval_prod]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by
      rw [eval_pow, eval_sub, eval_X, eval_C, sub_self, zero_pow (by omega)])
  refine ⟨hβ, fun i hi => ?_⟩
  have hβi : v (β i) ≤ 1 := (hβ i).resolve_right (by omega)
  -- `P(β i) = 0` and `P ≡ Q` give `Q(β i) ≡ 0`
  have hQβ : v ((X ^ (N - 2) * (X - C g) ^ 2 : K[X]).eval (β i)) < 1 := by
    have hPβ : P.eval (β i) = 0 := by
      rw [eval_prod]
      exact Finset.prod_eq_zero (Finset.mem_univ i) (by
        rw [eval_pow, eval_sub, eval_X, eval_C, sub_self, zero_pow (by omega)])
    set n := max P.natDegree (X ^ (N - 2) * (X - C g) ^ 2 : K[X]).natDegree + 1
    have e : (X ^ (N - 2) * (X - C g) ^ 2 : K[X]).eval (β i) = ∑ k ∈ Finset.range n,
        ((X ^ (N - 2) * (X - C g) ^ 2 : K[X]).coeff k - P.coeff k) * β i ^ k := by
      rw [← sub_zero ((X ^ (N - 2) * (X - C g) ^ 2 : K[X]).eval (β i)), ← hPβ,
        eval_eq_sum_range' (n := n) (by omega), eval_eq_sum_range' (n := n) (by omega),
        ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun k _ => by ring
    rw [e]
    refine Valuation.map_sum_lt _ one_ne_zero fun k _ => ?_
    rw [map_mul, map_pow]
    have : v ((X ^ (N - 2) * (X - C g) ^ 2 : K[X]).coeff k - P.coeff k) < 1 := by
      rw [← Valuation.map_neg, neg_sub]; exact h k
    calc v ((X ^ (N - 2) * (X - C g) ^ 2 : K[X]).coeff k - P.coeff k) * v (β i) ^ k
        ≤ v ((X ^ (N - 2) * (X - C g) ^ 2 : K[X]).coeff k - P.coeff k) * 1 :=
          mul_le_mul' le_rfl (pow_le_one₀ (by simp) hβi)
      _ < 1 := by rw [mul_one]; exact this
  -- in the residue field
  simp only [eval_mul, eval_pow, eval_X, eval_sub, eval_C, map_mul, map_pow] at hQβ
  by_contra hcon
  push Not at hcon
  have h1 : v (β i) = 1 := le_antisymm hβi hcon.1
  have h2 : v (β i - g) = 1 :=
    le_antisymm (le_trans (Valuation.map_sub _ _ _) (max_le hβi hg)) hcon.2
  rw [h1, h2, one_pow, one_pow, one_mul] at hQβ
  exact lt_irrefl _ hQβ

theorem roots_prod_pow {F : Type*} [Field F] (b : ι → F) (e : ι → ℕ) :
    (∏ i, (X - C (b i)) ^ e i : F[X]).roots = ∑ i, e i • ({b i} : Multiset F) := by
  rw [roots_prod _ _ (prod_monic b e).ne_zero]
  exact Finset.sum_congr rfl fun i _ => by rw [roots_pow, roots_X_sub_C]

/-- **the unit case: exactly one root `≡ g`** -/
theorem roots_cong_unit (β : ι → K) (d : ι → ℕ) {g : K} (hg : v g = 1)
    (h : ∀ k, v ((∏ i, (X - C (β i)) ^ (2 * d i)).coeff k -
      (X ^ (∑ i, 2 * d i - 2) * (X - C g) ^ 2 : K[X]).coeff k) < 1) :
    ∃ i₀, d i₀ = 1 ∧ v (β i₀ - g) < 1 ∧ ∀ i, i ≠ i₀ → 1 ≤ d i → v (β i) < 1 := by
  classical
  obtain ⟨hint, hcong⟩ := roots_cong A β d hg.le h
  set N := ∑ i, 2 * d i
  -- replace the roots of exponent zero by `0`
  set β' : ι → K := fun i => if d i = 0 then 0 else β i
  have hβ' : ∀ i, v (β' i) ≤ 1 := fun i => by
    simp only [β']; split_ifs with hd
    · simp
    · exact (hint i).resolve_right hd
  have hprod : (∏ i, (X - C (β i)) ^ (2 * d i) : K[X]) = ∏ i, (X - C (β' i)) ^ (2 * d i) :=
    Finset.prod_congr rfl fun i _ => by simp only [β']; split_ifs with hd <;> simp [hd]
  set bA : ι → A := fun i => ⟨β' i, (A.valuation_le_one_iff _).1 (hβ' i)⟩
  set gA : A := ⟨g, (A.valuation_le_one_iff g).1 hg.le⟩
  set P' : A[X] := ∏ i, (X - C (bA i)) ^ (2 * d i)
  set Q' : A[X] := X ^ (N - 2) * (X - C gA) ^ 2
  have hP' : P'.map A.subtype = ∏ i, (X - C (β i)) ^ (2 * d i) := by
    rw [hprod]; simp [P', Polynomial.map_prod, Polynomial.map_pow, Polynomial.map_sub, bA]
  have hQ' : Q'.map A.subtype = (X ^ (N - 2) * (X - C g) ^ 2 : K[X]) := by
    simp [Q', Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_sub, gA]
  set res := IsLocalRing.residue A
  have hres : P'.map res = Q'.map res := by
    refine Polynomial.ext fun k => ?_
    rw [Polynomial.coeff_map, Polynomial.coeff_map]
    have hk := h k
    rw [← hP', ← hQ', Polynomial.coeff_map, Polynomial.coeff_map] at hk
    have := (PV.res_eq_iff A (A.valuation_le_one _) (A.valuation_le_one _)).2 hk
    unfold PV.res at this
    exact this
  have hg0 : res gA ≠ 0 := by
    rw [Ne, IsLocalRing.residue_eq_zero_iff]
    intro hm
    have h1 : v g < 1 := (A.valuation_lt_one_iff gA).1 hm
    rw [hg] at h1
    exact lt_irrefl _ h1
  -- count the root `res g`
  have hcount := congrArg (fun p : (IsLocalRing.ResidueField A)[X] => p.roots.count (res gA)) hres
  simp only [P', Q', Polynomial.map_prod, Polynomial.map_pow, Polynomial.map_sub, Polynomial.map_X,
    Polynomial.map_C, Polynomial.map_mul] at hcount
  rw [roots_prod_pow, roots_mul (mul_ne_zero (pow_ne_zero _ X_ne_zero) (pow_ne_zero _ (X_sub_C_ne_zero _))),
    roots_pow, roots_pow, roots_X, roots_X_sub_C, Multiset.count_add, Multiset.count_nsmul,
    Multiset.count_nsmul, Multiset.count_singleton, Multiset.count_singleton, if_neg hg0,
    Multiset.count_sum'] at hcount
  simp only [Multiset.count_nsmul, Multiset.count_singleton, mul_zero, zero_add, mul_one] at hcount
  -- `Σ_{res βᵢ = res g} 2 dᵢ = 2`
  have hsum : ∑ i ∈ Finset.univ.filter (fun i => res gA = res (bA i)), d i = 1 := by
    rw [Finset.sum_filter]
    have : ∑ i, (2 * d i) * (if res gA = res (bA i) then 1 else 0) = 2 := hcount
    have e : ∑ i, (2 * d i) * (if res gA = res (bA i) then 1 else 0) =
        2 * ∑ i, (if res gA = res (bA i) then d i else 0) := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by split_ifs <;> ring
    omega
  obtain ⟨i₀, hi₀, hd₀⟩ := Finset.exists_ne_zero_of_sum_ne_zero (by rw [hsum]; exact one_ne_zero)
  have hle : d i₀ ≤ 1 := hsum ▸ Finset.single_le_sum (fun i _ => Nat.zero_le _) hi₀
  have hd1 : d i₀ = 1 := by omega
  have hres₀ : res gA = res (bA i₀) := (Finset.mem_filter.1 hi₀).2
  have hval₀ : v (β i₀ - g) < 1 := by
    have := (PV.res_eq_iff A (hβ' i₀) hg.le).1 (by unfold PV.res; exact hres₀.symm)
    simpa [β', show d i₀ ≠ 0 by omega] using this
  refine ⟨i₀, hd1, hval₀, fun i hi hdi => ?_⟩
  rcases hcong i hdi with h1 | h1
  · exact h1
  · exfalso
    have hri : res gA = res (bA i) := by
      have := (PV.res_eq_iff A (hβ' i) hg.le).2 (by simpa [β', show d i ≠ 0 by omega] using h1)
      unfold PV.res at this; exact this.symm
    have hmem : i ∈ Finset.univ.filter (fun i => res gA = res (bA i)) := Finset.mem_filter.2 ⟨Finset.mem_univ _, hri⟩
    have h2 : d i₀ + d i ≤ 1 := by
      rw [← hsum, ← Finset.sum_pair (Ne.symm hi)]
      exact Finset.sum_le_sum_of_subset_of_nonneg (by
        intro j hj; simp only [Finset.mem_insert, Finset.mem_singleton] at hj
        rcases hj with rfl | rfl
        · exact hi₀
        · exact hmem) (fun _ _ _ => Nat.zero_le _)
    omega

end S3.G16
