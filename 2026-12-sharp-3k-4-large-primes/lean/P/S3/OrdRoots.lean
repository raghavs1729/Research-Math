import Mathlib.RingTheory.Valuation.ValuationSubring
import Mathlib.RingTheory.Polynomial.ScaleRoots
import Mathlib.Algebra.Polynomial.Roots

/-!
# S3/OrdRoots — roots of the characteristic polynomial of the polar section, over a valued field

Pure algebra over a field `K` with a valuation subring `A`. `roots_polar`: if
`P = ∏ᵢ (X − aᵢ)^{2dᵢ}` (all `dᵢ ≥ 1`, `N = deg P ≥ 2`), `s` is in the maximal ideal, `g` is a unit,
`s^{N−k} P_k ≡ [X^{N−2}(X − g)²]_k` and `s² P_k` is integral for every `k ≤ N`, then exactly one `i₀` has
`s aᵢ₀ ≡ g` (so `v(aᵢ₀) = v(s)⁻¹`), with `dᵢ₀ = 1`, and every other `aᵢ` is integral.
Proof: the `s aᵢ` are the roots of `scaleRoots P s`, monic and integral, hence integral; in the residue field
the factorization of `X^{N−2}(X − ḡ)²` counts them; then `s² P = (s X − s aᵢ₀)² · R` with `(s aᵢ₀)²` a unit
gives `R` integral (`coeff_integral_of_mul`), so its roots are integral.
-/

open Polynomial

noncomputable section

namespace S3

namespace PV

variable {K : Type*} [Field K] (A : ValuationSubring K)

local notation "v" => A.valuation

/-- a root of a monic integral polynomial is integral -/
theorem val_root_le {p : K[X]} (hm : p.Monic) (hc : ∀ i, v (p.coeff i) ≤ 1) {x : K}
    (hx : p.eval x = 0) : v x ≤ 1 := by
  by_contra h
  push_neg at h
  set n := p.natDegree
  have hn : n ≠ 0 := by
    intro h0
    rw [eq_one_of_monic_natDegree_zero hm h0, eval_one] at hx; exact one_ne_zero hx
  rw [eval_eq_sum_range, Finset.sum_range_succ, hm.coeff_natDegree, one_mul] at hx
  have hxn : x ^ n = -∑ i ∈ Finset.range n, p.coeff i * x ^ i := by
    rw [eq_neg_iff_add_eq_zero, add_comm]; exact hx
  have h1 : 1 ≤ v x := h.le
  have hle : v (x ^ n) ≤ v x ^ (n - 1) := by
    rw [hxn, Valuation.map_neg]
    refine Valuation.map_sum_le _ fun i hi => ?_
    rw [map_mul, map_pow]
    have hi' : i ≤ n - 1 := by have := Finset.mem_range.1 hi; omega
    calc v (p.coeff i) * v x ^ i ≤ 1 * v x ^ i := mul_le_mul' (hc i) le_rfl
      _ = v x ^ i := one_mul _
      _ ≤ v x ^ (n - 1) := pow_le_pow_right₀ h1 hi'
  rw [map_pow, show n = n - 1 + 1 by omega, pow_succ'] at hle
  have hpos : 0 < v x ^ (n - 1) := pow_pos (lt_trans zero_lt_one h) _
  have : v x ≤ 1 := (mul_le_mul_iff_left₀ hpos).1 (by rwa [one_mul])
  exact absurd h (not_lt.2 this)

/-- division by a polynomial with unit constant term keeps integrality -/
theorem coeff_integral_of_mul {B R : K[X]} (hB0 : v (B.coeff 0) = 1) (hB : ∀ i, v (B.coeff i) ≤ 1)
    (hBR : ∀ k, v ((B * R).coeff k) ≤ 1) : ∀ k, v (R.coeff k) ≤ 1 := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    have e := coeff_mul B R k
    rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => B.coeff i * R.coeff j),
      Finset.sum_range_succ'] at e
    simp only [Nat.sub_zero] at e
    have hrest : v (∑ i ∈ Finset.range k, B.coeff (i + 1) * R.coeff (k - (i + 1))) ≤ 1 := by
      refine Valuation.map_sum_le _ fun i hi => ?_
      rw [map_mul]
      have := ih (k - (i + 1)) (by have := Finset.mem_range.1 hi; omega)
      calc v (B.coeff (i + 1)) * v (R.coeff (k - (i + 1))) ≤ 1 * 1 :=
            mul_le_mul' (hB _) this
        _ = 1 := one_mul 1
    have h0 : B.coeff 0 * R.coeff k = (B * R).coeff k -
        ∑ i ∈ Finset.range k, B.coeff (i + 1) * R.coeff (k - (i + 1)) := by rw [e]; ring
    have : v (B.coeff 0 * R.coeff k) ≤ 1 := by
      rw [h0]; exact le_trans (Valuation.map_sub _ _ _) (max_le (hBR k) hrest)
    rwa [map_mul, hB0, one_mul] at this

/-- the residue of an integral element -/
def res {x : K} (hx : v x ≤ 1) : IsLocalRing.ResidueField A :=
  IsLocalRing.residue A ⟨x, (A.valuation_le_one_iff x).1 hx⟩

theorem res_eq_iff {x y : K} (hx : v x ≤ 1) (hy : v y ≤ 1) : res A hx = res A hy ↔ v (x - y) < 1 := by
  rw [res, res, ← sub_eq_zero, ← map_sub, IsLocalRing.residue_eq_zero_iff,
    ValuationSubring.valuation_lt_one_iff]
  rfl

theorem scaleRoots_prod {ι : Type*} (S : Finset ι) (f : ι → K[X]) (r : K) :
    (∏ i ∈ S, f i).scaleRoots r = ∏ i ∈ S, (f i).scaleRoots r := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [one_scaleRoots]
  | insert i S hi ih => rw [Finset.prod_insert hi, Finset.prod_insert hi, mul_scaleRoots_of_noZeroDivisors, ih]

theorem integral_of_A (p : A[X]) (k : ℕ) : v ((p.map A.subtype).coeff k) ≤ 1 := by
  rw [coeff_map]; exact A.valuation_le_one _

/-- **roots of the characteristic polynomial of the polar section** -/
theorem roots_polar {ι : Type*} [Fintype ι] [DecidableEq ι] (a : ι → K) (d : ι → ℕ) (hd : ∀ i, 1 ≤ d i)
    {s g : K} (hs : v s < 1) (hg : v g = 1) (hN : 2 ≤ ∑ i, 2 * d i)
    (h1 : ∀ k ≤ ∑ i, 2 * d i, v (s ^ (∑ i, 2 * d i - k) * (∏ i, (X - C (a i)) ^ (2 * d i)).coeff k -
        (X ^ (∑ i, 2 * d i - 2) * (X - C g) ^ 2 : K[X]).coeff k) < 1)
    (h2 : ∀ k ≤ ∑ i, 2 * d i, v (s ^ 2 * (∏ i, (X - C (a i)) ^ (2 * d i)).coeff k) ≤ 1) :
    ∃ i₀, d i₀ = 1 ∧ v (s * a i₀ - g) < 1 ∧ ∀ i ≠ i₀, v (a i) ≤ 1 := by
  set N := ∑ i, 2 * d i with hNdef
  set P : K[X] := ∏ i, (X - C (a i)) ^ (2 * d i) with hP
  have hmon : ∀ (b : ι → K) (e : ι → ℕ), (∏ i, (X - C (b i)) ^ e i : K[X]).Monic := fun b e =>
    monic_prod_of_monic _ _ fun i _ => (monic_X_sub_C _).pow _
  have hdeg : ∀ (b : ι → K) (e : ι → ℕ), (∏ i, (X - C (b i)) ^ e i : K[X]).natDegree = ∑ i, e i :=
    fun b e => by
      rw [natDegree_prod_of_monic _ _ (fun i _ => (monic_X_sub_C _).pow _)]
      simp [natDegree_pow, natDegree_X_sub_C]
  have hPm : P.Monic := hmon _ _
  have hPdeg : P.natDegree = N := hdeg _ _
  -- `Q = scaleRoots P s`
  set Q := P.scaleRoots s with hQ
  have hQm : Q.Monic := (monic_scaleRoots_iff s).2 hPm
  have hQdeg : Q.natDegree = N := by rw [hQ, natDegree_scaleRoots, hPdeg]
  have hQc : ∀ k, Q.coeff k = s ^ (N - k) * P.coeff k := fun k => by
    rw [hQ, coeff_scaleRoots, hPdeg, mul_comm]
  have hQprod : Q = ∏ i, (X - C (a i * s)) ^ (2 * d i) := by
    rw [hQ, hP, scaleRoots_prod]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [pow_scaleRoots' _ _ _ (by rw [(monic_X_sub_C _).leadingCoeff, one_pow]; exact one_ne_zero),
      X_sub_C_scaleRoots]
  -- the reference polynomial comes from `A[X]`
  set gA : A := ⟨g, (A.valuation_le_one_iff g).1 hg.le⟩
  have href : (X ^ (N - 2) * (X - C g) ^ 2 : K[X]) =
      (X ^ (N - 2) * (X - C gA) ^ 2 : A[X]).map A.subtype := by
    simp [Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_sub, gA]
  have hrefint : ∀ k, v ((X ^ (N - 2) * (X - C g) ^ 2 : K[X]).coeff k) ≤ 1 := fun k => by
    rw [href]; exact integral_of_A A _ k
  have hrefdeg : (X ^ (N - 2) * (X - C g) ^ 2 : K[X]).natDegree ≤ N := by
    refine (natDegree_mul_le).trans ?_
    rw [natDegree_X_pow, natDegree_pow, natDegree_X_sub_C]; omega
  -- `Q` is integral
  have hQint : ∀ k, v (Q.coeff k) ≤ 1 := by
    intro k
    rcases le_or_gt k N with hk | hk
    · rw [hQc]
      have := h1 k hk
      have e : s ^ (N - k) * P.coeff k = (s ^ (N - k) * P.coeff k -
          (X ^ (N - 2) * (X - C g) ^ 2 : K[X]).coeff k) + (X ^ (N - 2) * (X - C g) ^ 2 : K[X]).coeff k := by
        ring
      rw [e]; exact le_trans (Valuation.map_add _ _ _) (max_le this.le (hrefint k))
    · rw [coeff_eq_zero_of_natDegree_lt (by omega), map_zero]; simp
  -- the `β i = a i * s` are integral
  have hβ : ∀ i, v (a i * s) ≤ 1 := by
    intro i
    refine val_root_le A hQm hQint ?_
    rw [hQprod, eval_prod]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by
      rw [eval_pow, eval_sub, eval_X, eval_C, sub_self, zero_pow (by have := hd i; omega)])
  -- `Q(g) ≡ 0`
  have hQg : v (Q.eval g) < 1 := by
    have hrg : (X ^ (N - 2) * (X - C g) ^ 2 : K[X]).eval g = 0 := by simp
    have e : Q.eval g = ∑ k ∈ Finset.range (N + 1), (Q.coeff k -
        (X ^ (N - 2) * (X - C g) ^ 2 : K[X]).coeff k) * g ^ k := by
      rw [← sub_zero (Q.eval g), ← hrg, eval_eq_sum_range' (n := N + 1) (by omega),
        eval_eq_sum_range' (n := N + 1) (by omega), ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun k _ => by ring
    rw [e]
    refine Valuation.map_sum_lt _ one_ne_zero fun k hk => ?_
    rw [map_mul, map_pow, hg, one_pow, mul_one, hQc]
    exact h1 k (by have := Finset.mem_range.1 hk; omega)
  -- some `β i₀ ≡ g`
  obtain ⟨i₀, hi₀⟩ : ∃ i₀, v (g - a i₀ * s) < 1 := by
    by_contra hcon
    push_neg at hcon
    have h1' : ∀ i, v (g - a i * s) = 1 := fun i =>
      le_antisymm (le_trans (Valuation.map_sub _ _ _) (max_le hg.le (hβ i))) (hcon i)
    rw [hQprod, eval_prod, map_prod] at hQg
    simp only [eval_pow, eval_sub, eval_X, eval_C, map_pow, h1', one_pow, Finset.prod_const_one] at hQg
    exact lt_irrefl _ hQg
  have hβ0 : v (a i₀ * s) = 1 := by
    rw [← hg]; refine Valuation.map_eq_of_sub_lt _ ?_
    rw [← Valuation.map_neg, neg_sub, hg]; exact hi₀
  have hs0 : s ≠ 0 := by rintro rfl; rw [mul_zero, map_zero] at hβ0; exact zero_ne_one hβ0
  -- `R = P / (X − a i₀)²`
  set e : ι → ℕ := fun i => if i = i₀ then 2 * d i - 2 else 2 * d i with he
  set R : K[X] := ∏ i, (X - C (a i)) ^ e i with hR
  have hPR : P = (X - C (a i₀)) ^ 2 * R := by
    rw [hP, hR, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i₀),
      ← Finset.mul_prod_erase _ _ (Finset.mem_univ i₀), ← mul_assoc, ← pow_add]
    congr 1
    · congr 1; simp only [he, if_pos rfl]; have := hd i₀; omega
    · exact Finset.prod_congr rfl fun i hi => by
        simp only [he, if_neg (Finset.ne_of_mem_erase hi)]
  set B : K[X] := C (s ^ 2) * (X - C (a i₀)) ^ 2 with hB
  have hBexp : B = C (s ^ 2) * X ^ 2 - C (2 * s * (a i₀ * s)) * X + C ((a i₀ * s) ^ 2) := by
    rw [hB]; simp only [map_mul, map_pow, map_ofNat]; ring
  have hv2 : v (2 : K) ≤ 1 := by
    rw [show (2 : K) = 1 + 1 by norm_num]
    exact le_trans (Valuation.map_add _ _ _) (by simp)
  have hBc : ∀ k, B.coeff k = (if k = 2 then s ^ 2 else 0) - (if k = 1 then 2 * s * (a i₀ * s) else 0) +
      (if k = 0 then (a i₀ * s) ^ 2 else 0) := fun k => by
    rw [hBexp, coeff_add, coeff_sub, coeff_C_mul, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C]
    split_ifs <;> simp_all
  have hB0 : v (B.coeff 0) = 1 := by
    rw [hBc]; simp [map_pow, hβ0]
  have hBi : ∀ k, v (B.coeff k) ≤ 1 := by
    intro k
    rw [hBc]
    rcases k with _ | _ | _ | k
    · simp [map_pow, hβ0]
    · simp only [show (0 + 1 : ℕ) ≠ 2 by norm_num, show (0 + 1 : ℕ) = 1 by norm_num, if_false, if_true,
        show (1 : ℕ) ≠ 0 by norm_num, add_zero, zero_sub, Valuation.map_neg, map_mul]
      calc v 2 * v s * v (a i₀ * s) ≤ 1 * 1 * 1 := mul_le_mul' (mul_le_mul' hv2 hs.le) (hβ i₀)
        _ = 1 := by simp
    · simp only [show (0 + 1 + 1 : ℕ) = 2 by norm_num, show (2 : ℕ) ≠ 1 by norm_num,
        show (2 : ℕ) ≠ 0 by norm_num, if_false, if_true, sub_zero, add_zero, map_pow]
      calc v s ^ 2 ≤ 1 ^ 2 := pow_le_pow_left₀ (by simp) hs.le 2
        _ = 1 := one_pow 2
    · simp
  have hBR : ∀ k, v ((B * R).coeff k) ≤ 1 := by
    intro k
    have : B * R = C (s ^ 2) * P := by rw [hPR, hB]; ring
    rw [this, coeff_C_mul]
    rcases le_or_gt k N with hk | hk
    · exact h2 k hk
    · rw [coeff_eq_zero_of_natDegree_lt (by omega), mul_zero, map_zero]; simp
  have hRint := coeff_integral_of_mul A hB0 hBi hBR
  have hRroot : ∀ i, v (a i) ≤ 1 ∨ e i = 0 := by
    intro i
    by_cases h0 : e i = 0
    · exact Or.inr h0
    refine Or.inl (val_root_le A (hmon _ _) hRint ?_)
    rw [eval_prod]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by
      rw [eval_pow, eval_sub, eval_X, eval_C, sub_self, zero_pow h0])
  have hsa : ¬ v (a i₀) ≤ 1 := by
    intro h
    have : v (a i₀ * s) < 1 := by
      rw [map_mul]
      calc v (a i₀) * v s ≤ 1 * v s := mul_le_mul' h le_rfl
        _ = v s := one_mul _
        _ < 1 := hs
    rw [hβ0] at this; exact lt_irrefl _ this
  refine ⟨i₀, ?_, ?_, fun i hi => ?_⟩
  · rcases hRroot i₀ with h | h
    · exact absurd h hsa
    · simp only [he, if_pos rfl] at h; have := hd i₀; omega
  · rw [← Valuation.map_neg, neg_sub, mul_comm]; exact hi₀
  · rcases hRroot i with h | h
    · exact h
    · simp only [he, if_neg hi] at h; have := hd i; omega

end PV

end S3
