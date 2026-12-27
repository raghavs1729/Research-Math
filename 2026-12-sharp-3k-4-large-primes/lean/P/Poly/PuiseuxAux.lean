import Mathlib

/-!
# Newton–Puiseux, auxiliary lemmas

* `coeff_taylor_pred` — the Tschirnhaus shift: for monic `f` of degree `n ≥ 1`, the coefficient of
  `X^{n−1}` of `f(X + r)` is `a_{n−1} + n r`;
* `exists_coprime_factor` — over an algebraically closed field of characteristic zero, a monic `P`
  of degree `n` with zero coefficient of `X^{n−1}` and some other nonzero lower coefficient splits as
  `P = g h` with `g, h` monic, coprime, `1 ≤ deg g < n`;
* `isRoot_map_of_comp_eq`, `isRoot_map_of_taylor` — transport of roots through rescaling and shifts.
-/

open Polynomial

namespace CirclePlan.Poly.Puiseux

theorem coeff_taylor_pred {R : Type*} [CommRing R] {f : R[X]} (hf : f.Monic) {n : ℕ}
    (hn : f.natDegree = n) (hn1 : 1 ≤ n) (r : R) :
    (taylor r f).coeff (n - 1) = f.coeff (n - 1) + n * r := by
  rw [taylor_coeff]
  have h : hasseDeriv (n - 1) f = C (f.coeff (n - 1)) + C (n : R) * X := by
    ext j
    rw [hasseDeriv_coeff, coeff_add, coeff_C, coeff_C_mul, coeff_X]
    rcases j with _ | _ | j
    · simp
    · have hc : f.coeff n = 1 := hn ▸ hf.coeff_natDegree
      rw [show 0 + 1 + (n - 1) = n by omega, hc, Nat.choose_symm hn1, Nat.choose_one_right]
      simp
    · rw [coeff_eq_zero_of_natDegree_lt (by omega), mul_zero]
      simp
  rw [h]
  simp

/-- over an algebraically closed field of characteristic zero, a split into coprime factors -/
theorem exists_coprime_factor {K : Type*} [Field K] [IsAlgClosed K] [CharZero K] {P : K[X]}
    (hP : P.Monic) {n : ℕ} (hn : P.natDegree = n) (hpred : P.coeff (n - 1) = 0) {i₀ : ℕ}
    (hi₀ : i₀ < n) (hci₀ : P.coeff i₀ ≠ 0) :
    ∃ g h : K[X], g.Monic ∧ h.Monic ∧ IsCoprime g h ∧ P = g * h ∧ 1 ≤ g.natDegree ∧
      g.natDegree < n := by
  have hdeg : P.degree ≠ 0 := by
    rw [degree_eq_natDegree hP.ne_zero, hn]; exact_mod_cast (by omega : n ≠ 0)
  obtain ⟨c, hc⟩ := IsAlgClosed.exists_root P hdeg
  obtain ⟨q, hPq, hnd⟩ := exists_eq_pow_rootMultiplicity_mul_and_not_dvd P hP.ne_zero c
  set m := rootMultiplicity c P
  have hmon : ((X - C c) ^ m).Monic := (monic_X_sub_C c).pow m
  have hq : q.Monic := hmon.of_mul_monic_left (hPq ▸ hP)
  have hm1 : 1 ≤ m := (rootMultiplicity_pos hP.ne_zero).mpr hc
  have hdegs : n = m + q.natDegree := by
    rw [← hn, hPq, hmon.natDegree_mul hq, natDegree_pow, natDegree_X_sub_C, mul_one]
  have hmn : m < n := by
    by_contra hge
    have hq0 : q.natDegree = 0 := by omega
    have hq1 : q = 1 := by
      rw [eq_C_of_natDegree_eq_zero hq0, ← hq0, hq.coeff_natDegree, C_1]
    have hPc : P = (X + C (-c)) ^ n := by
      rw [hPq, hq1, mul_one, C_neg, ← sub_eq_add_neg, show m = n by omega]
    have h1 := hpred
    rw [hPc, coeff_X_add_C_pow, show n - (n - 1) = 1 by omega, pow_one,
      Nat.choose_symm (by omega : 1 ≤ n), Nat.choose_one_right] at h1
    have hc0 : c = 0 := by
      rcases mul_eq_zero.mp h1 with h | h
      · exact neg_eq_zero.mp h
      · exact absurd h (by exact_mod_cast (by omega : n ≠ 0))
    apply hci₀
    rw [hPc, hc0, neg_zero, C_0, add_zero, coeff_X_pow, if_neg (by omega)]
  refine ⟨(X - C c) ^ m, q, hmon, hq, ?_, hPq, ?_, ?_⟩
  · exact IsCoprime.pow_left ((irreducible_X_sub_C c).coprime_iff_not_dvd.mpr hnd)
  · rw [natDegree_pow, natDegree_X_sub_C, mul_one]; exact hm1
  · rw [natDegree_pow, natDegree_X_sub_C, mul_one]; exact hmn

/-- roots through a rescaling identity `P(a X) = b Q(X)` -/
theorem isRoot_map_of_comp_eq {R S : Type*} [CommRing R] [CommRing S] {P Q : R[X]} {a b : R}
    (hPQ : P.comp (C a * X) = C b * Q) (φ : R →+* S) {z : S} (hz : (Q.map φ).IsRoot z) :
    (P.map φ).IsRoot (φ a * z) := by
  have h := congrArg (fun T => (T.map φ).eval z) hPQ
  simp only [Polynomial.map_comp, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_X,
    eval_comp, eval_mul, eval_C, eval_X] at h
  rw [IsRoot, h, hz.eq_zero, mul_zero]

/-- roots through a Tschirnhaus shift -/
theorem isRoot_map_of_taylor {R S : Type*} [CommRing R] [CommRing S] (P : R[X]) (r : R)
    (φ : R →+* S) {z : S} (hz : ((taylor r P).map φ).IsRoot z) : (P.map φ).IsRoot (z + φ r) := by
  rw [taylor_apply, Polynomial.map_comp] at hz
  simpa [IsRoot, eval_comp] using hz

end CirclePlan.Poly.Puiseux
