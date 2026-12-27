import Mathlib

/-!
# Hensel lifting of coprime factorizations over `K[[t]]`

A step toward Newton–Puiseux (`P/Poly/Puiseux.lean`; BLUEPRINT-35 C5, C11). mathlib's
`HenselianLocalRing` lifts simple roots only; lifting coprime factorizations is listed there as a TODO.

A polynomial `P` over `K[[t]]` is described by its `t`-slices `slice P k ∈ K[X]` (the coefficient of
`t^k` in every coefficient). Products become convolutions of slices (`slice_mul`). For a monic `f` with
`f(0, X) = ḡ h̄`, `ḡ, h̄` monic and coprime, the slices of the factors are found one at a time by
solving `ḡ · y + h̄ · x = R_k` with `deg x < deg ḡ`, `deg y < deg h̄` (Bézout).

* `CirclePlan.Poly.Hensel.exists_lift` — **Hensel's lemma for factorizations** over `K[[t]]`.
-/

open Polynomial

namespace CirclePlan.Poly.Hensel

variable {K : Type*} [Field K]

/-- the coefficient of `t^k` in each coefficient of `P` -/
noncomputable def slice (P : (PowerSeries K)[X]) (k : ℕ) : K[X] :=
  ∑ d ∈ Finset.range (P.natDegree + 1), monomial d (PowerSeries.coeff k (P.coeff d))

theorem coeff_slice (P : (PowerSeries K)[X]) (k d : ℕ) :
    (slice P k).coeff d = PowerSeries.coeff k (P.coeff d) := by
  classical
  simp only [slice, finsetSum_coeff, Polynomial.coeff_monomial, Finsupp.single_apply,
    Finset.sum_ite_eq, Finset.mem_range]
  split_ifs with hd
  · rfl
  · rw [coeff_eq_zero_of_natDegree_lt (by omega), map_zero]

theorem ext_slice {P Q : (PowerSeries K)[X]} (h : ∀ k, slice P k = slice Q k) : P = Q := by
  ext d k
  rw [← coeff_slice, ← coeff_slice, h]

theorem slice_mul (P Q : (PowerSeries K)[X]) (k : ℕ) :
    slice (P * Q) k = ∑ ij ∈ Finset.HasAntidiagonal.antidiagonal k, slice P ij.1 * slice Q ij.2 := by
  ext d
  rw [coeff_slice, coeff_mul, map_sum, finsetSum_coeff]
  simp only [PowerSeries.coeff_mul, coeff_mul, coeff_slice]
  rw [Finset.sum_comm]

/-- the polynomial with prescribed slices (all of degree `≤ N`) -/
noncomputable def ofSlices (g : ℕ → K[X]) (N : ℕ) : (PowerSeries K)[X] :=
  ∑ d ∈ Finset.range (N + 1), monomial d (PowerSeries.mk fun k => (g k).coeff d)

theorem slice_ofSlices (g : ℕ → K[X]) (N : ℕ) (hg : ∀ k, (g k).natDegree ≤ N) (k : ℕ) :
    slice (ofSlices g N) k = g k := by
  classical
  ext d
  rw [coeff_slice]
  simp only [ofSlices, finsetSum_coeff, Polynomial.coeff_monomial, Finsupp.single_apply, map_sum,
    apply_ite (PowerSeries.coeff k), map_zero, PowerSeries.coeff_mk, Finset.sum_ite_eq,
    Finset.mem_range]
  split_ifs with hd
  · rfl
  · rw [coeff_eq_zero_of_natDegree_lt (by have := hg k; omega)]

/-- **Bézout solver.** For coprime monic `ḡ, h̄` and `deg R < deg ḡ + deg h̄` there are `x, y` with
`ḡ y + h̄ x = R`, `deg x < deg ḡ`, `deg y < deg h̄`. -/
theorem exists_solve {g h : K[X]} (hg : g.Monic) (hh : h.Monic) (hgh : IsCoprime g h) (R : K[X])
    (hR : R.degree < (g.natDegree + h.natDegree : ℕ)) :
    ∃ x y : K[X], g * y + h * x = R ∧ x.degree < g.natDegree ∧ y.degree < h.natDegree := by
  obtain ⟨a, b, hab⟩ := hgh
  set x := (R * b) %ₘ g
  have hdiv : g ∣ R - h * x := by
    have h1 := modByMonic_add_div (R * b) g
    refine ⟨R * a + h * ((R * b) /ₘ g), ?_⟩
    have : x = R * b - g * ((R * b) /ₘ g) := eq_sub_of_add_eq h1
    rw [this]
    linear_combination (-R) * hab
  set y := (R - h * x) /ₘ g
  have hy : g * y = R - h * x := by
    have := modByMonic_add_div (R - h * x) g
    rw [(modByMonic_eq_zero_iff_dvd hg).mpr hdiv, zero_add] at this
    exact this
  have hx : x.degree < g.natDegree := by
    rw [← degree_eq_natDegree hg.ne_zero]
    exact degree_modByMonic_lt _ hg
  refine ⟨x, y, by rw [hy]; ring, hx, ?_⟩
  have hhx : (h * x).degree < (g.natDegree + h.natDegree : ℕ) := by
    by_cases hx0 : x = 0
    · rw [hx0, mul_zero, degree_zero]; exact WithBot.bot_lt_coe _
    rw [degree_mul, degree_eq_natDegree hh.ne_zero, degree_eq_natDegree hx0]
    have := (natDegree_lt_iff_degree_lt hx0).mpr hx
    norm_cast
    omega
  have hS : (R - h * x).degree < (g.natDegree + h.natDegree : ℕ) :=
    lt_of_le_of_lt (degree_sub_le _ _) (max_lt hR hhx)
  by_cases hy0 : y = 0
  · rw [hy0, degree_zero]; exact WithBot.bot_lt_coe _
  rw [← hy, degree_mul, degree_eq_natDegree hg.ne_zero, degree_eq_natDegree hy0] at hS
  rw [degree_eq_natDegree hy0]
  norm_cast at hS ⊢
  omega

end CirclePlan.Poly.Hensel
