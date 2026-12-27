import Mathlib

/-!
# S3/Graph16Spec — specialization of algebraic relations at a compatible point

`K` a field over `ℂ`, `e : σ → K` generators, `p : σ → ℂ` a point satisfying every polynomial relation of `e`
(`Compat e p`; for the eigenform coefficients this is `BranchVal`). `SpecAt e p x v`: `x = N(e)/D(e)` with
`D(p) ≠ 0` and `v = N(p)/D(p)`. The value is unique (`SpecAt.unique`), and `SpecAt` is closed under the ring
operations, finite sums and products, inverses of elements with nonzero value, and determinants
(`SpecAt.det`). So identities in `K` between elements regular at `p` give identities between their values.
-/

open MvPolynomial

noncomputable section

namespace S3.G16

variable {K : Type*} [Field K] [Algebra ℂ K] {σ : Type*} (e : σ → K) (p : σ → ℂ)

/-- `p` satisfies all polynomial relations of `e` -/
def Compat : Prop := ∀ P : MvPolynomial σ ℂ, aeval e P = 0 → eval p P = 0

/-- `x` is regular at `p` with value `v` -/
def SpecAt (x : K) (v : ℂ) : Prop :=
  ∃ N D : MvPolynomial σ ℂ, eval p D ≠ 0 ∧ x * aeval e D = aeval e N ∧ eval p N = v * eval p D

variable {e p}

theorem SpecAt.unique (hc : Compat e p) {x : K} {v v' : ℂ} (h : SpecAt e p x v) (h' : SpecAt e p x v') :
    v = v' := by
  obtain ⟨N, D, hD, h1, h2⟩ := h
  obtain ⟨N', D', hD', h1', h2'⟩ := h'
  have : aeval e (N * D' - N' * D) = 0 := by
    rw [map_sub, map_mul, map_mul, ← h1, ← h1']; ring
  have h3 := hc _ this
  rw [map_sub, map_mul, map_mul, h2, h2'] at h3
  have : (v - v') * (eval p D * eval p D') = 0 := by linear_combination h3
  exact sub_eq_zero.1 ((mul_eq_zero.1 this).resolve_right (mul_ne_zero hD hD'))

theorem SpecAt.of_poly (P : MvPolynomial σ ℂ) : SpecAt e p (aeval e P) (eval p P) :=
  ⟨P, 1, by simp, by simp, by simp⟩

theorem SpecAt.gen (i : σ) : SpecAt e p (e i) (p i) := by
  simpa using SpecAt.of_poly (e := e) (p := p) (X i)

theorem SpecAt.const (c : ℂ) : SpecAt e p (algebraMap ℂ K c) c := by
  simpa using SpecAt.of_poly (e := e) (p := p) (C c)

theorem SpecAt.zero : SpecAt e p (0 : K) 0 := by simpa using SpecAt.const (e := e) (p := p) 0

theorem SpecAt.one : SpecAt e p (1 : K) 1 := by simpa using SpecAt.const (e := e) (p := p) 1

theorem SpecAt.add {x y : K} {v w : ℂ} (h : SpecAt e p x v) (h' : SpecAt e p y w) : SpecAt e p (x + y) (v + w) := by
  obtain ⟨N, D, hD, h1, h2⟩ := h
  obtain ⟨N', D', hD', h1', h2'⟩ := h'
  refine ⟨N * D' + N' * D, D * D', by rw [map_mul]; exact mul_ne_zero hD hD', ?_, ?_⟩
  · rw [map_add, map_mul, map_mul, map_mul, ← h1, ← h1']; ring
  · rw [map_add, map_mul, map_mul, map_mul, h2, h2']; ring

theorem SpecAt.mul {x y : K} {v w : ℂ} (h : SpecAt e p x v) (h' : SpecAt e p y w) : SpecAt e p (x * y) (v * w) := by
  obtain ⟨N, D, hD, h1, h2⟩ := h
  obtain ⟨N', D', hD', h1', h2'⟩ := h'
  refine ⟨N * N', D * D', by rw [map_mul]; exact mul_ne_zero hD hD', ?_, ?_⟩
  · rw [map_mul, map_mul, ← h1, ← h1']; ring
  · rw [map_mul, map_mul, h2, h2']; ring

theorem SpecAt.neg {x : K} {v : ℂ} (h : SpecAt e p x v) : SpecAt e p (-x) (-v) := by
  have := (SpecAt.const (e := e) (p := p) (-1)).mul h
  simpa using this

theorem SpecAt.sub {x y : K} {v w : ℂ} (h : SpecAt e p x v) (h' : SpecAt e p y w) : SpecAt e p (x - y) (v - w) := by
  simpa [sub_eq_add_neg] using h.add h'.neg

theorem SpecAt.smul (c : ℂ) {x : K} {v : ℂ} (h : SpecAt e p x v) : SpecAt e p (c • x) (c * v) := by
  rw [Algebra.smul_def]; exact (SpecAt.const c).mul h

theorem SpecAt.pow {x : K} {v : ℂ} (h : SpecAt e p x v) (n : ℕ) : SpecAt e p (x ^ n) (v ^ n) := by
  induction n with
  | zero => simpa using SpecAt.one
  | succ n ih => rw [pow_succ, pow_succ]; exact ih.mul h

theorem SpecAt.inv (hc : Compat e p) {x : K} {v : ℂ} (h : SpecAt e p x v) (hv : v ≠ 0) :
    SpecAt e p x⁻¹ v⁻¹ := by
  obtain ⟨N, D, hD, h1, h2⟩ := h
  have hN : eval p N ≠ 0 := by rw [h2]; exact mul_ne_zero hv hD
  have hx : x ≠ 0 := by
    rintro rfl
    rw [zero_mul] at h1
    exact hN (hc N h1.symm)
  refine ⟨D, N, hN, ?_, ?_⟩
  · rw [← h1]; field_simp
  · rw [h2]; field_simp

theorem SpecAt.zpow (hc : Compat e p) {x : K} {v : ℂ} (h : SpecAt e p x v) (hv : v ≠ 0) (n : ℤ) :
    SpecAt e p (x ^ n) (v ^ n) := by
  rcases Int.eq_nat_or_neg n with ⟨k, rfl | rfl⟩
  · simpa using h.pow k
  · simpa using (h.pow k).inv hc (pow_ne_zero _ hv)

theorem SpecAt.sum {ι : Type*} (s : Finset ι) {x : ι → K} {v : ι → ℂ} (h : ∀ i ∈ s, SpecAt e p (x i) (v i)) :
    SpecAt e p (∑ i ∈ s, x i) (∑ i ∈ s, v i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using SpecAt.zero
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self a s)).add (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

theorem SpecAt.prod {ι : Type*} (s : Finset ι) {x : ι → K} {v : ι → ℂ} (h : ∀ i ∈ s, SpecAt e p (x i) (v i)) :
    SpecAt e p (∏ i ∈ s, x i) (∏ i ∈ s, v i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using SpecAt.one
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    exact (h a (Finset.mem_insert_self a s)).mul (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

theorem SpecAt.det {n : Type*} [Fintype n] [DecidableEq n] {M : Matrix n n K} {Mv : Matrix n n ℂ}
    (h : ∀ a b, SpecAt e p (M a b) (Mv a b)) : SpecAt e p M.det Mv.det := by
  rw [Matrix.det_apply, Matrix.det_apply]
  refine SpecAt.sum _ fun σ' _ => ?_
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ') with hs | hs <;> rw [hs]
  · simpa using SpecAt.prod _ fun i _ => h (σ' i) i
  · have := (SpecAt.prod (e := e) (p := p) Finset.univ fun i _ => h (σ' i) i).neg
    simpa [Units.neg_smul] using this

end S3.G16
