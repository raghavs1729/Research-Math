import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.RingDivision
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.Algebra.MvPolynomial.Nilpotent
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.RingTheory.MvPolynomial.Basic
import Mathlib.RingTheory.UniqueFactorizationDomain.Defs
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import Mathlib.Algebra.BigOperators.Associated

/-!
# S45/TangentAlg — algebra for B4.7 (b): Cramer kernel vectors, a simple zero of a first-order
relation, factors dividing a product of linear forms

* `cramerVec M a k`: for a square matrix `M`, an index map `a : κ → n` and `k ∉ range a`, the vector
  with `k`-coordinate `det M_aa`, other free coordinates `0`, and `a`-block `−adj(M_aa) M_{a,k}`.
  `det_smul_eq_sum_cramer`: if the rows `a` of `M y` vanish, `det(M_aa) • y = Σ_{k ∉ a} y_k • cramerVec M a k`
  (any commutative ring). `mulVec_cramer`: over a field, if `det M_aa ≠ 0` and `rank M ≤ |κ|`, each
  `cramerVec M a k` lies in `ker M`.
* `eq_zero_of_first_order`: `m ψ' = G ψ` with `m(0) ≠ 0`, `ψ(0) = 0` forces `ψ = 0` (characteristic 0).
* `eq_C_mul_prod_of_dvd`: a nonzero divisor of a power of a product of polynomials of total degree one is,
  up to a constant, a product of powers of them.
-/

open Matrix Polynomial

noncomputable section

namespace Circle

namespace S45

namespace TA

section Cramer

variable {R : Type*} [CommRing R] {n κ : Type*} [Fintype n] [DecidableEq n] [Fintype κ]
  [DecidableEq κ]

open Classical in
/-- the Cramer kernel vector with free coordinate `k` -/
def cramerVec (M : Matrix n n R) (a : κ → n) (k : n) : n → R := fun v =>
  if h : ∃ i, a i = v then
    -((M.submatrix a a).adjugate *ᵥ fun j => M (a j) k) h.choose
  else if v = k then (M.submatrix a a).det else 0

theorem cramerVec_a (M : Matrix n n R) {a : κ → n} (ha : Function.Injective a) (k : n) (i : κ) :
    cramerVec M a k (a i) = -((M.submatrix a a).adjugate *ᵥ fun j => M (a j) k) i := by
  have h : ∃ j, a j = a i := ⟨i, rfl⟩
  rw [cramerVec, dif_pos h, ha h.choose_spec]

theorem cramerVec_free (M : Matrix n n R) (a : κ → n) (k v : n) (hv : v ∉ Set.range a) :
    cramerVec M a k v = if v = k then (M.submatrix a a).det else 0 := by
  rw [cramerVec, dif_neg (by rintro ⟨i, rfl⟩; exact hv ⟨i, rfl⟩)]

open Classical in
/-- the free indices -/
def freeIdx (a : κ → n) : Finset n := Finset.univ.filter fun v => v ∉ Set.range a

/-- **Cramer**: a vector whose `a`-rows of `M y` vanish is a combination of the Cramer vectors -/
theorem det_smul_eq_sum_cramer (M : Matrix n n R) {a : κ → n} (ha : Function.Injective a)
    (y : n → R) (hy : ∀ i, (M *ᵥ y) (a i) = 0) :
    (M.submatrix a a).det • y = ∑ k ∈ freeIdx a, y k • cramerVec M a k := by
  classical
  set A := M.submatrix a a
  -- the block equation
  have hsplit : ∀ i, (A *ᵥ (y ∘ a)) i = -∑ k ∈ freeIdx a, y k * M (a i) k := by
    intro i
    have h0 := hy i
    simp only [mulVec, dotProduct] at h0 ⊢
    have hs : ∑ v, M (a i) v * y v =
        ∑ j, A i j * (y ∘ a) j + ∑ k ∈ freeIdx a, y k * M (a i) k := by
      have hu : (Finset.univ : Finset n) = Finset.univ.image a ∪ freeIdx a := by
        ext v; simpa [freeIdx] using (em (∃ i, a i = v)).imp_right not_exists.1
      have hd : Disjoint (Finset.univ.image a) (freeIdx a) := by
        rw [Finset.disjoint_left]; intro v hv hv'
        simp only [freeIdx, Finset.mem_filter] at hv'
        obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hv
        exact hv'.2 ⟨i, rfl⟩
      rw [hu, Finset.sum_union hd, Finset.sum_image (fun i _ j _ h => ha h)]
      congr 1
      exact Finset.sum_congr rfl fun k _ => mul_comm _ _
    rw [hs] at h0
    simp only [A, submatrix_apply, Function.comp_apply] at h0 ⊢
    linear_combination h0
  have hblock : A.det • (y ∘ a) = -∑ k ∈ freeIdx a, y k • (A.adjugate *ᵥ fun j => M (a j) k) := by
    have h1 : A.adjugate *ᵥ (A *ᵥ (y ∘ a)) = A.det • (y ∘ a) := by
      rw [mulVec_mulVec, adjugate_mul, smul_mulVec, one_mulVec]
    rw [← h1]
    have h2 : A *ᵥ (y ∘ a) = -∑ k ∈ freeIdx a, y k • fun j => M (a j) k := by
      funext i; rw [hsplit i]; simp [Finset.sum_apply]
    rw [h2, mulVec_neg, mulVec_sum]
    simp only [mulVec_smul]
  funext v
  simp only [Pi.smul_apply, smul_eq_mul, Finset.sum_apply]
  by_cases hv : v ∈ Set.range a
  · obtain ⟨i, rfl⟩ := hv
    have := congrFun hblock i
    simp only [Pi.smul_apply, Function.comp_apply, smul_eq_mul, Pi.neg_apply, Finset.sum_apply]
      at this
    rw [this, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [cramerVec_a M ha]; ring
  · have hvf : v ∈ freeIdx a := by simp only [freeIdx, Finset.mem_filter, Finset.mem_univ, true_and]; exact hv
    simp only [cramerVec_free M a _ v hv, mul_ite, mul_zero]
    rw [Finset.sum_ite_eq (freeIdx a) v, if_pos hvf, mul_comm]

/-- the `a`-rows of `M · cramerVec` vanish -/
theorem mulVec_cramer_a (M : Matrix n n R) {a : κ → n} (ha : Function.Injective a) {k : n}
    (hk : k ∉ Set.range a) (i : κ) : (M *ᵥ cramerVec M a k) (a i) = 0 := by
  classical
  set A := M.submatrix a a
  have hu : (Finset.univ : Finset n) = Finset.univ.image a ∪ freeIdx a := by
    ext v; simpa [freeIdx] using (em (∃ i, a i = v)).imp_right not_exists.1
  have hd : Disjoint (Finset.univ.image a) (freeIdx a) := by
    rw [Finset.disjoint_left]; intro v hv hv'
    simp only [freeIdx, Finset.mem_filter] at hv'
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hv
    exact hv'.2 ⟨i, rfl⟩
  have hkf : k ∈ freeIdx a := by
    simp only [freeIdx, Finset.mem_filter, Finset.mem_univ, true_and]; exact hk
  simp only [mulVec, dotProduct]
  rw [hu, Finset.sum_union hd, Finset.sum_image (fun i _ j _ h => ha h)]
  simp only [cramerVec_a M ha]
  have h2 : ∑ v ∈ freeIdx a, M (a i) v * cramerVec M a k v = M (a i) k * A.det := by
    rw [Finset.sum_eq_single_of_mem k hkf]
    · rw [cramerVec_free M a k k hk, if_pos rfl]
    · intro v hv hvk
      have hv' : v ∉ Set.range a := by simpa [freeIdx] using hv
      rw [cramerVec_free M a k v hv', if_neg hvk, mul_zero]
  rw [h2]
  have h3 : ∑ j, M (a i) (a j) * -((A.adjugate *ᵥ fun j => M (a j) k) j) =
      -(A *ᵥ (A.adjugate *ᵥ fun j => M (a j) k)) i := by
    simp only [mulVec, dotProduct, A, submatrix_apply, mul_neg, Finset.sum_neg_distrib]
  rw [h3, mulVec_mulVec, mul_adjugate, smul_mulVec, one_mulVec]
  simp [A, mul_comm]

end Cramer

section CramerField

variable {K : Type*} [Field K] {n κ : Type*} [Fintype n] [DecidableEq n] [Fintype κ] [DecidableEq κ]

/-- over a field, if `M_aa` is invertible and `rank M ≤ |κ|`, every row of `M` is a combination of
the rows `a` -/
theorem row_mem_span (M : Matrix n n K) {a : κ → n} (hdet : (M.submatrix a a).det ≠ 0)
    (hrk : M.rank ≤ Fintype.card κ) (v : n) :
    M v ∈ Submodule.span K (Set.range fun i => M (a i)) := by
  have hli : LinearIndependent K fun i => M (a i) := by
    rw [Fintype.linearIndependent_iff]
    intro c hc i
    have h1 : vecMul c (M.submatrix a a) = 0 := by
      funext j
      have := congrFun hc (a j)
      simpa [vecMul, dotProduct, Finset.sum_apply, mul_comm] using this
    by_contra hci
    exact hdet (Matrix.exists_vecMul_eq_zero_iff.1 ⟨c, fun h0 => hci (by rw [h0]; rfl), h1⟩)
  have hle : Submodule.span K (Set.range fun i => M (a i)) ≤ Submodule.span K (Set.range M) :=
    Submodule.span_mono (by rintro _ ⟨i, rfl⟩; exact ⟨a i, rfl⟩)
  have heq : Submodule.span K (Set.range fun i => M (a i)) = Submodule.span K (Set.range M) := by
    apply Submodule.eq_of_le_of_finrank_le hle
    rw [show Set.range M = Set.range M.row from rfl, Matrix.finrank_span_range_row,
      finrank_span_eq_card hli]
    exact hrk
  rw [heq]; exact Submodule.subset_span ⟨v, rfl⟩

/-- the Cramer vectors are kernel vectors -/
theorem mulVec_cramer (M : Matrix n n K) {a : κ → n} (ha : Function.Injective a)
    (hdet : (M.submatrix a a).det ≠ 0) (hrk : M.rank ≤ Fintype.card κ) {k : n}
    (hk : k ∉ Set.range a) : M *ᵥ cramerVec M a k = 0 := by
  funext v
  obtain ⟨c, hc⟩ := (Finsupp.mem_span_range_iff_exists_finsupp).1 (row_mem_span M hdet hrk v)
  have : (M *ᵥ cramerVec M a k) v = M v ⬝ᵥ cramerVec M a k := rfl
  rw [this, ← hc, Pi.zero_apply]
  rw [Finsupp.sum, sum_dotProduct]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [smul_dotProduct]
  have := mulVec_cramer_a M ha hk i
  rw [show (M *ᵥ cramerVec M a k) (a i) = M (a i) ⬝ᵥ cramerVec M a k from rfl] at this
  rw [this, smul_zero]

end CramerField

section FirstOrder

variable {K : Type*} [Field K] [CharZero K]

/-- a nonzero polynomial cannot vanish at `0` and satisfy `m ψ' = G ψ` with `m(0) ≠ 0` -/
theorem eq_zero_of_first_order {m ψ G : K[X]} (hm : m.eval 0 ≠ 0) (hψ : ψ.eval 0 = 0)
    (h : m * derivative ψ = G * ψ) : ψ = 0 := by
  by_contra hne
  obtain ⟨q, hq, hnd⟩ := Polynomial.exists_eq_pow_rootMultiplicity_mul_and_not_dvd ψ hne 0
  set k := ψ.rootMultiplicity 0
  have hk : 0 < k := (Polynomial.rootMultiplicity_pos hne).2 (by simpa [IsRoot] using hψ)
  obtain ⟨j, hj⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  rw [map_zero, sub_zero] at hq hnd
  have hq0 : q.eval 0 ≠ 0 := by
    intro h0; apply hnd; rw [Polynomial.X_dvd_iff, Polynomial.coeff_zero_eq_eval_zero]; exact h0
  rw [hq, hj] at h
  have hd : derivative (X ^ (j + 1) * q) = X ^ j * (C ((j : K) + 1) * q + X * derivative q) := by
    rw [derivative_mul, derivative_X_pow, Nat.add_sub_cancel]
    simp only [Nat.cast_add, Nat.cast_one, map_add, map_natCast, C_1, pow_succ]
    ring
  rw [hd] at h
  have h2 : X ^ j * (m * (C ((j : K) + 1) * q + X * derivative q)) = X ^ j * (G * X * q) := by
    rw [← mul_assoc, mul_comm (X ^ j) m, mul_assoc, h]; ring
  have h3 := mul_left_cancel₀ (pow_ne_zero j X_ne_zero) h2
  have h4 := congrArg (Polynomial.eval 0) h3
  simp only [eval_mul, eval_add, eval_C, eval_X, zero_mul, add_zero, mul_zero] at h4
  have hj1 : ((j : K) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero j
  exact mul_ne_zero hm (mul_ne_zero hj1 hq0) h4

end FirstOrder

section Factor

variable {σ K : Type*} [Field K] {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem prod_pow_add_single (L : ι → MvPolynomial σ K) (n : ι → ℕ) (s : ι) :
    ∏ i, L i ^ (n + Pi.single s (1 : ℕ) : ι → ℕ) i = (∏ i, L i ^ n i) * L s := by
  simp only [Pi.add_apply, pow_add, Finset.prod_mul_distrib]
  congr 1
  rw [Finset.prod_eq_single s (fun i _ his => by rw [Pi.single_eq_of_ne his, pow_zero])
    (by simp)]
  simp

/-- a divisor of a power of a product of total-degree-one polynomials -/
theorem eq_C_mul_prod_of_dvd (L : ι → MvPolynomial σ K) (hL : ∀ s, (L s).totalDegree = 1) (N : ℕ)
    (Φ : MvPolynomial σ K) (hΦ : Φ ∣ (∏ s, L s) ^ N) :
    ∃ (c : K) (n : ι → ℕ), Φ = MvPolynomial.C c * ∏ s, L s ^ n s := by
  classical
  have hL0 : ∀ s, L s ≠ 0 := fun s h0 => by have := hL s; rw [h0] at this; simp at this
  have hP0 : (∏ s, L s) ^ N ≠ 0 := pow_ne_zero _ (Finset.prod_ne_zero_iff.2 fun s _ => hL0 s)
  revert hΦ
  induction Φ using UniqueFactorizationMonoid.induction_on_prime with
  | h₁ => intro h; exact absurd (zero_dvd_iff.1 h) hP0
  | h₂ u hu =>
    intro _
    obtain ⟨c, -, rfl⟩ := (MvPolynomial.isUnit_iff_eq_C_of_isReduced).1 hu
    exact ⟨c, 0, by simp⟩
  | h₃ a p ha hp ih =>
    intro h
    obtain ⟨c, n, rfl⟩ := ih (dvd_trans (dvd_mul_left _ _) h)
    have hpd : p ∣ ∏ s, L s := hp.dvd_of_dvd_pow (dvd_trans (dvd_mul_right _ _) h)
    obtain ⟨s, -, hs⟩ := (Prime.dvd_finsetProd_iff hp _).1 hpd
    obtain ⟨q, hq⟩ := hs
    have hp0 : p ≠ 0 := hp.ne_zero
    have hq0 : q ≠ 0 := by rintro rfl; rw [mul_zero] at hq; exact hL0 s hq
    have hdeg := MvPolynomial.totalDegree_mul_of_isDomain hp0 hq0
    rw [← hq, hL s] at hdeg
    have hpdeg : p.totalDegree ≠ 0 := by
      intro h0
      rw [MvPolynomial.totalDegree_eq_zero_iff_eq_C] at h0
      apply hp.not_unit
      rw [h0]
      exact (isUnit_iff_ne_zero.2 fun h1 => hp0 (by rw [h0, h1, map_zero])).map MvPolynomial.C
    have hqdeg : q.totalDegree = 0 := by omega
    rw [MvPolynomial.totalDegree_eq_zero_iff_eq_C] at hqdeg
    set d := q.coeff 0
    have hd : d ≠ 0 := fun h0 => hq0 (by rw [hqdeg, h0, map_zero])
    refine ⟨d⁻¹ * c, n + Pi.single s (1 : ℕ), ?_⟩
    rw [prod_pow_add_single]
    have hp' : p = MvPolynomial.C d⁻¹ * L s := by
      rw [hq, hqdeg, mul_comm p, ← mul_assoc, ← map_mul, inv_mul_cancel₀ hd, map_one, one_mul]
    rw [hp', map_mul]; ring

end Factor

end TA

end S45

end Circle
