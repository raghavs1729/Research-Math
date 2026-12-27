import P.Mono.SimpleFamily
import Mathlib.RingTheory.Nullstellensatz
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import P.S5.IrredAux

/-!
# Mono/SimplePt — a point `(t, v) ∈ Z`, `t ≠ 0`, with `∂_{x_a} f(t^Q, v) ≠ 0`

w2-a89.tex, "Monodromy": "fix `(t,v) ∈ Z` with `d_x f_Q(t,v) ≠ 0`". `f` is irreducible of positive degree in
some `x_a` (else `f` is a polynomial in `z` alone, with a factor `z − c`, against `LaurentPrimitive`), so
`f ∤ z · ∂_a f`; the Nullstellensatz gives a zero of `f` off `z ∂_a f = 0`; `t` is a `Q`-th root of its `z`.
-/

open MvPolynomial

noncomputable section

namespace Circle.Mono

open Circle Circle.S5

variable {m₁ m₂ m₃ : ℕ}

local notation "Rz" => MvPolynomial (ZX m₁ m₂ m₃) ℂ

/-- a zero of the prime `f` off the zero set of a non-multiple `g` -/
theorem exists_zero_not_zero (f g : Rz) (hirr : Irreducible f) (hg : ¬ f ∣ g) :
    ∃ x : ZX m₁ m₂ m₃ → ℂ, eval x f = 0 ∧ eval x g ≠ 0 := by
  by_contra h
  push Not at h
  have hp : (Ideal.span {f}).IsPrime := (Ideal.span_singleton_prime hirr.ne_zero).mpr hirr.prime
  have hmem : g ∈ vanishingIdeal ℂ (zeroLocus ℂ (Ideal.span {f}) : Set (ZX m₁ m₂ m₃ → ℂ)) := by
    rw [mem_vanishingIdeal_iff]
    intro x hx
    rw [mem_zeroLocus_iff] at hx
    have := hx f (Ideal.subset_span rfl)
    exact h x this
  rw [IsPrime.vanishingIdeal_zeroLocus, Ideal.mem_span_singleton] at hmem
  exact hg hmem

/-- `∂_i` lowers the degree in `i` -/
theorem degreeOf_pderiv_lt (i : ZX m₁ m₂ m₃) (p : Rz) (hp : 0 < degreeOf i p) :
    degreeOf i (pderiv i p) < degreeOf i p := by
  rw [degreeOf_lt_iff hp]
  intro m hm
  rw [mem_support_iff, coeff_pderiv] at hm
  have h1 : m + Finsupp.single i 1 ∈ p.support := by
    rw [mem_support_iff]; intro h; exact hm (by rw [h, zero_mul])
  have := monomial_le_degreeOf i h1
  simp at this
  omega

/-- `∂_i p ≠ 0` when `p` has positive degree in `i` (characteristic zero) -/
theorem pderiv_ne_zero (i : ZX m₁ m₂ m₃) (p : Rz) (hp : 0 < degreeOf i p) : pderiv i p ≠ 0 := by
  classical
  have hne : p.support.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]; intro h
    rw [support_eq_empty] at h; rw [h, degreeOf_zero] at hp; exact lt_irrefl 0 hp
  obtain ⟨m, hm, hmax⟩ := Finset.exists_mem_eq_sup p.support hne (fun m => m i)
  rw [← degreeOf_eq_sup] at hmax
  have hle : Finsupp.single i 1 ≤ m := by
    intro j
    by_cases hj : j = i
    · subst hj; simp; omega
    · simp [Finsupp.single_apply, Ne.symm hj]
  intro h0
  have h := coeff_pderiv (i := i) p (m - Finsupp.single i 1)
  rw [h0, MvPolynomial.coeff_zero, Finsupp.coe_zero, Pi.zero_apply, tsub_add_cancel_of_le hle] at h
  rcases mul_eq_zero.mp h.symm with h | h
  · exact (mem_support_iff.mp hm) h
  · set k : ℕ := (m - Finsupp.single i 1 : ZX m₁ m₂ m₃ →₀ ℕ) i
    have h2 : (((k + 1 : ℕ)) : ℂ) = 0 := by push_cast; exact h
    exact Nat.succ_ne_zero _ (Nat.cast_eq_zero.mp h2)

/-- evaluation only sees the variables that occur -/
theorem eval_congr_onlyList (l : Fin 3) (g : Rz)
    (hg : ∀ c ∈ g.support, ∀ b : Idx m₁ m₂ m₃, c (some b) ≠ 0 → listOf b = l)
    (x y : ZX m₁ m₂ m₃ → ℂ) (hn : x none = y none) (hb : ∀ b, listOf b = l → x (some b) = y (some b)) :
    eval x g = eval y g := by
  rw [eval_eq, eval_eq]
  refine Finset.sum_congr rfl fun c hc => ?_
  congr 1
  refine Finset.prod_congr rfl fun o ho => ?_
  cases o with
  | none => rw [hn]
  | some b =>
    have : c (some b) ≠ 0 := Finsupp.mem_support_iff.mp ho
    rw [hb b (hg c hc b this)]

theorem onlyList_pderiv (l : Fin 3) (g : Rz)
    (hg : ∀ c ∈ g.support, ∀ b : Idx m₁ m₂ m₃, c (some b) ≠ 0 → listOf b = l) (i : ZX m₁ m₂ m₃) :
    ∀ c ∈ (pderiv i g).support, ∀ b : Idx m₁ m₂ m₃, c (some b) ≠ 0 → listOf b = l := by
  intro c hc b hb
  rw [mem_support_iff, coeff_pderiv] at hc
  have h1 : c + Finsupp.single i 1 ∈ g.support := by
    rw [mem_support_iff]; intro h; exact hc (by rw [h, zero_mul])
  exact hg _ h1 b (by simp only [Finsupp.add_apply]; omega)

/-- **the point** `(t₀, v)`: `t₀ ≠ 0`, `f(t₀^Q, v) = 0`, `∂_a f(t₀^Q, v) ≠ 0`, `v = 0` off list `l` -/
theorem exists_simple_point (l : Fin 3) (f : Rz) (hon : OnlyList l f) (hLP : LaurentPrimitive f)
    (hirr : Irreducible f) (Q : ℕ) (hQ : 0 < Q) :
    ∃ (t₀ : ℂ) (v : Idx m₁ m₂ m₃ → ℂ) (a : Idx m₁ m₂ m₃), t₀ ≠ 0 ∧ (∀ b, listOf b ≠ l → v b = 0) ∧
      listOf a = l ∧ eval (fun o => Option.elim o (t₀ ^ Q) v) f = 0 ∧
      eval (fun o => Option.elim o (t₀ ^ Q) v) (pderiv (some a) f) ≠ 0 := by
  classical
  -- an arc variable of positive degree
  obtain ⟨a, ha⟩ : ∃ a, 0 < degreeOf (some a) f := by
    by_contra h
    push Not at h
    obtain ⟨c, hc⟩ := exists_linear_factor f (fun a => Nat.le_zero.mp (h a)) hirr.ne_zero hirr.not_isUnit
    by_cases hc0 : c = 0
    · subst hc0; rw [map_zero, sub_zero] at hc; exact hLP.1 hc
    · exact hLP.2 c hc0 hc
  have hla : listOf a = l := by
    obtain ⟨m, hm, hmax⟩ := Finset.exists_mem_eq_sup f.support
      (by rw [Finset.nonempty_iff_ne_empty]; intro h; rw [support_eq_empty] at h
          rw [h, degreeOf_zero] at ha; exact lt_irrefl 0 ha) (fun m => m (some a))
    rw [← degreeOf_eq_sup] at hmax
    exact hon m hm a (by omega)
  have hd := pderiv_ne_zero (some a) f ha
  have hndvd : ¬ f ∣ X none * pderiv (some a) f := by
    intro h
    rcases hirr.prime.dvd_or_dvd h with h1 | h1
    · exact hLP.1 (hirr.dvd_symm (prime_X (R := ℂ)).irreducible h1)
    · obtain ⟨k, hk⟩ := h1
      have hk0 : k ≠ 0 := by rintro rfl; rw [mul_zero] at hk; exact hd hk
      have := degreeOf_mul_eq (n := some a) hirr.ne_zero hk0
      rw [← hk] at this
      have := degreeOf_pderiv_lt (some a) f ha
      omega
  obtain ⟨x, hx0, hx1⟩ := exists_zero_not_zero f _ hirr hndvd
  rw [eval_mul, eval_X] at hx1
  have hxn : x none ≠ 0 := left_ne_zero_of_mul hx1
  have hxa : eval x (pderiv (some a) f) ≠ 0 := right_ne_zero_of_mul hx1
  obtain ⟨t₀, ht₀⟩ := IsAlgClosed.exists_pow_nat_eq (x none) hQ
  have ht0 : t₀ ≠ 0 := by rintro rfl; rw [zero_pow hQ.ne'] at ht₀; exact hxn ht₀.symm
  let v : Idx m₁ m₂ m₃ → ℂ := fun b => if listOf b = l then x (some b) else 0
  have hcongr : ∀ g : Rz, (∀ c ∈ g.support, ∀ b : Idx m₁ m₂ m₃, c (some b) ≠ 0 → listOf b = l) →
      eval (fun o => Option.elim o (t₀ ^ Q) v) g = eval x g := fun g hg =>
    eval_congr_onlyList l g hg _ _ ht₀ fun b hb => by simp [v, hb]
  refine ⟨t₀, v, a, ht0, fun b hb => by simp [v, hb], hla, ?_, ?_⟩
  · rw [hcongr f hon]; exact hx0
  · rw [hcongr _ (onlyList_pderiv l f hon _)]; exact hxa

end Circle.Mono
