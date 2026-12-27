import P.Claim4.FourierFacts
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.LinearAlgebra.Lagrange

/-!
# S3/LaurentRoots — Laurent polynomials with short support vanishing at the roots of unity

Tools for B3.13 (w2-a6.tex, Lemma `lem:w2-inker`: "This interval has length `< Q`, so `Φ`, vanishing at all `Q`th
roots of unity, is zero") and for Lemma `lem:w2-inputs`(a) (leading coefficient of a Lagrange interpolation).

* `SuppIn F lo hi`: the exponents of `F ∈ R[T;T⁻¹]` lie in `[lo, hi]`; stable under sums, products, monomials.
* `eq_zero_of_ev`: over a `ℂ`-algebra `R`, if `F` has exponents in an interval of length `< Q` and vanishes at
  `ζ^n` for `n < Q` (`ζ = e^{2πi/Q}`), then `F = 0` (discrete Fourier inversion).
* `lagrange_sum_zero`: `Σ_i v_i^k / ∏_{j ≠ i} (v_i − v_j) = 0` for distinct nodes and `k + 1 < #nodes`.
-/

open LaurentPolynomial Finset

noncomputable section

namespace S3

namespace LR

variable {R : Type*} [CommRing R]

/-- the exponents of `F` lie in `[lo, hi]` -/
def SuppIn (F : R[T;T⁻¹]) (lo hi : ℤ) : Prop := ∀ e ∈ F.coeff.support, lo ≤ e ∧ e ≤ hi

theorem SuppIn.zero (lo hi : ℤ) : SuppIn (0 : R[T;T⁻¹]) lo hi := by
  intro e he; simp at he

theorem SuppIn.mono {F : R[T;T⁻¹]} {lo hi lo' hi' : ℤ} (h : SuppIn F lo hi) (h1 : lo' ≤ lo) (h2 : hi ≤ hi') :
    SuppIn F lo' hi' :=
  fun e he => ⟨h1.trans (h e he).1, (h e he).2.trans h2⟩

theorem SuppIn.add {F G : R[T;T⁻¹]} {lo hi : ℤ} (hF : SuppIn F lo hi) (hG : SuppIn G lo hi) :
    SuppIn (F + G) lo hi := by
  classical
  intro e he
  rw [AddMonoidAlgebra.coeff_add] at he
  rcases Finset.mem_union.1 (Finsupp.support_add he) with h | h
  exacts [hF e h, hG e h]

theorem SuppIn.neg {F : R[T;T⁻¹]} {lo hi : ℤ} (hF : SuppIn F lo hi) : SuppIn (-F) lo hi := by
  intro e he
  apply hF e
  rw [Finsupp.mem_support_iff] at he ⊢
  intro h0; apply he
  rw [show (-F).coeff = -F.coeff from rfl, Finsupp.neg_apply, h0, neg_zero]

theorem SuppIn.sum {ι : Type*} (s : Finset ι) (f : ι → R[T;T⁻¹]) {lo hi : ℤ}
    (h : ∀ i ∈ s, SuppIn (f i) lo hi) : SuppIn (∑ i ∈ s, f i) lo hi := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using SuppIn.zero (R := R) lo hi
  | insert a s ha ih =>
    rw [sum_insert ha]
    exact (h a (mem_insert_self _ _)).add (ih fun i hi => h i (mem_insert_of_mem hi))

theorem SuppIn.C_mul_T (r : R) (n : ℤ) : SuppIn (C r * T n) n n := by
  classical
  intro e he
  rw [← single_eq_C_mul_T, AddMonoidAlgebra.coeff_single] at he
  have := Finsupp.support_single_subset he
  simp only [Finset.mem_singleton] at this
  omega

theorem SuppIn.T (n : ℤ) : SuppIn (T n : R[T;T⁻¹]) n n := by
  simpa using SuppIn.C_mul_T (1 : R) n

theorem SuppIn.C (r : R) : SuppIn (C r : R[T;T⁻¹]) 0 0 := by
  simpa using SuppIn.C_mul_T r 0

theorem SuppIn.mul {F G : R[T;T⁻¹]} {a b c d : ℤ} (hF : SuppIn F a b) (hG : SuppIn G c d) :
    SuppIn (F * G) (a + c) (b + d) := by
  classical
  intro e he
  rw [Finsupp.mem_support_iff, AddMonoidAlgebra.coeff_mul] at he
  by_contra hne
  apply he
  simp only [Finsupp.sum]
  refine Finset.sum_eq_zero fun m₁ h₁ => Finset.sum_eq_zero fun m₂ h₂ => ?_
  rw [if_neg]
  have := hF m₁ h₁
  have := hG m₂ h₂
  omega

/-! ## evaluation at the roots of unity -/

variable [Algebra ℂ R] {Q : ℕ} [NeZero Q]

variable (Q) in
/-- the unit `ζ^n` of `R` -/
def zu (n : ℕ) : Rˣ :=
  Units.map (algebraMap ℂ R).toMonoidHom (Units.mk0 (Circle.zeta Q ^ n) (pow_ne_zero _ Circle.zeta_ne_zero'))

variable (Q) in
/-- evaluation at `T = ζ^n` -/
def ev (n : ℕ) : R[T;T⁻¹] →+* R := eval₂ (RingHom.id R) (zu Q n)

theorem zu_zpow (n : ℕ) (e : ℤ) : ((zu Q n : Rˣ) ^ e : Rˣ).val = algebraMap ℂ R (Circle.zeta Q ^ ((n : ℤ) * e)) := by
  rw [zu, ← map_zpow]
  simp only [Units.coe_map, MonoidHom.coe_coe, RingHom.toMonoidHom_eq_coe, Units.val_zpow_eq_zpow_val,
    Units.val_mk0]
  rw [← zpow_natCast, ← zpow_mul]

theorem ev_T (n : ℕ) (e : ℤ) : ev Q n (T e : R[T;T⁻¹]) = algebraMap ℂ R (Circle.zeta Q ^ ((n : ℤ) * e)) := by
  rw [ev, eval₂_T, zu_zpow]

theorem ev_C (n : ℕ) (r : R) : ev Q n (C r) = r := by
  rw [ev, eval₂_C]; rfl

theorem ev_eq_sum (n : ℕ) (F : R[T;T⁻¹]) :
    ev Q n F = ∑ e ∈ F.coeff.support, F.coeff e * algebraMap ℂ R (Circle.zeta Q ^ ((n : ℤ) * e)) := by
  have h1 : ev Q n F = F.smeval (zu Q n) := by
    rw [ev, ← eval₂_eq_smeval]; rfl
  rw [h1, smeval_eq_sum, Finsupp.sum]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [smul_eq_mul, zu_zpow]

/-- **short Laurent polynomials vanishing at all `Q`th roots of unity are zero** -/
theorem eq_zero_of_ev {F : R[T;T⁻¹]} {lo : ℤ} (hF : SuppIn F lo (lo + Q - 1))
    (hev : ∀ n < Q, ev Q n F = 0) : F = 0 := by
  classical
  ext t
  rw [show (0 : R[T;T⁻¹]).coeff t = 0 from rfl]
  by_contra ht
  have htm : t ∈ F.coeff.support := Finsupp.mem_support_iff.2 ht
  have hsum : ∑ n : ZMod Q, algebraMap ℂ R (Circle.zeta Q ^ ((n.val : ℤ) * (-t))) * ev Q n.val F =
      algebraMap ℂ R (Q : ℂ) * F.coeff t := by
    simp only [ev_eq_sum, Finset.mul_sum]
    rw [Finset.sum_comm]
    have e1 : ∀ e ∈ F.coeff.support, ∑ n : ZMod Q, algebraMap ℂ R (Circle.zeta Q ^ ((n.val : ℤ) * (-t))) *
        (F.coeff e * algebraMap ℂ R (Circle.zeta Q ^ ((n.val : ℤ) * e))) =
        F.coeff e * algebraMap ℂ R (if (Q : ℤ) ∣ (e - t) then (Q : ℂ) else 0) := by
      intro e _
      rw [← Circle.sum_zeta_zpow, map_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun n _ => ?_
      rw [mul_left_comm, ← map_mul, ← zpow_add₀ Circle.zeta_ne_zero']
      congr 3; ring
    rw [Finset.sum_congr rfl e1, Finset.sum_eq_single t]
    · rw [if_pos (by simp), mul_comm]
    · intro e he hne
      rw [if_neg, map_zero, mul_zero]
      rintro ⟨q, hq⟩
      have h1 := hF e he
      have h2 := hF t htm
      have : q = 0 := by
        rcases lt_trichotomy q 0 with h | h | h
        · nlinarith
        · exact h
        · nlinarith
      exact hne (by rw [this, mul_zero] at hq; omega)
    · intro h; exact absurd htm h
  have hzero : ∑ n : ZMod Q, algebraMap ℂ R (Circle.zeta Q ^ ((n.val : ℤ) * (-t))) * ev Q n.val F = 0 :=
    Finset.sum_eq_zero fun n _ => by rw [hev n.val (ZMod.val_lt n), mul_zero]
  rw [hzero] at hsum
  have hQ : (algebraMap ℂ R ((Q : ℂ)⁻¹)) * algebraMap ℂ R (Q : ℂ) = 1 := by
    rw [← map_mul, inv_mul_cancel₀ (by exact_mod_cast NeZero.ne Q), map_one]
  apply ht
  have := congrArg (algebraMap ℂ R ((Q : ℂ)⁻¹) * ·) hsum
  simp only [mul_zero] at this
  rw [this, ← mul_assoc, hQ, one_mul]

end LR

/-- **Lagrange**: `Σ_i v_i^k / ∏_{j ≠ i} (v_i − v_j) = 0` for distinct nodes and `k + 1 < #s` -/
theorem lagrange_sum_zero {ι : Type*} [DecidableEq ι] (s : Finset ι) (v : ι → ℂ) (hv : Set.InjOn v s) (k : ℕ)
    (hk : k + 1 < s.card) : ∑ i ∈ s, v i ^ k / ∏ j ∈ s.erase i, (v i - v j) = 0 := by
  have hdeg : (Polynomial.X ^ k : Polynomial ℂ).degree < s.card := by
    rw [Polynomial.degree_X_pow]; exact_mod_cast (by omega : k < s.card)
  have := Lagrange.coeff_eq_sum hv hdeg
  rw [Polynomial.coeff_X_pow, if_neg (by omega)] at this
  simpa [Polynomial.eval_pow, Polynomial.eval_X] using this.symm

end S3
