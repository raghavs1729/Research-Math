import Mathlib

/-!
# QD/Win — exponent windows of Laurent polynomials over a commutative ring, with extreme coefficients

`Win a b f`: all exponents of `f` lie in `[a, b]` (`LWin`, there over a field). For products the coefficient at
the top `b + d` (bottom `a + c`) is the product of the top (bottom) coefficients (`coeff_top_mul`, `coeff_bot_mul`),
hence for powers and finite products.
-/

open LaurentPolynomial

noncomputable section

namespace Circle.QD

variable {R : Type*} [CommRing R]

/-- all exponents of `f` lie in `[a, b]` -/
def Win (a b : ℤ) (f : LaurentPolynomial R) : Prop := ∀ k ∈ f.coeff.support, a ≤ k ∧ k ≤ b

theorem Win.zero (a b : ℤ) : Win a b (0 : LaurentPolynomial R) := by
  intro k hk; simp at hk

theorem Win.add {a b : ℤ} {f g : LaurentPolynomial R} (hf : Win a b f) (hg : Win a b g) :
    Win a b (f + g) := by
  intro k hk
  have := Finsupp.support_add hk
  rcases Finset.mem_union.1 this with h | h
  · exact hf k h
  · exact hg k h

theorem Win.sum {ι : Type*} (s : Finset ι) {a b : ℤ} (f : ι → LaurentPolynomial R)
    (h : ∀ i ∈ s, Win a b (f i)) : Win a b (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact Win.zero a b
  | insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self i s)).add (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

theorem Win.mul {a b c d : ℤ} {f g : LaurentPolynomial R} (hf : Win a b f) (hg : Win c d g) :
    Win (a + c) (b + d) (f * g) := by
  classical
  intro k hk
  obtain ⟨i, hi, j, hj, rfl⟩ := Finset.mem_add.1 (AddMonoidAlgebra.support_coeff_mul_subset f g hk)
  obtain ⟨h1, h2⟩ := hf i hi
  obtain ⟨h3, h4⟩ := hg j hj
  exact ⟨by omega, by omega⟩

theorem Win.mono {a b a' b' : ℤ} {f : LaurentPolynomial R} (h : Win a b f) (ha : a' ≤ a) (hb : b ≤ b') :
    Win a' b' f := fun k hk => ⟨ha.trans (h k hk).1, (h k hk).2.trans hb⟩

theorem Win.C_mul {a b : ℤ} {f : LaurentPolynomial R} (h : Win a b f) (c : R) :
    Win a b (LaurentPolynomial.C c * f) := by
  have := (show Win 0 0 (LaurentPolynomial.C c) from fun k hk => by
    rw [Finsupp.mem_support_iff, LaurentPolynomial.C_apply] at hk
    by_contra hne
    exact hk (if_neg (by omega))).mul h
  simpa using this

theorem Win.T (n : ℤ) : Win n n (LaurentPolynomial.T n : LaurentPolynomial R) := by
  intro k hk
  rw [Finsupp.mem_support_iff, LaurentPolynomial.T_apply] at hk
  by_contra hne
  exact hk (if_neg (by omega))

theorem Win.one : Win 0 0 (1 : LaurentPolynomial R) := by
  have := Win.T (R := R) 0
  simpa [← T_zero] using this

theorem Win.pow {a b : ℤ} {f : LaurentPolynomial R} (h : Win a b f) (n : ℕ) :
    Win (n * a) (n * b) (f ^ n) := by
  induction n with
  | zero => simpa using Win.one
  | succ n ih =>
    rw [pow_succ]
    have := ih.mul h
    refine this.mono ?_ ?_ <;> push_cast <;> linarith

theorem Win.prod {ι : Type*} (s : Finset ι) (a b : ι → ℤ) (f : ι → LaurentPolynomial R)
    (h : ∀ i ∈ s, Win (a i) (b i) (f i)) : Win (∑ i ∈ s, a i) (∑ i ∈ s, b i) (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using Win.one
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi, Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self i s)).mul (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

/-- the coefficient at the top of a product -/
theorem coeff_top_mul {a b c d : ℤ} {f g : LaurentPolynomial R} (hf : Win a b f) (hg : Win c d g) :
    (f * g).coeff (b + d) = f.coeff b * g.coeff d := by
  apply AddMonoidAlgebra.coeff_mul_add_of_uniqueAdd
  intro x y hx hy hxy
  have := hf x hx
  have := hg y hy
  constructor <;> omega

/-- the coefficient at the bottom of a product -/
theorem coeff_bot_mul {a b c d : ℤ} {f g : LaurentPolynomial R} (hf : Win a b f) (hg : Win c d g) :
    (f * g).coeff (a + c) = f.coeff a * g.coeff c := by
  apply AddMonoidAlgebra.coeff_mul_add_of_uniqueAdd
  intro x y hx hy hxy
  have := hf x hx
  have := hg y hy
  constructor <;> omega

theorem coeff_top_pow {a b : ℤ} {f : LaurentPolynomial R} (h : Win a b f) (n : ℕ) :
    (f ^ n).coeff (n * b) = f.coeff b ^ n := by
  induction n with
  | zero => simp [← T_zero, LaurentPolynomial.T_apply]
  | succ n ih =>
    rw [pow_succ, show ((n + 1 : ℕ) : ℤ) * b = n * b + b by push_cast; ring,
      coeff_top_mul (h.pow n) h, ih, pow_succ]

theorem coeff_bot_pow {a b : ℤ} {f : LaurentPolynomial R} (h : Win a b f) (n : ℕ) :
    (f ^ n).coeff (n * a) = f.coeff a ^ n := by
  induction n with
  | zero => simp [← T_zero, LaurentPolynomial.T_apply]
  | succ n ih =>
    rw [pow_succ, show ((n + 1 : ℕ) : ℤ) * a = n * a + a by push_cast; ring,
      coeff_bot_mul (h.pow n) h, ih, pow_succ]

theorem coeff_top_prod {ι : Type*} (s : Finset ι) (a b : ι → ℤ) (f : ι → LaurentPolynomial R)
    (h : ∀ i ∈ s, Win (a i) (b i) (f i)) :
    (∏ i ∈ s, f i).coeff (∑ i ∈ s, b i) = ∏ i ∈ s, (f i).coeff (b i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [← T_zero, LaurentPolynomial.T_apply]
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi, Finset.prod_insert hi,
      coeff_top_mul (h i (Finset.mem_insert_self i s))
        (Win.prod s a b f fun j hj => h j (Finset.mem_insert_of_mem hj)),
      ih fun j hj => h j (Finset.mem_insert_of_mem hj)]

theorem coeff_bot_prod {ι : Type*} (s : Finset ι) (a b : ι → ℤ) (f : ι → LaurentPolynomial R)
    (h : ∀ i ∈ s, Win (a i) (b i) (f i)) :
    (∏ i ∈ s, f i).coeff (∑ i ∈ s, a i) = ∏ i ∈ s, (f i).coeff (a i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [← T_zero, LaurentPolynomial.T_apply]
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi, Finset.prod_insert hi,
      coeff_bot_mul (h i (Finset.mem_insert_self i s))
        (Win.prod s a b f fun j hj => h j (Finset.mem_insert_of_mem hj)),
      ih fun j hj => h j (Finset.mem_insert_of_mem hj)]

/-- above the window the coefficients vanish -/
theorem Win.coeff_eq_zero_of_lt {a b : ℤ} {f : LaurentPolynomial R} (h : Win a b f) {k : ℤ} (hk : b < k) :
    f.coeff k = 0 := by
  by_contra h0
  have := (h k (Finsupp.mem_support_iff.2 h0)).2
  omega

theorem Win.coeff_eq_zero_of_gt {a b : ℤ} {f : LaurentPolynomial R} (h : Win a b f) {k : ℤ} (hk : k < a) :
    f.coeff k = 0 := by
  by_contra h0
  have := (h k (Finsupp.mem_support_iff.2 h0)).1
  omega

end Circle.QD
