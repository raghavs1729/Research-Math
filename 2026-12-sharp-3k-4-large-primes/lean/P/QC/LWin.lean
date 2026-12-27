import P.QC.Zeros
import P.QC.PsiTrio

/-!
# QC/LWin — exponent windows of Laurent polynomials, and the window of `σ(G)` (for Q24)

`LWin a b f`: all exponents of `f` lie in `[a, b]`. Closed under sums, products (windows add), powers,
constants. `window_subst`: if every monomial `z^{c₀} x^c` of `G` satisfies `lo ≤ Q c₀ + Σ_v c_v B_v` and
`Q c₀ + Σ_v c_v E_v ≤ hi`, where the substituted coordinate `x_v(T)` has its exponents in `[B_v, E_v]`
(the closed digits of arc `v`), then `σ(G) = G(T^Q, x(T))` has its exponents in `[lo, hi]`.
-/

open MvPolynomial LaurentPolynomial Finset

noncomputable section

set_option linter.unusedSectionVars false

namespace Circle.QC

variable {m₁ m₂ m₃ : ℕ}

local notation "Lp" => LaurentPolynomial (Fp m₁ m₂ m₃)

variable {K : Type*} [Field K]

/-- all exponents in `[a, b]` -/
def LWin (a b : ℤ) (f : K[T;T⁻¹]) : Prop := ∀ k ∈ f.coeff.support, a ≤ k ∧ k ≤ b

theorem LWin.zero (a b : ℤ) : LWin a b (0 : K[T;T⁻¹]) := by
  intro k hk; simp at hk

theorem LWin.add {a b : ℤ} {f g : K[T;T⁻¹]} (hf : LWin a b f) (hg : LWin a b g) : LWin a b (f + g) := by
  intro k hk
  have := Finsupp.support_add hk
  rcases Finset.mem_union.1 this with h | h
  · exact hf k h
  · exact hg k h

theorem LWin.sum {ι : Type*} (s : Finset ι) {a b : ℤ} (f : ι → K[T;T⁻¹]) (h : ∀ i ∈ s, LWin a b (f i)) :
    LWin a b (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using LWin.zero a b
  | insert j s hj ih =>
    rw [Finset.sum_insert hj]
    exact (h j (Finset.mem_insert_self j s)).add (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

theorem LWin.mul {a b c d : ℤ} {f g : K[T;T⁻¹]} (hf : LWin a b f) (hg : LWin c d g) :
    LWin (a + c) (b + d) (f * g) := by
  classical
  intro k hk
  obtain ⟨i, hi, j, hj, rfl⟩ := Finset.mem_add.1 (AddMonoidAlgebra.support_coeff_mul_subset f g hk)
  obtain ⟨h1, h2⟩ := hf i hi
  obtain ⟨h3, h4⟩ := hg j hj
  exact ⟨by omega, by omega⟩

theorem LWin.mono {a b a' b' : ℤ} {f : K[T;T⁻¹]} (h : LWin a b f) (ha : a' ≤ a) (hb : b ≤ b') :
    LWin a' b' f := fun k hk => ⟨ha.trans (h k hk).1, (h k hk).2.trans hb⟩

theorem LWin.C_mul {a b : ℤ} {f : K[T;T⁻¹]} (h : LWin a b f) (c : K) : LWin a b (LaurentPolynomial.C c * f) := by
  have := (show LWin 0 0 (LaurentPolynomial.C c) from fun k hk => by
    rw [Finsupp.mem_support_iff, LaurentPolynomial.C_apply] at hk
    by_contra hne
    exact hk (if_neg (by omega))).mul h
  simpa using this

theorem LWin.T (n : ℤ) : LWin n n (LaurentPolynomial.T n : K[T;T⁻¹]) := by
  intro k hk
  rw [Finsupp.mem_support_iff, LaurentPolynomial.T_apply] at hk
  by_contra hne
  exact hk (if_neg (by omega))

theorem LWin.one : LWin 0 0 (1 : K[T;T⁻¹]) := by
  have := LWin.T (K := K) 0
  simpa [← T_zero] using this

theorem LWin.pow {a b : ℤ} {f : K[T;T⁻¹]} (h : LWin a b f) (n : ℕ) : LWin (n * a) (n * b) (f ^ n) := by
  induction n with
  | zero => simpa using LWin.one
  | succ n ih =>
    rw [pow_succ]
    have := ih.mul h
    refine this.mono ?_ ?_ <;> push_cast <;> linarith

theorem LWin.prod {ι : Type*} (s : Finset ι) (a b : ι → ℤ) (f : ι → K[T;T⁻¹])
    (h : ∀ i ∈ s, LWin (a i) (b i) (f i)) : LWin (∑ i ∈ s, a i) (∑ i ∈ s, b i) (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using LWin.one
  | insert j s hj ih =>
    rw [Finset.prod_insert hj, Finset.sum_insert hj, Finset.sum_insert hj]
    exact (h j (Finset.mem_insert_self j s)).mul (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

theorem lo_ge_of_LWin {a b : ℤ} {f : K[T;T⁻¹]} (hf : f ≠ 0) (h : LWin a b f) : a ≤ lo f :=
  le_lo hf fun k hk => (h k hk).1

theorem hi_le_of_LWin {a b : ℤ} {f : K[T;T⁻¹]} (hf : f ≠ 0) (h : LWin a b f) : hi f ≤ b :=
  hi_le hf fun k hk => (h k hk).2

/-! ### the window of the substituted coordinates and of `σ(G)` -/

theorem LWin_gLaurent (T : Trio m₁ m₂ m₃) (Q : ℕ) [NeZero Q] (a' a : Idx m₁ m₂ m₃) :
    LWin ⌈(Q : ℝ) * T.startOf a⌉ ⌊(Q : ℝ) * T.endOf a⌋ (gLaurent T Q a' a) := by
  simp only [gLaurent]
  split_ifs
  · refine LWin.sum _ _ fun u hu => ?_
    have hu' : u ∈ Finset.Icc ⌈(Q : ℝ) * T.startOf a⌉ ⌊(Q : ℝ) * T.endOf a⌋ := by
      simpa [Trio.digitsOfArc] using hu
    rw [Finset.mem_Icc] at hu'
    exact ((LWin.T u).C_mul _).mono hu'.1 hu'.2
  · exact LWin.zero _ _

theorem LWin_xs (T : Trio m₁ m₂ m₃) (Q : ℕ) [NeZero Q] (a : Idx m₁ m₂ m₃) :
    LWin ⌈(Q : ℝ) * T.startOf a⌉ ⌊(Q : ℝ) * T.endOf a⌋
      (∑ a', LaurentPolynomial.C (algebraMap _ (Fp m₁ m₂ m₃)
        (MvPolynomial.X a' : MvPolynomial (Idx m₁ m₂ m₃) ℂ)) * gLaurent T Q a' a) :=
  LWin.sum _ _ fun a' _ => (LWin_gLaurent T Q a' a).C_mul _

/-- **the window of `σ(G)`** -/
theorem window_subst (T : Trio m₁ m₂ m₃) (Q : ℕ) [NeZero Q] (G : MvPolynomial (ZX m₁ m₂ m₃) ℂ) (lo hi : ℤ)
    (h : ∀ c ∈ G.support,
      lo ≤ Q * (c none : ℤ) + ∑ v, (c (some v) : ℤ) * ⌈(Q : ℝ) * T.startOf v⌉ ∧
      Q * (c none : ℤ) + ∑ v, (c (some v) : ℤ) * ⌊(Q : ℝ) * T.endOf v⌋ ≤ hi) :
    LWin lo hi (substLaurent T Q G) := by
  classical
  unfold substLaurent
  rw [aeval_def, eval₂_eq']
  refine LWin.sum _ _ fun c hc => ?_
  obtain ⟨h1, h2⟩ := h c hc
  rw [LaurentPolynomial.algebraMap_apply]
  refine LWin.C_mul ?_ _
  rw [Fintype.prod_option]
  have hz := (LWin.T (K := Fp m₁ m₂ m₃) (Q : ℤ)).pow (c none)
  have hx := LWin.prod Finset.univ (fun v => (c (some v) : ℤ) * ⌈(Q : ℝ) * T.startOf v⌉)
    (fun v => (c (some v) : ℤ) * ⌊(Q : ℝ) * T.endOf v⌋) _
    (fun v _ => (LWin_xs T Q v).pow (c (some v)))
  refine (hz.mul hx).mono ?_ ?_
  · push_cast; linarith
  · push_cast; linarith

end Circle.QC
