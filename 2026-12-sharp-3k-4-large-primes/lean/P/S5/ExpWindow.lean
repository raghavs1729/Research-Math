import P.Circle.S5Statements

/-!
# S5/ExpWindow — exponent windows of `f(T^Q, X(T))` and of `J_X(Y)` (focalroots.md l.78–86, 160–162)

If each `X_a` has its powers of `T` in `[pl a, pu a]`, then `P = f(T^Q, X(T))` has its powers in
`[L, U]` for any `L ≤ min (Q j + β·pl)`, `U ≥ max (Q j + β·pu)` over the terms `z^j x^β` of `f`; and
if `Y_a` has its powers in `[pl a, pu a − 1]`, then `J_X(Y) = d_x f(T^Q, X(T))[Y]` has its powers in
`[L, U − 1]` ("replacing one factor of `X` by the corresponding shortened `Y` in each term of `P`").
-/

open Polynomial Finset

noncomputable section

namespace Circle.S5

open Circle

variable {m₁ m₂ m₃ : ℕ}

/-- powers of `T` in `[p, q]` -/
def Win (p q : ℕ) (P : ℂ[X]) : Prop := X ^ p ∣ P ∧ P.natDegree ≤ q

theorem Win.coeff {p q : ℕ} {P : ℂ[X]} (h : Win p q P) {n : ℕ} (hn : P.coeff n ≠ 0) :
    p ≤ n ∧ n ≤ q := by
  refine ⟨?_, (le_natDegree_of_ne_zero hn).trans h.2⟩
  by_contra hlt
  exact hn ((X_pow_dvd_iff.mp h.1) n (by omega))

theorem win_zero (p q : ℕ) : Win p q 0 := ⟨dvd_zero _, by simp⟩

theorem Win.mono {p q p' q' : ℕ} {P : ℂ[X]} (h : Win p q P) (hp : p' ≤ p) (hq : q ≤ q') :
    Win p' q' P := ⟨(pow_dvd_pow X hp).trans h.1, h.2.trans hq⟩

theorem Win.add {p q : ℕ} {P P' : ℂ[X]} (h : Win p q P) (h' : Win p q P') : Win p q (P + P') :=
  ⟨dvd_add h.1 h'.1, (natDegree_add_le _ _).trans (max_le h.2 h'.2)⟩

theorem Win.mul {p q p' q' : ℕ} {P P' : ℂ[X]} (h : Win p q P) (h' : Win p' q' P') :
    Win (p + p') (q + q') (P * P') := by
  refine ⟨?_, natDegree_mul_le.trans (add_le_add h.2 h'.2)⟩
  rw [pow_add]; exact mul_dvd_mul h.1 h'.1

theorem Win.C_mul {p q : ℕ} {P : ℂ[X]} (h : Win p q P) (c : ℂ) : Win p q (C c * P) :=
  ⟨dvd_mul_of_dvd_right h.1 _, natDegree_C_mul_le c P |>.trans h.2⟩

theorem Win.pow {p q : ℕ} {P : ℂ[X]} (h : Win p q P) (k : ℕ) : Win (k * p) (k * q) (P ^ k) := by
  induction k with
  | zero => simp only [zero_mul, pow_zero]; exact ⟨one_dvd _, by simp⟩
  | succ k ih =>
    rw [pow_succ, add_mul, add_mul, one_mul, one_mul]; exact ih.mul h

theorem win_sum {ι : Type*} (s : Finset ι) {p q : ℕ} (F : ι → ℂ[X]) (h : ∀ i ∈ s, Win p q (F i)) :
    Win p q (∑ i ∈ s, F i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using win_zero p q
  | insert j s hj ih =>
    rw [Finset.sum_insert hj]
    exact (h j (Finset.mem_insert_self j s)).add (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

theorem win_prod {ι : Type*} (s : Finset ι) (pl pu : ι → ℕ) (F : ι → ℂ[X])
    (h : ∀ i ∈ s, Win (pl i) (pu i) (F i)) :
    Win (∑ i ∈ s, pl i) (∑ i ∈ s, pu i) (∏ i ∈ s, F i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty, Finset.prod_empty]; exact ⟨one_dvd _, by simp⟩
  | insert j s hj ih =>
    rw [Finset.sum_insert hj, Finset.sum_insert hj, Finset.prod_insert hj]
    exact (h j (Finset.mem_insert_self j s)).mul (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

/-- weight `Q j + β·p` of a term `z^j x^β` -/
def wt (Q : ℕ) (p : Idx m₁ m₂ m₃ → ℕ) (c : ZX m₁ m₂ m₃ →₀ ℕ) : ℕ :=
  Q * c none + ∑ a, c (some a) * p a

/-- **window of `f(T^Q, X(T))`** -/
theorem win_rootPoly (Q : ℕ) (g : MvPolynomial (ZX m₁ m₂ m₃) ℂ) (Xf : Idx m₁ m₂ m₃ → ℂ[X])
    (pl pu : Idx m₁ m₂ m₃ → ℕ)
    (hX : ∀ c ∈ g.support, ∀ a, c (some a) ≠ 0 → Win (pl a) (pu a) (Xf a)) (L U : ℕ)
    (hL : ∀ c ∈ g.support, L ≤ wt Q pl c) (hU : ∀ c ∈ g.support, wt Q pu c ≤ U) :
    Win L U (rootPoly Q g Xf) := by
  classical
  let h : ZX m₁ m₂ m₃ → ℂ[X] := fun o => Option.elim o (X ^ Q) Xf
  let pl' : ZX m₁ m₂ m₃ → ℕ := fun o => Option.elim o Q pl
  let pu' : ZX m₁ m₂ m₃ → ℕ := fun o => Option.elim o Q pu
  have hh : ∀ c ∈ g.support, ∀ o, c o ≠ 0 → Win (pl' o) (pu' o) (h o) := by
    intro c hc o ho
    cases o with
    | none => exact ⟨dvd_rfl, natDegree_X_pow_le Q⟩
    | some a => exact hX c hc a ho
  have hwt : ∀ (p : Idx m₁ m₂ m₃ → ℕ) (c : ZX m₁ m₂ m₃ →₀ ℕ),
      ∑ i ∈ c.support, c i * Option.elim i Q p = wt Q p c := by
    intro p c
    rw [Finset.sum_subset (Finset.subset_univ c.support) (fun i _ hi => by
      rw [Finsupp.notMem_support_iff.mp hi, zero_mul]), Fintype.sum_option, wt]
    simp only [Option.elim]; ring
  rw [rootPoly, g.as_sum, map_sum]
  refine win_sum _ _ (fun c hc => ?_)
  rw [MvPolynomial.aeval_monomial, Polynomial.algebraMap_eq]
  refine Win.C_mul ?_ _
  have := win_prod c.support (fun i => c i * pl' i) (fun i => c i * pu' i) (fun i => h i ^ c i)
    (fun i hi => (hh c hc i (Finsupp.mem_support_iff.mp hi)).pow (c i))
  rw [hwt pl c, hwt pu c] at this
  exact this.mono (hL c hc) (hU c hc)


theorem wt_add_single (Q : ℕ) (p : Idx m₁ m₂ m₃ → ℕ) (m : ZX m₁ m₂ m₃ →₀ ℕ) (a : Idx m₁ m₂ m₃) :
    wt Q p (m + Finsupp.single (some a) 1) = wt Q p m + p a := by
  classical
  simp only [wt, Finsupp.add_apply, Finsupp.single_apply, reduceCtorEq, if_false, add_zero,
    Option.some.injEq, add_mul, Finset.sum_add_distrib]
  simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  ring

/-- **window of `J_X(Y)`**: powers in `[L, U − 1]` when `Y_a` has powers in `[pl a, pu a − 1]` -/
theorem jac_window (Q : ℕ) (f : MvPolynomial (ZX m₁ m₂ m₃) ℂ) (l : Fin 3)
    (Xf Y : Idx m₁ m₂ m₃ → ℂ[X]) (pl pu : Idx m₁ m₂ m₃ → ℕ)
    (hX : ∀ c ∈ f.support, ∀ a, c (some a) ≠ 0 → Win (pl a) (pu a) (Xf a))
    (hY : ∀ a n, (Y a).coeff n ≠ 0 → pl a ≤ n ∧ n + 1 ≤ pu a) (L U : ℕ)
    (hL : ∀ c ∈ f.support, L ≤ wt Q pl c) (hU : ∀ c ∈ f.support, wt Q pu c ≤ U) :
    ∀ n, (jacPoly Q f l Xf Y).coeff n ≠ 0 → L ≤ n ∧ n + 1 ≤ U := by
  classical
  intro n hn
  rw [jacPoly, finsetSum_coeff] at hn
  obtain ⟨a, -, ha⟩ := Finset.exists_ne_zero_of_sum_ne_zero hn
  rw [coeff_mul] at ha
  obtain ⟨⟨i, j⟩, hij, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero ha
  have hi : (rootPoly Q (MvPolynomial.pderiv (some a) f) Xf).coeff i ≠ 0 := left_ne_zero_of_mul hne
  have hj : (Y a).coeff j ≠ 0 := right_ne_zero_of_mul hne
  have hsum : i + j = n := Finset.mem_antidiagonal.mp hij
  -- the derivative's terms come from terms of `f`
  have hsupp : ∀ m ∈ (MvPolynomial.pderiv (some a) f).support,
      m + Finsupp.single (some a) 1 ∈ f.support := by
    intro m hm
    rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_pderiv] at hm
    exact MvPolynomial.mem_support_iff.mpr (left_ne_zero_of_mul hm)
  have hwin := win_rootPoly Q (MvPolynomial.pderiv (some a) f) Xf pl pu
    (fun m hm b hb => hX _ (hsupp m hm) b (by simp [hb])) (L - pl a) (U - pu a)
    (fun m hm => by have := hL _ (hsupp m hm); rw [wt_add_single] at this; omega)
    (fun m hm => by have := hU _ (hsupp m hm); rw [wt_add_single] at this; omega)
  obtain ⟨hi1, hi2⟩ := hwin.coeff hi
  obtain ⟨hj1, hj2⟩ := hY a j hj
  -- `pu a ≤ U`: the derivative is nonzero
  have hder : MvPolynomial.pderiv (some a) f ≠ 0 := by
    intro h0; apply hi; simp [h0, rootPoly]
  obtain ⟨m, hm⟩ := MvPolynomial.ne_zero_iff.mp hder
  have hpu : pu a ≤ U := by
    have := hU _ (hsupp m (MvPolynomial.mem_support_iff.mpr hm))
    rw [wt_add_single] at this; omega
  omega

end Circle.S5
