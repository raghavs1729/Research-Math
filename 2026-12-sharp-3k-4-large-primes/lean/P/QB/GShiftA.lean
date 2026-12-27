import P.QB.Span
import P.QB.Reduced

/-!
# QB/GShiftA — Q39 core, part A (reduced.md l.61–84)

Context `RedCtx`: the hypotheses of `quarter_reduced`. With `I = [lo F + lo D, hi F + hi D]`:
* `stepA`: every term of `x_v G_v` has its interval in `I`;
* `leftBound`: for a term `w^r x^β` of `G_v`, its `x_v`-shifted left end `r + dβ·b + d b_v` lies in
  `[lo I, hi I − d(e_v − b_v)]`;
* `stepB`: one power of `w` per `x`-monomial of `G_v`;
* `coeff_atOne`: coefficients after `w = 1`;
* `stepE`: for `x`-monomials `β, γ` of `G_v` whose positions are within `c₀ = 𝒲(D)` mod 1 (witness `z`),
  their powers differ by `−z`, independently of `v`.
-/

open MvPolynomial

noncomputable section

namespace Circle.QB

variable {m₁ m₂ m₃ : ℕ}

/-- the hypotheses of `quarter_reduced`, with (6) unpacked -/
structure RedCtx (m₁ m₂ m₃ : ℕ) where
  T : Trio m₁ m₂ m₃
  d : ℕ
  hd : 0 < d
  l : Fin 3
  F : MvPolynomial (ZX m₁ m₂ m₃) ℂ
  hF : OnlyList l F
  hFp : LaurentPrimitive F
  hFh : HomogX F
  hF0 : F ≠ 0
  n : ℕ
  D : Fin n → MvPolynomial (ZX m₁ m₂ m₃) ℂ
  e : Fin n → ℤ
  c : ℂ
  h6 : Eq6Data T d l F (· ≤ 1 / 4) n D e c
  hWF : width T d F ≤ 1 / 2

namespace RedCtx

variable (R : RedCtx m₁ m₂ m₃)

abbrev Dp : MvPolynomial (ZX m₁ m₂ m₃) ℂ := Dprod R.D
abbrev loI : ℝ := loP R.T R.d R.F + loP R.T R.d R.Dp
abbrev hiI : ℝ := hiP R.T R.d R.F + hiP R.T R.d R.Dp
abbrev c₀ : ℝ := width R.T R.d R.Dp
abbrev G (v : Idx m₁ m₂ m₃) : MvPolynomial (ZX m₁ m₂ m₃) ℂ := Gv R.F R.D R.e v

lemma D_ne (j : Fin R.n) : R.D j ≠ 0 := (R.h6.hD j).2.1.ne_zero

lemma Dp_ne : R.Dp ≠ 0 := Finset.prod_ne_zero_iff.2 fun j _ => R.D_ne j

lemma c₀_le : R.c₀ ≤ 1 / 4 := R.h6.hP

lemma c₀_nonneg : 0 ≤ R.c₀ := width_nonneg _ _ _

lemma hiI_sub_loI : R.hiI - R.loI = width R.T R.d R.F + R.c₀ := by
  simp only [hiI, loI, c₀, width_eq_hiP_sub_loP]; ring

/-- **Step A**: the terms of `x_v G_v` have their intervals in `I` -/
theorem stepA (v : Idx m₁ m₂ m₃) : InSpan R.T R.d (X (some v) * R.G v) R.loI R.hiI := by
  classical
  have hF := inSpan_self (T := R.T) (d := R.d) R.F
  have hD := inSpan_self (T := R.T) (d := R.d) R.Dp
  have e1 : X (some v) * R.G v = R.Dp * (X (some v) * pderiv (some v) R.F) -
      R.F * (X (some v) * Lv R.D R.e v) := by
    simp only [G, Gv]; ring
  have e2 : X (some v) * Lv R.D R.e v = ∑ j, C (R.e j : ℂ) * ((∏ i ∈ Finset.univ.erase j, R.D i) *
        (X (some v) * pderiv (some v) (R.D j))) := by
    simp only [Lv, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring
  rw [e1, e2]
  refine InSpan.sub ?_ ?_
  · exact (hD.mul (hF.theta _)).mono (by simp only [loI]; linarith) (by simp only [hiI]; linarith)
  · refine hF.mul (InSpan.sum _ _ fun j _ => InSpan.C_mul ?_ _)
    have hsplit : R.Dp = (∏ i ∈ Finset.univ.erase j, R.D i) * R.D j := by
      simp only [Dp, Dprod]; rw [Finset.prod_erase_mul _ _ (Finset.mem_univ j)]
    have hne : (∏ i ∈ Finset.univ.erase j, R.D i) ≠ 0 :=
      Finset.prod_ne_zero_iff.2 fun i _ => R.D_ne i
    have h1 := (inSpan_self (T := R.T) (d := R.d) (∏ i ∈ Finset.univ.erase j, R.D i)).mul
      ((inSpan_self (T := R.T) (d := R.d) (R.D j)).theta (some v))
    rwa [← loP_mul hne (R.D_ne j), ← hiP_mul hne (R.D_ne j), ← hsplit] at h1

/-- the interval of a term with `x_v`-degree `≥ 1` has length `≥ d(e_v − b_v)` -/
lemma termLen (v : Idx m₁ m₂ m₃) (c : ZX m₁ m₂ m₃ →₀ ℕ) (hc : 1 ≤ c (some v)) :
    R.d * (R.T.endOf v - R.T.startOf v) ≤ eW R.T R.d c - sW R.T R.d c := by
  have hpos : ∀ a, 0 ≤ R.T.endOf a - R.T.startOf a := fun a => by
    rcases a with i | j | k
    · exact (sub_pos.2 (R.T.A.pos i)).le
    · exact (sub_pos.2 (R.T.B.pos j)).le
    · exact (sub_pos.2 (R.T.C.pos k)).le
  have e : eW R.T R.d c - sW R.T R.d c =
      R.d * ∑ a, (c (some a) : ℝ) * (R.T.endOf a - R.T.startOf a) := by
    simp only [eW, sW, monoWeight, mul_sub, Finset.sum_sub_distrib]; ring
  rw [e]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  calc R.T.endOf v - R.T.startOf v ≤ (c (some v) : ℝ) * (R.T.endOf v - R.T.startOf v) := by
        have : (1 : ℝ) ≤ c (some v) := by exact_mod_cast hc
        nlinarith [hpos v]
    _ ≤ _ := Finset.single_le_sum (f := fun a => (c (some a) : ℝ) * (R.T.endOf a - R.T.startOf a))
        (fun a _ => mul_nonneg (Nat.cast_nonneg _) (hpos a)) (Finset.mem_univ v)

lemma monoWeight_add_single (p : Idx m₁ m₂ m₃ → ℝ) (c : ZX m₁ m₂ m₃ →₀ ℕ) (v : Idx m₁ m₂ m₃) :
    monoWeight p R.d (c + Finsupp.single (some v) 1) = monoWeight p R.d c + R.d * p v := by
  rw [monoWeight_add']
  congr 1
  classical
  simp only [monoWeight, Finsupp.single_apply, reduceCtorEq, if_false, Nat.cast_zero, zero_add,
    Option.some.injEq]
  rw [Finset.sum_eq_single v]
  · simp
  · intro b _ hb; rw [if_neg hb]; simp
  · intro h; exact absurd (Finset.mem_univ v) h

/-- **left ends**: `lo I ≤ sW c + d b_v ≤ hi I − d(e_v − b_v)` for a term `c` of `G_v` -/
theorem leftBound (v : Idx m₁ m₂ m₃) (c : ZX m₁ m₂ m₃ →₀ ℕ) (hc : c ∈ (R.G v).support) :
    R.loI ≤ sW R.T R.d c + R.d * R.T.startOf v ∧
      sW R.T R.d c + R.d * R.T.startOf v ≤ R.hiI - R.d * (R.T.endOf v - R.T.startOf v) := by
  classical
  set c' := c + Finsupp.single (some v) 1
  have hc' : c' ∈ (X (some v) * R.G v).support := by
    rw [mem_support_iff, coeff_X_mul', if_pos (by simp [c']), add_tsub_cancel_right]
    exact mem_support_iff.1 hc
  obtain ⟨h1, h2⟩ := R.stepA v c' hc'
  have hlen := R.termLen v c' (by simp [c'])
  have hs : sW R.T R.d c' = sW R.T R.d c + R.d * R.T.startOf v := R.monoWeight_add_single _ c v
  rw [hs] at h1 hlen
  constructor <;> linarith

lemma startOf_lt_endOf (v : Idx m₁ m₂ m₃) : R.T.startOf v < R.T.endOf v := by
  rcases v with i | j | k
  · exact R.T.A.pos i
  · exact R.T.B.pos j
  · exact R.T.C.pos k

lemma I_len_lt_one : R.hiI - R.loI < 1 := by
  rw [hiI_sub_loI]; linarith [R.hWF, R.c₀_le]

/-- `sW` and `x`-parts -/
lemma sW_eq (c : ZX m₁ m₂ m₃ →₀ ℕ) :
    sW R.T R.d c = c none + R.d * ∑ a, (c.some a : ℝ) * R.T.startOf a := by
  simp [sW, monoWeight, Finsupp.some_apply]

/-- **Step B**: one power of `w` per `x`-monomial of `G_v` -/
theorem stepB (v : Idx m₁ m₂ m₃) (c c' : ZX m₁ m₂ m₃ →₀ ℕ) (hc : c ∈ (R.G v).support)
    (hc' : c' ∈ (R.G v).support) (hsome : c.some = c'.some) : c = c' := by
  have b1 := R.leftBound v c hc
  have b2 := R.leftBound v c' hc'
  have hd := R.d
  have hlen := R.I_len_lt_one
  have hdpos : 0 ≤ (R.d : ℝ) * (R.T.endOf v - R.T.startOf v) :=
    mul_nonneg (Nat.cast_nonneg _) (sub_pos.2 (R.startOf_lt_endOf v)).le
  rw [R.sW_eq, hsome] at b1
  rw [R.sW_eq] at b2
  have hz : |((c none : ℤ) - c' none : ℤ)| < 1 := by
    rw [abs_lt]; constructor
    · have : ((c none : ℝ) - c' none) > -1 := by linarith [b1.1, b1.2, b2.1, b2.2]
      exact_mod_cast this
    · have : ((c none : ℝ) - c' none) < 1 := by linarith [b1.1, b1.2, b2.1, b2.2]
      exact_mod_cast this
  have h0 : (c none : ℤ) = c' none := by
    have := abs_lt.1 hz; omega
  ext o
  rcases o with _ | a
  · exact_mod_cast h0
  · have := congrArg (fun f => f a) hsome
    simpa [Finsupp.some_apply] using this

end RedCtx

/-- coefficients after `w = 1` -/
lemma coeff_atOne (p : MvPolynomial (ZX m₁ m₂ m₃) ℂ) (β : Idx m₁ m₂ m₃ →₀ ℕ) :
    (atOne p).coeff β =
      ∑ i ∈ (optionEquivLeft ℂ (Idx m₁ m₂ m₃) p).support, p.coeff (β.optionElim i) := by
  rw [atOne_eq_eval, Polynomial.eval_eq_sum, Polynomial.sum_def, coeff_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [one_pow, mul_one, optionEquivLeft_coeff_coeff]

lemma optionElim_some_none (c : ZX m₁ m₂ m₃ →₀ ℕ) : c.some.optionElim (c none) = c := by
  ext o; rcases o with _ | a
  · simp
  · simp

lemma some_optionElim (β : Idx m₁ m₂ m₃ →₀ ℕ) (i : ℕ) : (β.optionElim i).some = β := by
  ext a; simp [Finsupp.some_apply, Finsupp.optionElim_apply_some]

end Circle.QB
