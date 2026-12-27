import P.S5.PsiWinC

/-!
# S5/PsiWinD — division by `(z − 1)^{r−1}` and the exponent window of `Ψ` (B5.6, `psi_window`)

graphroots.md l.38–43: "Division leaves the least Laurent exponent unchanged and removes `r − 1` from
the greatest." Weighted form used here: if `P = q(z)·G` with `q(0) ≠ 0` and `deg q = m`, `q_m ≠ 0`, then
a term of `G` of least weight `ν` is a term of `P` (its coefficient is `q(0)` times its coefficient in
`G`), and a term of `G` of greatest weight `ν`, shifted by `z^m`, is a term of `P`. With the Pfaffian
bounds (S5/PsiWinB) and `(z−1)^{r−1} ∣ Pf` (S5/PsiWinC) this gives `psi_window`.
-/

open Matrix Finset

noncomputable section

namespace Circle.S5

open Circle

variable {m₁ m₂ m₃ : ℕ}

theorem nuW_single_none (p : Idx m₁ m₂ m₃ → ℝ) (t : ℕ) :
    nuW p (Finsupp.single (none : ZX m₁ m₂ m₃) t) = t := by
  classical
  simp [nuW, Finsupp.single_apply]

theorem nuW_sub (p : Idx m₁ m₂ m₃ → ℝ) {c s : ZX m₁ m₂ m₃ →₀ ℕ} (h : s ≤ c) :
    nuW p (c - s) = nuW p c - nuW p s := by
  have := nuW_add p (c - s) s
  rw [tsub_add_cancel_of_le h] at this
  linarith

/-- coefficients of `q(z) · G` -/
theorem coeff_aeval_mul (q : Polynomial ℂ) (m : ℕ) (hq : q.natDegree < m + 1) (G : SZ m₁ m₂ m₃)
    (c : ZX m₁ m₂ m₃ →₀ ℕ) :
    (Polynomial.aeval (MvPolynomial.X none) q * G).coeff c =
      ∑ t ∈ range (m + 1), if Finsupp.single none t ≤ c then
        q.coeff t * G.coeff (c - Finsupp.single none t) else 0 := by
  rw [Polynomial.aeval_eq_sum_range' hq, Finset.sum_mul, MvPolynomial.coeff_sum]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [MvPolynomial.smul_eq_C_mul, MvPolynomial.C_mul_X_pow_eq_monomial, MvPolynomial.coeff_monomial_mul']

/-- the least weight survives multiplication by `q` with `q(0) ≠ 0` -/
theorem div_low (q : Polynomial ℂ) (m : ℕ) (hq : q.natDegree < m + 1) (h0 : q.coeff 0 ≠ 0)
    (G : SZ m₁ m₂ m₃) (p : Idx m₁ m₂ m₃ → ℝ) (c : ZX m₁ m₂ m₃ →₀ ℕ) (hc : c ∈ G.support) :
    ∃ c' ∈ (Polynomial.aeval (MvPolynomial.X none) q * G).support, nuW p c' ≤ nuW p c := by
  classical
  obtain ⟨c0, hc0, hmin⟩ := Finset.exists_min_image G.support (nuW p) ⟨c, hc⟩
  refine ⟨c0, ?_, hmin c hc⟩
  rw [MvPolynomial.mem_support_iff, coeff_aeval_mul q m hq, Finset.sum_eq_single 0]
  · rw [if_pos (by simp), Finsupp.single_zero, tsub_zero]
    exact mul_ne_zero h0 (MvPolynomial.mem_support_iff.mp hc0)
  · intro t _ ht
    split_ifs with hle
    · rw [MvPolynomial.notMem_support_iff.mp, mul_zero]
      intro hmem
      have := hmin _ hmem
      rw [nuW_sub p hle, nuW_single_none] at this
      have : (0 : ℝ) < t := by exact_mod_cast Nat.pos_of_ne_zero ht
      linarith
    · rfl
  · intro h; exact absurd (Finset.mem_range.mpr (Nat.succ_pos m)) h

/-- the greatest weight moves up by `m` under multiplication by `q` of degree `m` -/
theorem div_up (q : Polynomial ℂ) (m : ℕ) (hq : q.natDegree < m + 1) (hm : q.coeff m ≠ 0)
    (G : SZ m₁ m₂ m₃) (p : Idx m₁ m₂ m₃ → ℝ) (c : ZX m₁ m₂ m₃ →₀ ℕ) (hc : c ∈ G.support) :
    ∃ c' ∈ (Polynomial.aeval (MvPolynomial.X none) q * G).support, nuW p c + m ≤ nuW p c' := by
  classical
  obtain ⟨c1, hc1, hmax⟩ := Finset.exists_max_image G.support (nuW p) ⟨c, hc⟩
  refine ⟨c1 + Finsupp.single none m, ?_, ?_⟩
  · rw [MvPolynomial.mem_support_iff, coeff_aeval_mul q m hq, Finset.sum_eq_single m]
    · rw [if_pos (le_add_self), add_tsub_cancel_right]
      exact mul_ne_zero hm (MvPolynomial.mem_support_iff.mp hc1)
    · intro t ht htm
      have htm' : t < m := lt_of_le_of_ne (Nat.lt_succ_iff.mp (Finset.mem_range.mp ht)) htm
      split_ifs with hle
      · rw [MvPolynomial.notMem_support_iff.mp, mul_zero]
        intro hmem
        have := hmax _ hmem
        have he : c1 + Finsupp.single none m - Finsupp.single none t =
            c1 + Finsupp.single none (m - t) := by
          ext o
          cases o with
          | none => simp only [Finsupp.coe_tsub, Finsupp.coe_add, Pi.sub_apply, Pi.add_apply,
              Finsupp.single_eq_same]; omega
          | some a => simp [Finsupp.single_apply]
        rw [he, nuW_add, nuW_single_none] at this
        have : (0 : ℝ) < ((m - t : ℕ) : ℝ) := by exact_mod_cast Nat.sub_pos_of_lt htm'
        linarith
      · rfl
    · intro h; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self m)) h
  · rw [nuW_add, nuW_single_none]
    linarith [hmax c hc]

/-- `(z − 1)^m` as `q(z)` -/
theorem X_sub_one_pow_eq (m : ℕ) :
    (MvPolynomial.X none - 1 : SZ m₁ m₂ m₃) ^ m =
      Polynomial.aeval (MvPolynomial.X none) ((Polynomial.X - Polynomial.C 1 : Polynomial ℂ) ^ m) := by
  simp

theorem X_sub_one_pow_props (m : ℕ) :
    ((Polynomial.X - Polynomial.C 1 : Polynomial ℂ) ^ m).natDegree < m + 1 ∧
    ((Polynomial.X - Polynomial.C 1 : Polynomial ℂ) ^ m).coeff 0 ≠ 0 ∧
    ((Polynomial.X - Polynomial.C 1 : Polynomial ℂ) ^ m).coeff m ≠ 0 := by
  have hmon := (Polynomial.monic_X_sub_C (1 : ℂ)).pow m
  have hdeg : ((Polynomial.X - Polynomial.C 1 : Polynomial ℂ) ^ m).natDegree = m := by
    rw [Polynomial.natDegree_pow, Polynomial.natDegree_X_sub_C, mul_one]
  refine ⟨by omega, ?_, ?_⟩
  · rw [Polynomial.coeff_zero_eq_eval_zero]
    simp
  · have := hmon.coeff_natDegree
    rw [hdeg] at this
    rw [this]; exact one_ne_zero

end Circle.S5
