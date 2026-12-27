import P.Curve.OnePoleK

/-!
# Curve/OnePoleKFourier — proof of the frozen `HfamKOfOnePoleStmt` (w3-norm.tex l.185–190, eq:w3-div)

`T^{−k_Q} Σ a_k T^k = Σ (sh^{k_Q} a)_s T^s` in `A_Q` (`rootInv_pow_mul_sum`; one shift `shiftCoeff`, closed form
`iterate_shiftCoeff`: `(sh^n a)_s = a_{(s+n) mod Q} z^{−⌊(s+n)/Q⌋}`). At a place over `z = ∞` the integrality of
`T^{−k_Q} f` then gives `Q ord a_k + (k − k_Q) ord z ≥ 0` (`coeff_pow_mem_of_isIntegral` at `s` with
`s + k_Q = Qt + k`, `exists_shift_index`), i.e. the shifted floor of (eq:w3-div); everything else is the circle's
`hfam_of_onePole` verbatim.
-/

open Polynomial IntermediateField

namespace CirclePlan.Curve

section shift

variable {K : Type*} [Field K]

/-- one shift of the coefficients: `T⁻¹ Σ a_k T^k = Σ (sh a)_k T^k` -/
noncomputable def shiftCoeff (z : K) (Q : ℕ) (a : ℕ → K) : ℕ → K :=
  fun k => if k + 1 < Q then a (k + 1) else a 0 * z⁻¹

theorem root_mul_rootInv {z : K} (hz0 : z ≠ 0) {Q : ℕ} (hQ : 0 < Q) :
    AdjoinRoot.root (X ^ Q - C z : K[X]) * rootInv z Q = 1 := by
  have hroot : AdjoinRoot.root (X ^ Q - C z : K[X]) ^ Q = AdjoinRoot.of (X ^ Q - C z : K[X]) z := by
    have := AdjoinRoot.mk_self (f := (X ^ Q - C z : K[X]))
    rw [map_sub, map_pow, AdjoinRoot.mk_X, AdjoinRoot.mk_C, sub_eq_zero] at this
    exact this
  unfold rootInv
  calc AdjoinRoot.root (X ^ Q - C z : K[X]) *
        (AdjoinRoot.of (X ^ Q - C z : K[X]) z⁻¹ * AdjoinRoot.root (X ^ Q - C z : K[X]) ^ (Q - 1))
      = AdjoinRoot.of (X ^ Q - C z : K[X]) z⁻¹ * AdjoinRoot.root (X ^ Q - C z : K[X]) ^ (Q - 1 + 1) := by ring
    _ = 1 := by rw [Nat.sub_add_cancel hQ, hroot, ← map_mul, inv_mul_cancel₀ hz0, map_one]

theorem rootInv_mul_sum {z : K} (hz0 : z ≠ 0) {Q : ℕ} (hQ : 0 < Q) (a : ℕ → K) :
    rootInv z Q * ∑ k ∈ Finset.range Q,
        AdjoinRoot.of (X ^ Q - C z : K[X]) (a k) * AdjoinRoot.root (X ^ Q - C z : K[X]) ^ k =
      ∑ k ∈ Finset.range Q,
        AdjoinRoot.of (X ^ Q - C z : K[X]) (shiftCoeff z Q a k) * AdjoinRoot.root (X ^ Q - C z : K[X]) ^ k := by
  set T := AdjoinRoot.root (X ^ Q - C z : K[X])
  set ι := AdjoinRoot.of (X ^ Q - C z : K[X])
  have hTI := root_mul_rootInv hz0 hQ
  obtain ⟨Q', rfl⟩ : ∃ Q', Q = Q' + 1 := ⟨Q - 1, by omega⟩
  rw [Finset.sum_range_succ', Finset.sum_range_succ, mul_add, Finset.mul_sum]
  have h1 : ∀ k ∈ Finset.range Q', rootInv z (Q' + 1) * (ι (a (k + 1)) * T ^ (k + 1)) =
      ι (shiftCoeff z (Q' + 1) a k) * T ^ k := by
    intro k hk
    have hk' : k + 1 < Q' + 1 := by have := Finset.mem_range.1 hk; omega
    unfold shiftCoeff
    rw [if_pos hk', show T ^ (k + 1) = T ^ k * T from pow_succ T k]
    calc rootInv z (Q' + 1) * (ι (a (k + 1)) * (T ^ k * T))
        = ι (a (k + 1)) * T ^ k * (T * rootInv z (Q' + 1)) := by ring
      _ = _ := by rw [hTI, mul_one]
  rw [Finset.sum_congr rfl h1]
  congr 1
  unfold shiftCoeff rootInv
  rw [if_neg (by omega), pow_zero, mul_one, map_mul, Nat.add_sub_cancel]
  ring

theorem iterate_shiftCoeff {z : K} {Q : ℕ} (hQ : 0 < Q) (a : ℕ → K) (n : ℕ) :
    ∀ s < Q, (shiftCoeff z Q)^[n] a s = a ((s + n) % Q) * z⁻¹ ^ ((s + n) / Q) := by
  induction n with
  | zero =>
    intro s hs
    simp [Nat.mod_eq_of_lt hs, Nat.div_eq_of_lt hs]
  | succ n ih =>
    intro s hs
    rw [Function.iterate_succ_apply']
    have hsh : ∀ (b : ℕ → K) (t : ℕ), shiftCoeff z Q b t = if t + 1 < Q then b (t + 1) else b 0 * z⁻¹ :=
      fun _ _ => rfl
    rw [hsh]
    split_ifs with h
    · rw [ih (s + 1) h]
      congr 2 <;> ring_nf
    · have hs' : s = Q - 1 := by omega
      rw [ih 0 hQ, zero_add, hs']
      have e : Q - 1 + (n + 1) = n + 1 * Q := by omega
      rw [e, Nat.add_mul_mod_self_right, Nat.add_mul_div_right _ _ hQ, pow_succ]
      ring

theorem rootInv_pow_mul_sum {z : K} (hz0 : z ≠ 0) {Q : ℕ} (hQ : 0 < Q) (a : ℕ → K) (n : ℕ) :
    rootInv z Q ^ n * ∑ k ∈ Finset.range Q,
        AdjoinRoot.of (X ^ Q - C z : K[X]) (a k) * AdjoinRoot.root (X ^ Q - C z : K[X]) ^ k =
      ∑ k ∈ Finset.range Q,
        AdjoinRoot.of (X ^ Q - C z : K[X]) ((shiftCoeff z Q)^[n] a k) *
          AdjoinRoot.root (X ^ Q - C z : K[X]) ^ k := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', mul_assoc, ih, rootInv_mul_sum hz0 hQ, Function.iterate_succ_apply']

/-- for every `k < Q` an `s < Q` with `s + n = Q t + k` -/
theorem exists_shift_index {Q : ℕ} (hQ : 0 < Q) (n k : ℕ) (hk : k < Q) :
    ∃ s < Q, ∃ t : ℕ, s + n = Q * t + k := by
  set M := k + Q * n - n
  have hM : n ≤ k + Q * n := by nlinarith
  refine ⟨M % Q, Nat.mod_lt _ hQ, n - M / Q, ?_⟩
  have h1 := Nat.div_add_mod M Q
  have h2 : M / Q ≤ n := by
    rw [Nat.div_le_iff_le_mul_add_pred hQ]
    omega
  have h3 : Q * (n - M / Q) = Q * n - Q * (M / Q) := mul_tsub Q n (M / Q)
  have h4 : Q * (M / Q) ≤ Q * n := Nat.mul_le_mul_left Q h2
  rw [h3]
  generalize Q * (M / Q) = A at h1 h4 ⊢
  generalize hB : Q * n = B at hM h4 ⊢
  have hMdef : M = k + B - n := by rw [← hB]
  omega

end shift


section family

variable {F : Type} [Field F] [Algebra ℂ F]

/-- **`HfamKOfOnePoleStmt`, proved** (the circle's `hfam_of_onePole` with the case `z ∉ O_P`) -/
theorem hfamK_of_onePoleK : HfamKOfOnePoleStmt := by
  intro F _ _ z hz _ _ Ps hPs a Q kQ hQ h
  classical
  obtain ⟨f, h, c, s₀, N, hhc, hN, hc, hreg, hregI, hpole, hnot⟩ := h
  obtain ⟨a', hf⟩ := exists_coeffs z hQ f
  obtain ⟨u, hu⟩ := exists_coeffs z hQ (aeval (AdjoinRoot.root (X ^ Q - C z : F[X])) h * f)
  have hz0 : z ≠ 0 := fun h0 => hz (h0 ▸ isAlgebraic_zero)
  have hz1 : z - 1 ≠ 0 := fun h0 => hz (by rw [sub_eq_zero.1 h0]; exact isAlgebraic_one)
  have hQR : (0 : ℝ) < Q := by exact_mod_cast hQ
  -- facts at `Ps`
  have hv1 : Ps.1.valuation (z - 1) < 1 := (val_lt_one_iff_ord hz Ps hz1).2 (by omega)
  have hvz : Ps.1.valuation z = 1 := by
    have := Valuation.map_one_add_of_lt (v := Ps.1.valuation) hv1
    rwa [add_sub_cancel] at this
  have hzmem : z ∈ Ps.1 := (ValuationSubring.valuation_le_one_iff _ _).1 hvz.le
  have hordz : Ps.ord z = 0 := by
    have h1 := (mem_iff_ord hz Ps hz0).1 hzmem
    have h2 : z⁻¹ ∈ Ps.1 := by
      rw [← ValuationSubring.valuation_le_one_iff, map_inv₀, hvz, inv_one]
    have h3 := (mem_iff_ord hz Ps (inv_ne_zero hz0)).1 h2
    rw [ord_inv' hz Ps hz0] at h3
    omega
  have hroot : AdjoinRoot.root (X ^ Q - C z : F[X]) ^ Q = AdjoinRoot.of (X ^ Q - C z : F[X]) z := by
    have := AdjoinRoot.mk_self (f := (X ^ Q - C z : F[X]))
    rw [map_sub, map_pow, AdjoinRoot.mk_X, AdjoinRoot.mk_C, sub_eq_zero] at this
    exact this
  -- the coefficients of `h(T) f` are regular at `Ps`
  have hu' : ∀ k < Q, u k ∈ Ps.1 := by
    intro k hk
    have h1 := coeff_pow_mem_of_isIntegral Ps.1 Ps.2.1 z hQ u (hu ▸ hpole) k hk
    rw [← ValuationSubring.valuation_le_one_iff, map_mul, map_pow, map_pow, hvz, one_pow, one_mul] at h1
    rw [← ValuationSubring.valuation_le_one_iff]
    by_contra hlt
    exact absurd h1 (not_le.2 (one_lt_pow₀ (not_le.1 hlt) hQ.ne'))
  set e : ℕ → F := fun k => (z - 1) * a' k with he
  have hident : Polynomial.aeval (AdjoinRoot.root (X ^ Q - C z : F[X])) c *
        (∑ k ∈ Finset.range Q, AdjoinRoot.of (X ^ Q - C z : F[X]) (u k) *
          AdjoinRoot.root (X ^ Q - C z : F[X]) ^ k) =
      ∑ k ∈ Finset.range Q, AdjoinRoot.of (X ^ Q - C z : F[X]) (e k) *
        AdjoinRoot.root (X ^ Q - C z : F[X]) ^ k := by
    rw [← hu, ← mul_assoc, ← map_mul, mul_comm c h, hhc, map_sub, map_pow, aeval_X, map_one, hroot]
    conv_lhs => rw [hf]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [he]; simp only [map_mul, map_sub, map_one]; ring
  obtain ⟨hB1, hB2⟩ := residue_relation Ps.1 Ps.2.1 z hv1 hQ u e hu' c hident
  have horde : ∀ k, a' k ≠ 0 → Ps.ord (e k) = 1 + Ps.ord (a' k) := fun k hk => by
    rw [he]; simp only; rw [ord_mul' hz Ps _ _ hz1 hk, hPs]
  -- some coefficient has a pole
  have hk₀ : ∃ k₀ < Q, ¬ Ps.1.valuation (e k₀) < 1 := by
    by_contra hall
    push Not at hall
    apply hnot
    have hmem : ∀ k < Q, a' k ∈ Ps.1 := by
      intro k hk
      by_cases h0 : a' k = 0
      · rw [h0]; exact zero_mem _
      have h1 := (val_lt_one_iff_ord hz Ps (mul_ne_zero hz1 h0)).1 (hall k hk)
      rw [horde k h0] at h1
      exact (mem_iff_ord hz Ps h0).2 (by omega)
    rw [hf]
    refine IsIntegral.sum _ fun k hk => IsIntegral.mul ?_ (IsIntegral.pow ?_ k)
    · exact fourierA_isIntegral_of Ps.1 _ _ (hmem k (Finset.mem_range.1 hk))
    · refine IsIntegral.of_pow hQ ?_
      rw [hroot]
      exact fourierA_isIntegral_of Ps.1 _ _ hzmem
  obtain ⟨k₀, hk₀Q, hk₀⟩ := hk₀
  -- a `ℂ`-linear functional killing the maximal ideal
  let mS : Submodule ℂ F :=
    { carrier := {x | Ps.1.valuation x < 1}
      add_mem' := fun {x y} hx hy => by
        show Ps.1.valuation (x + y) < 1
        exact lt_of_le_of_lt (Valuation.map_add _ x y) (max_lt hx hy)
      zero_mem' := by simp
      smul_mem' := fun c x hx => by
        show Ps.1.valuation (c • x) < 1
        rw [Algebra.smul_def, map_mul]
        have h1 : Ps.1.valuation (algebraMap ℂ F c) ≤ 1 :=
          (ValuationSubring.valuation_le_one_iff _ _).2 (Ps.2.1 c)
        exact lt_of_le_of_lt (mul_le_of_le_one_left' h1) hx }
  obtain ⟨φ, hφx, hφ⟩ := Submodule.exists_dual_map_eq_bot_of_notMem (p := mS) (x := e k₀) hk₀ inferInstance
  have hφ0 : ∀ y, Ps.1.valuation y < 1 → φ y = 0 := fun y hy => by
    have h1 : φ y ∈ mS.map φ := Submodule.mem_map_of_mem (show y ∈ mS from hy)
    rw [hφ] at h1
    exact (Submodule.mem_bot ℂ).1 h1
  have hcoeff : ∀ k, (∑ j ∈ Finset.range Q, C (φ (e j)) * X ^ j : ℂ[X]).coeff k =
      if k < Q then φ (e k) else 0 := by
    intro k
    rw [finsetSum_coeff]
    simp only [coeff_C_mul_X_pow]
    rw [Finset.sum_ite_eq (Finset.range Q) k]
    simp [Finset.mem_range]
  refine ⟨a', ?_, ∑ j ∈ Finset.range Q, C (φ (e j)) * X ^ j, ?_, ?_, ?_, s₀, N, hN, ?_⟩
  · -- the divisor bound
    intro k hk hne P
    rw [curveFunctionField_divisor hz hne P, curveFunctionField_divisor hz hz0 P]
    by_cases hP : P = Ps
    · subst hP
      rw [if_pos rfl, hordz]
      have h1 := (mem_iff_ord hz P (mul_ne_zero hz1 hne)).1 (hB1 k hk)
      rw [horde k hne] at h1
      simp only [Int.cast_zero, mul_zero, Int.floor_zero, add_zero]
      omega
    · rw [if_neg hP, add_zero]
      by_cases hzP : z ∈ P.1
      · have hord : 0 ≤ P.ord z := (mem_iff_ord hz P hz0).1 hzP
        rw [if_neg (not_lt.2 hord)]
        have h1 := coeff_pow_mem_of_isIntegral P.1 P.2.1 z hQ a' (hf ▸ hreg P hP hzP) k hk
        rw [mem_iff_ord hz P (mul_ne_zero (pow_ne_zero k hz0) (pow_ne_zero Q hne)),
          ord_mul' hz P _ _ (pow_ne_zero k hz0) (pow_ne_zero Q hne), ord_pow' hz P hz0, ord_pow' hz P hne] at h1
        have h2 : -P.ord (a' k) ≤ ⌊(k : ℝ) / Q * P.ord z⌋ := by
          rw [Int.le_floor, div_mul_eq_mul_div, le_div_iff₀ hQR]
          have h3 : (0 : ℝ) ≤ (k : ℝ) * P.ord z + (Q : ℝ) * P.ord (a' k) := by exact_mod_cast h1
          push_cast
          linarith
        omega
      · have hord : P.ord z < 0 := by
          by_contra hc
          exact hzP ((mem_iff_ord hz P hz0).2 (not_lt.1 hc))
        rw [if_pos hord]
        have hI := hregI P hP hzP
        rw [hf, rootInv_pow_mul_sum hz0 hQ] at hI
        obtain ⟨s, hs, t, hst⟩ := exists_shift_index hQ kQ k hk
        have h1 := coeff_pow_mem_of_isIntegral P.1 P.2.1 z hQ _ hI s hs
        have hcl := iterate_shiftCoeff (z := z) hQ a' kQ s hs
        have hmod : (s + kQ) % Q = k := by rw [hst, Nat.mul_add_mod, Nat.mod_eq_of_lt hk]
        have hdiv : (s + kQ) / Q = t := by
          rw [hst, Nat.mul_add_div hQ, Nat.div_eq_of_lt hk, add_zero]
        rw [hcl, hmod, hdiv] at h1
        have hzt : z⁻¹ ^ t ≠ 0 := pow_ne_zero _ (inv_ne_zero hz0)
        have hb : a' k * z⁻¹ ^ t ≠ 0 := mul_ne_zero hne hzt
        rw [mem_iff_ord hz P (mul_ne_zero (pow_ne_zero s hz0) (pow_ne_zero Q hb)),
          ord_mul' hz P _ _ (pow_ne_zero s hz0) (pow_ne_zero Q hb), ord_pow' hz P hz0, ord_pow' hz P hb,
          ord_mul' hz P _ _ hne hzt, ord_pow' hz P (inv_ne_zero hz0), ord_inv' hz P hz0] at h1
        have h2 : -P.ord (a' k) ≤ ⌊((k : ℝ) - kQ) / Q * P.ord z⌋ := by
          rw [Int.le_floor, div_mul_eq_mul_div, le_div_iff₀ hQR]
          have hst' : (s : ℝ) + kQ = Q * t + k := by exact_mod_cast hst
          have h3 : (0 : ℝ) ≤ (s : ℝ) * P.ord z + (Q : ℝ) * (P.ord (a' k) + t * -P.ord z) := by
            exact_mod_cast h1
          have e : (k : ℝ) - kQ = s - Q * t := by linarith
          push_cast
          rw [e]
          linarith
        omega
  · intro h0
    have := congrArg (fun p : ℂ[X] => p.coeff k₀) h0
    simp only [hcoeff, if_pos hk₀Q, coeff_zero] at this
    exact hφx this
  · intro k hk
    rw [mem_support_iff, hcoeff] at hk
    by_contra hlt
    exact hk (if_neg hlt)
  · intro k hk h0
    rw [mem_support_iff, hcoeff] at hk
    by_cases hlt : k < Q
    · rw [if_pos hlt, he] at hk
      simp only [h0, mul_zero, map_zero, ne_eq, not_true_eq_false] at hk
    · exact hk (if_neg hlt)
  · intro s hs
    set ξ : ℂ := Complex.exp (2 * Real.pi * Complex.I / Q) ^ (s₀ + s) with hξ
    have hξQ : ξ ^ Q = 1 := by
      have : (Q : ℂ) * (2 * Real.pi * Complex.I / Q) = 2 * Real.pi * Complex.I := by
        have hQC : (Q : ℂ) ≠ 0 := by exact_mod_cast hQ.ne'
        field_simp
      have hexp : Complex.exp (2 * Real.pi * Complex.I / Q) ^ Q = 1 := by
        rw [← Complex.exp_natCast_mul, this, Complex.exp_two_pi_mul_I]
      rw [hξ, pow_right_comm, hexp, one_pow]
    have h1 := hφ0 _ (hB2 ξ hξQ (hc s hs))
    rw [eval_finsetSum]
    rw [map_sum] at h1
    rw [← h1]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [eval_mul, eval_C, eval_pow, eval_X, ← map_pow, ← Algebra.smul_def, map_smul, smul_eq_mul, mul_comm]


end family

end CirclePlan.Curve
