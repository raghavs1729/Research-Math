import P.Curve.CurveFF
import P.Curve.FourierA
import P.Curve.FourierB

/-!
# The Fourier decomposition of the power cover (w2-a7.tex `prop:w2-cover`, l.666–673)

`F` a function field of one variable over `ℂ`, `z ∈ F` transcendental, `Q > 0`, `A_Q = F[T]/(T^Q - z)` (the ring of
rational functions on the curve `C_Q`). "`f ∈ A_Q` is regular at every point of `C_Q` over the place `P` of `F`" is
encoded as "`f` is integral over the valuation ring `O_P`".

`OnePoleAt z Ps a Q` (the one-pole function at the grid `Q`, l.652–664): an `f ∈ A_Q` regular over every place
`P ≠ Ps`, with `h(T) f` regular over `Ps` for a factor `h` of `T^Q - 1` whose cofactor `c` vanishes at
`N ≥ (1 - a) Q` consecutive powers of `e^{2πi/Q}` (so `f` has at most simple poles over `Ps`, only at the points
`T = T_s` with `h(T_s) = 0`), and `f` not regular over `Ps`.

`hfam_of_onePole`: with `ord_{Ps}(z - 1) = 1`, the Fourier components `f_k` (`f = Σ_{k<Q} f_k T^k`) satisfy the
input `hfam` of `power_cover_of_run'` at this `Q`.
-/

open Polynomial IntermediateField

namespace CirclePlan.Curve

universe u

variable {F : Type u} [Field F] [Algebra ℂ F]

/-- **the one-pole function at the grid `Q`** (w2-a7.tex l.652–664, in the integral form) -/
def OnePoleAt (z : F) (Ps : Place F) (a : ℝ) (Q : ℕ) : Prop :=
  ∃ (f : AdjoinRoot (X ^ Q - C z : F[X])) (h c : ℂ[X]) (s₀ N : ℕ),
    h * c = X ^ Q - 1 ∧ (1 - a) * Q ≤ N ∧
    (∀ s < N, c.eval (Complex.exp (2 * Real.pi * Complex.I / Q) ^ (s₀ + s)) = 0) ∧
    (∀ P : Place F, P ≠ Ps → IsIntegral P.1 f) ∧
    IsIntegral Ps.1 (Polynomial.aeval (AdjoinRoot.root (X ^ Q - C z : F[X])) h * f) ∧
    ¬ IsIntegral Ps.1 f

omit [Algebra ℂ F] in
/-- every element of `F[T]/(T^Q - z)` is `Σ_{k<Q} a_k T^k` -/
theorem exists_coeffs (z : F) {Q : ℕ} (hQ : 0 < Q) (f : AdjoinRoot (X ^ Q - C z : F[X])) :
    ∃ a : ℕ → F, f = ∑ k ∈ Finset.range Q,
      AdjoinRoot.of (X ^ Q - C z : F[X]) (a k) * AdjoinRoot.root (X ^ Q - C z : F[X]) ^ k := by
  obtain ⟨p, rfl⟩ := AdjoinRoot.mk_surjective f
  have hg : (X ^ Q - C z : F[X]).Monic := monic_X_pow_sub_C z hQ.ne'
  have hg1 : (X ^ Q - C z : F[X]) ≠ 1 := fun h => by
    have := congrArg natDegree h
    rw [natDegree_X_pow_sub_C, natDegree_one] at this
    omega
  refine ⟨fun k => (p %ₘ (X ^ Q - C z)).coeff k, ?_⟩
  have h1 : AdjoinRoot.mk (X ^ Q - C z) p = AdjoinRoot.mk (X ^ Q - C z) (p %ₘ (X ^ Q - C z)) := by
    rw [AdjoinRoot.mk_eq_mk]
    exact ⟨p /ₘ (X ^ Q - C z), by
      have := modByMonic_add_div p (X ^ Q - C z : F[X])
      exact sub_eq_of_eq_add' this.symm⟩
  have h2 : (p %ₘ (X ^ Q - C z)).natDegree < Q := by
    have := natDegree_modByMonic_lt p hg hg1
    rwa [natDegree_X_pow_sub_C] at this
  rw [h1]
  conv_lhs => rw [as_sum_range' (p %ₘ (X ^ Q - C z)) Q h2]
  rw [map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← C_mul_X_pow_eq_monomial, map_mul, map_pow, AdjoinRoot.mk_C, AdjoinRoot.mk_X]

section

variable {z : F} (hz : Transcendental ℂ z) [FiniteDimensional ℂ⟮z⟯ F]

include hz in
theorem mem_iff_ord (P : Place F) {x : F} (hx : x ≠ 0) : x ∈ P.1 ↔ 0 ≤ P.ord x := by
  obtain ⟨v, hv, hO⟩ := exists_normalized hz P
  have hne : v x ≠ 0 := (Valuation.ne_zero_iff v).mpr hx
  rw [P.ord_eq hv hO, ← hO, Valuation.mem_valuationSubring_iff]
  constructor
  · intro h
    rw [← WithZero.exp_log hne, WithZero.exp_le_one_iff] at h
    omega
  · intro h
    rw [← WithZero.exp_log hne, WithZero.exp_le_one_iff]
    omega

include hz in
theorem ord_inv' (P : Place F) {x : F} (hx : x ≠ 0) : P.ord x⁻¹ = -P.ord x :=
  (functionFieldPlaces hz).ord_inv P hx

include hz in
theorem ord_pow' (P : Place F) {x : F} (hx : x ≠ 0) (n : ℕ) : P.ord (x ^ n) = n * P.ord x := by
  induction n with
  | zero =>
    have := ord_algebraMap' hz P 1 one_ne_zero
    rw [map_one] at this
    simp [this]
  | succ n ih =>
    rw [pow_succ, ord_mul' hz P _ _ (pow_ne_zero n hx) hx, ih]; push_cast; ring

include hz in
theorem val_lt_one_iff_ord (P : Place F) {x : F} (hx : x ≠ 0) : P.1.valuation x < 1 ↔ 0 < P.ord x := by
  have h0 : P.1.valuation x ≠ 0 := (Valuation.ne_zero_iff _).mpr hx
  have h1 : (1 ≤ P.1.valuation x) ↔ x⁻¹ ∈ P.1 := by
    rw [← ValuationSubring.valuation_le_one_iff, map_inv₀, inv_le_one₀ (pos_iff_ne_zero.mpr h0)]
  rw [← not_le, h1, mem_iff_ord hz P (inv_ne_zero hx), ord_inv' hz P hx]
  omega

/-- **the Fourier decomposition**: the input `hfam` of `power_cover_of_run'` at the grid `Q`, from the one-pole
function -/
theorem hfam_of_onePole [DecidableEq (Place F)] (Ps : Place F) (hPs : Ps.ord (z - 1) = 1) {a : ℝ} {Q : ℕ}
    (hQ : 0 < Q) (h : OnePoleAt z Ps a Q) :
    ∃ f : ℕ → F,
      (∀ k < Q, f k ≠ 0 → ∀ P, 0 ≤ (curveFunctionField hz).divisor (f k) P + (if P = Ps then 1 else 0) +
        ⌊(k : ℝ) / Q * (curveFunctionField hz).divisor z P⌋) ∧
      ∃ R : Polynomial ℂ, R ≠ 0 ∧ (∀ k ∈ R.support, k < Q) ∧ (∀ k ∈ R.support, f k ≠ 0) ∧
        ∃ s₀ N : ℕ, (1 - a) * Q ≤ N ∧
          ∀ s < N, R.eval (Complex.exp (2 * Real.pi * Complex.I / Q) ^ (s₀ + s)) = 0 := by
  classical
  obtain ⟨f, h, c, s₀, N, hhc, hN, hc, hreg, hpole, hnot⟩ := h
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
      have h1 := coeff_pow_mem_of_isIntegral P.1 P.2.1 z hQ a' (hf ▸ hreg P hP) k hk
      rw [mem_iff_ord hz P (mul_ne_zero (pow_ne_zero k hz0) (pow_ne_zero Q hne)),
        ord_mul' hz P _ _ (pow_ne_zero k hz0) (pow_ne_zero Q hne), ord_pow' hz P hz0, ord_pow' hz P hne] at h1
      have h2 : -P.ord (a' k) ≤ ⌊(k : ℝ) / Q * P.ord z⌋ := by
        rw [Int.le_floor, div_mul_eq_mul_div, le_div_iff₀ hQR]
        have h3 : (0 : ℝ) ≤ (k : ℝ) * P.ord z + (Q : ℝ) * P.ord (a' k) := by exact_mod_cast h1
        push_cast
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

end

end CirclePlan.Curve
