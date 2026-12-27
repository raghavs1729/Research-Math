import P.S45.PuiseuxEnds
import P.S45.MixedZero

/-!
# S45/MixedInt — B4.11 without valuations on `K̄` (mixednorm.md l.170–227)

`mixed_zero_of` (`S45/MixedZero.lean`) needs valuations `v₀, v₁` on `K̄` extending the two monomial
valuations; nobody constructs such extensions. Here they are avoided:
* `vbK cz b` is the monomial valuation of `ℂ(z,x)` itself (least weight `cz k_z + Σ b_a k_a`, real `b`):
  the least weight is additive on products (`mu_mul`: true at rational weights by `orderTop_jm`, then
  by rounding) and the valuation is extended from `ℂ[z,x]` to its fraction field.
* By B4.10 (b) (`mu_coeff_le`) each `x_u x_w m_s` is integral over the integers of `vbK`; so is their
  product `P/L ∈ ℂ(z,x)`, which therefore has `vbK ≤ 1` (`mu_le_of_integral`).
* `mixed_zero_full`: `L·M = A`, `w(L) < 1`, `A(1, x) = 0` imply `M = ∏_{s∈Δ} ∂_u ∂_w log S_s = 0`. No
  valuation and no regularity hypothesis remains.
-/

open MvPolynomial
open CirclePlan.Poly CirclePlan.Poly.Window CirclePlan.Poly.ReducedWidth

noncomputable section

namespace Circle

namespace S45

variable {m₁ m₂ m₃ : ℕ}

local notation "𝕂" => Kbar m₁ m₂ m₃

/-- the least real weight of a nonzero polynomial -/
def mu (cz : ℤ) (b : Idx m₁ m₂ m₃ → ℝ) (P : MvPolynomial (ZX m₁ m₂ m₃) ℂ) (hP : P ≠ 0) : ℝ :=
  P.support.inf' (support_nonempty.2 hP) (wtR cz b)

/-- `x`-degree bound of a polynomial -/
def degB (P : MvPolynomial (ZX m₁ m₂ m₃) ℂ) (hP : P ≠ 0) : ℝ :=
  P.support.sup' (support_nonempty.2 hP) degx

/-- the least integer weight at weights `⌊N b⌋` is `N·μ` up to the degree -/
theorem minZ_bounds (cz : ℤ) (b : Idx m₁ m₂ m₃ → ℝ) (N : ℕ) {R : MvPolynomial (ZX m₁ m₂ m₃) ℂ}
    (hR : R ≠ 0) :
    (N : ℝ) * mu cz b R hR - degB R hR ≤
        ((R.support.inf' (support_nonempty.2 hR) (wtZ (cz * N) fun a => ⌊(N : ℝ) * b a⌋) : ℤ) : ℝ) ∧
      ((R.support.inf' (support_nonempty.2 hR) (wtZ (cz * N) fun a => ⌊(N : ℝ) * b a⌋) : ℤ) : ℝ) ≤
        N * mu cz b R hR := by
  obtain ⟨k₀, hk₀, he⟩ := Finset.exists_mem_eq_inf' (support_nonempty.2 hR)
    (wtZ (cz * N) fun a => ⌊(N : ℝ) * b a⌋)
  obtain ⟨k₁, hk₁, he₁⟩ := Finset.exists_mem_eq_inf' (support_nonempty.2 hR) (wtR cz b)
  constructor
  · rw [he]
    have h1 := (wt_bounds cz b N k₀).1
    have h2 : mu cz b R hR ≤ wtR cz b k₀ := Finset.inf'_le _ hk₀
    have h3 : degx k₀ ≤ degB R hR := Finset.le_sup' degx hk₀
    have h4 : (N : ℝ) * mu cz b R hR ≤ N * wtR cz b k₀ :=
      mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg _)
    linarith
  · have h1 : R.support.inf' (support_nonempty.2 hR) (wtZ (cz * N) fun a => ⌊(N : ℝ) * b a⌋) ≤
        wtZ (cz * N) (fun a => ⌊(N : ℝ) * b a⌋) k₁ := Finset.inf'_le _ hk₁
    have h2 := (wt_bounds cz b N k₁).2
    have h3 : mu cz b R hR = wtR cz b k₁ := he₁
    rw [h3]
    calc _ ≤ ((wtZ (cz * N) (fun a => ⌊(N : ℝ) * b a⌋) k₁ : ℤ) : ℝ) := by exact_mod_cast h1
      _ ≤ _ := h2

theorem le_zero_of_nat_mul_le {x C : ℝ} (h : ∀ N : ℕ, 0 < N → (N : ℝ) * x ≤ C) : x ≤ 0 := by
  by_contra hx
  rw [not_le] at hx
  obtain ⟨N, hN⟩ := exists_nat_gt (max C 0 / x)
  have hN0 : 0 < N := Nat.cast_pos.1 (lt_of_le_of_lt (div_nonneg (le_max_right _ _) hx.le) hN)
  have := h N hN0
  rw [div_lt_iff₀ hx] at hN
  linarith [le_max_left C 0]

/-- the least weight is additive on products -/
theorem mu_mul {cz : ℤ} (hcz : cz ≠ 0) (b : Idx m₁ m₂ m₃ → ℝ) {P Q : MvPolynomial (ZX m₁ m₂ m₃) ℂ}
    (hP : P ≠ 0) (hQ : Q ≠ 0) :
    mu cz b (P * Q) (mul_ne_zero hP hQ) = mu cz b P hP + mu cz b Q hQ := by
  have hPQ := mul_ne_zero hP hQ
  have hint : ∀ N : ℕ, 0 < N →
      ((P * Q).support.inf' (support_nonempty.2 hPQ) (wtZ (cz * N) fun a => ⌊(N : ℝ) * b a⌋) : ℤ) =
        P.support.inf' (support_nonempty.2 hP) (wtZ (cz * N) fun a => ⌊(N : ℝ) * b a⌋) +
        Q.support.inf' (support_nonempty.2 hQ) (wtZ (cz * N) fun a => ⌊(N : ℝ) * b a⌋) := by
    intro N hN
    have hczN : cz * (N : ℤ) ≠ 0 := mul_ne_zero hcz (by exact_mod_cast hN.ne')
    have h := congrArg HahnSeries.orderTop (map_mul (jm m₁ m₂ m₃ (cz * N) fun a => ⌊(N : ℝ) * b a⌋) P Q)
    rw [HahnSeries.orderTop_mul, orderTop_jm hczN _ hPQ, orderTop_jm hczN _ hP,
      orderTop_jm hczN _ hQ] at h
    exact_mod_cast h
  apply le_antisymm
  · have := le_zero_of_nat_mul_le (x := mu cz b (P * Q) hPQ - (mu cz b P hP + mu cz b Q hQ))
      (C := degB (P * Q) hPQ) fun N hN => by
        have a1 := (minZ_bounds cz b N hPQ).1
        have a2 := (minZ_bounds cz b N hP).2
        have a3 := (minZ_bounds cz b N hQ).2
        have e : (((P * Q).support.inf' (support_nonempty.2 hPQ)
            (wtZ (cz * N) fun a => ⌊(N : ℝ) * b a⌋) : ℤ) : ℝ) =
            ((P.support.inf' (support_nonempty.2 hP) (wtZ (cz * N) fun a => ⌊(N : ℝ) * b a⌋) : ℤ) : ℝ) +
            ((Q.support.inf' (support_nonempty.2 hQ) (wtZ (cz * N) fun a => ⌊(N : ℝ) * b a⌋) : ℤ) : ℝ) := by
          rw [hint N hN]; push_cast; ring
        rw [mul_sub, mul_add]
        linarith
    linarith
  · have := le_zero_of_nat_mul_le (x := (mu cz b P hP + mu cz b Q hQ) - mu cz b (P * Q) hPQ)
      (C := degB P hP + degB Q hQ) fun N hN => by
        have a1 := (minZ_bounds cz b N hPQ).2
        have a2 := (minZ_bounds cz b N hP).1
        have a3 := (minZ_bounds cz b N hQ).1
        have e : (((P * Q).support.inf' (support_nonempty.2 hPQ)
            (wtZ (cz * N) fun a => ⌊(N : ℝ) * b a⌋) : ℤ) : ℝ) =
            ((P.support.inf' (support_nonempty.2 hP) (wtZ (cz * N) fun a => ⌊(N : ℝ) * b a⌋) : ℤ) : ℝ) +
            ((Q.support.inf' (support_nonempty.2 hQ) (wtZ (cz * N) fun a => ⌊(N : ℝ) * b a⌋) : ℤ) : ℝ) := by
          rw [hint N hN]; push_cast; ring
        rw [mul_sub, mul_add]
        linarith
    linarith

/-- the least weight of a sum -/
theorem mu_add (cz : ℤ) (b : Idx m₁ m₂ m₃ → ℝ) {P Q : MvPolynomial (ZX m₁ m₂ m₃) ℂ}
    (hP : P ≠ 0) (hQ : Q ≠ 0) (hPQ : P + Q ≠ 0) :
    min (mu cz b P hP) (mu cz b Q hQ) ≤ mu cz b (P + Q) hPQ := by
  refine Finset.le_inf' _ _ fun k hk => ?_
  rcases Finset.mem_union.1 (support_add hk) with h | h
  · exact (min_le_left _ _).trans (Finset.inf'_le _ h)
  · exact (min_le_right _ _).trans (Finset.inf'_le _ h)

theorem mu_one (cz : ℤ) (b : Idx m₁ m₂ m₃ → ℝ) :
    mu cz b (1 : MvPolynomial (ZX m₁ m₂ m₃) ℂ) one_ne_zero = 0 := by
  have h : (1 : MvPolynomial (ZX m₁ m₂ m₃) ℂ).support = {0} := by
    rw [← C_1, support_C, if_neg one_ne_zero]
  simp only [mu, h, Finset.inf'_singleton, wtR, Finsupp.coe_zero, Pi.zero_apply, Nat.cast_zero,
    mul_zero, Finset.sum_const_zero, add_zero]

theorem expNegR_add (a c : ℝ) : expNegR (a + c) = expNegR a * expNegR c := by
  rw [expNegR, expNegR, expNegR, ← WithZero.coe_mul, ← ofAdd_add, neg_add]

/-- the monomial valuation on `ℂ[z,x]` -/
def vbP {cz : ℤ} (hcz : cz ≠ 0) (b : Idx m₁ m₂ m₃ → ℝ) :
    Valuation (MvPolynomial (ZX m₁ m₂ m₃) ℂ) Γr where
  toFun P := if h : P = 0 then 0 else expNegR (mu cz b P h)
  map_zero' := dif_pos rfl
  map_one' := by
    rw [dif_neg one_ne_zero, mu_one]; rfl
  map_mul' P Q := by
    by_cases hP : P = 0
    · rw [dif_pos (by rw [hP, zero_mul]), dif_pos hP, zero_mul]
    by_cases hQ : Q = 0
    · rw [dif_pos (by rw [hQ, mul_zero]), dif_pos hQ, mul_zero]
    rw [dif_neg (mul_ne_zero hP hQ), dif_neg hP, dif_neg hQ, mu_mul hcz b hP hQ, expNegR_add]
  map_add_le_max' P Q := by
    by_cases hPQ : P + Q = 0
    · rw [dif_pos hPQ]; exact zero_le
    by_cases hP : P = 0
    · simp only [hP, zero_add, dif_pos, le_max_right]
    by_cases hQ : Q = 0
    · simp only [hQ, add_zero, dif_pos, le_max_left]
    rw [dif_neg hPQ, dif_neg hP, dif_neg hQ]
    rcases le_total (mu cz b P hP) (mu cz b Q hQ) with h | h
    · refine le_trans ?_ (le_max_left _ _)
      rw [expNegR_le]
      exact (min_eq_left h).symm.trans_le (mu_add cz b hP hQ hPQ)
    · refine le_trans ?_ (le_max_right _ _)
      rw [expNegR_le]
      exact (min_eq_right h).symm.trans_le (mu_add cz b hP hQ hPQ)

theorem vbP_ne_zero {cz : ℤ} (hcz : cz ≠ 0) (b : Idx m₁ m₂ m₃ → ℝ)
    {P : MvPolynomial (ZX m₁ m₂ m₃) ℂ} (hP : P ≠ 0) : vbP hcz b P = expNegR (mu cz b P hP) :=
  dif_neg hP

/-- the monomial valuation on `ℂ(z,x)` -/
def vbK {cz : ℤ} (hcz : cz ≠ 0) (b : Idx m₁ m₂ m₃ → ℝ) : Valuation (Kzx m₁ m₂ m₃) Γr :=
  (vbP hcz b).extendToLocalization (S := nonZeroDivisors _)
    (fun s hs => by
      change vbP hcz b s ≠ 0
      rw [vbP_ne_zero hcz b (nonZeroDivisors.ne_zero hs)]
      simp [expNegR]) (Kzx m₁ m₂ m₃)

theorem vbK_alg {cz : ℤ} (hcz : cz ≠ 0) (b : Idx m₁ m₂ m₃ → ℝ) (P : MvPolynomial (ZX m₁ m₂ m₃) ℂ) :
    vbK hcz b (algebraMap _ _ P) = vbP hcz b P :=
  Valuation.extendToLocalization_apply_map_apply _ _ _ _

/-- B4.10 (b), integral form: `x_u x_w ∂_u ∂_w log f` is integral over the integers of `vbK` -/
theorem isIntegral_target {Dx : Idx m₁ m₂ m₃ → Derivation ℂ 𝕂 𝕂} (hDx : PdExt Dx) {cz : ℤ}
    (hcz : cz ≠ 0) (b : Idx m₁ m₂ m₃ → ℝ) {f : 𝕂} (hf : f ≠ 0) (u w : Idx m₁ m₂ m₃) (k : ℕ) :
    (minpoly (Kzx m₁ m₂ m₃) (xBar u * xBar w * Dx u (Dx w f / f))).coeff k ∈ (vbK hcz b).integer := by
  obtain ⟨P, Q, hQ, hc⟩ := IsFractionRing.div_surjective (A := MvPolynomial (ZX m₁ m₂ m₃) ℂ)
    ((minpoly (Kzx m₁ m₂ m₃) (xBar u * xBar w * Dx u (Dx w f / f))).coeff k)
  have hQ0 : Q ≠ 0 := nonZeroDivisors.ne_zero hQ
  rw [Valuation.mem_integer_iff, ← hc]
  by_cases hP : P = 0
  · rw [hP, map_zero, zero_div, map_zero]; exact zero_le
  have key := mu_coeff_le hDx hcz b hf u w k hP hQ0 hc
  rw [map_div₀, vbK_alg, vbK_alg, vbP_ne_zero hcz b hP, vbP_ne_zero hcz b hQ0,
    div_le_one₀ (by simp [expNegR]), expNegR_le]
  exact key

/-- the product `P/L` of the targets has `vbK ≤ 1`, i.e. `μ(L) ≤ μ(P)` -/
theorem mu_le_of_integral {Dx : Idx m₁ m₂ m₃ → Derivation ℂ 𝕂 𝕂} (hDx : PdExt Dx) {cz : ℤ}
    (hcz : cz ≠ 0) (b : Idx m₁ m₂ m₃ → ℝ) {ι : Type*} (Δ : Finset ι) (S : ι → 𝕂)
    (hS : ∀ s ∈ Δ, S s ≠ 0) (u w : Idx m₁ m₂ m₃) {L P : MvPolynomial (ZX m₁ m₂ m₃) ℂ}
    (hL : L ≠ 0) (hP : P ≠ 0)
    (hPL : polyBar P = polyBar L * ∏ s ∈ Δ, (xBar u * xBar w * Dx u (Dx w (S s) / S s))) :
    mu cz b L hL ≤ mu cz b P hP := by
  classical
  set O := (vbK hcz b).integer
  let _ : Algebra O 𝕂 := ((algebraMap (Kzx m₁ m₂ m₃) 𝕂).comp O.subtype).toAlgebra
  have hint : ∀ s ∈ Δ, IsIntegral O (xBar u * xBar w * Dx u (Dx w (S s) / S s)) := by
    intro s hs
    set y := xBar u * xBar w * Dx u (Dx w (S s) / S s)
    have hyi : IsIntegral (Kzx m₁ m₂ m₃) y := Algebra.IsIntegral.isIntegral y
    have hl : minpoly (Kzx m₁ m₂ m₃) y ∈ Polynomial.lifts O.subtype :=
      (Polynomial.lifts_iff_coeff_lifts _).2 fun k =>
        ⟨⟨_, isIntegral_target hDx hcz b (hS s hs) u w k⟩, rfl⟩
    obtain ⟨q, hq, -, hqm⟩ := Polynomial.lifts_and_degree_eq_and_monic hl (minpoly.monic hyi)
    refine ⟨q, hqm, ?_⟩
    have : algebraMap O 𝕂 = (algebraMap (Kzx m₁ m₂ m₃) 𝕂).comp O.subtype := rfl
    rw [this, ← Polynomial.eval₂_map, hq, ← Polynomial.aeval_def]
    exact minpoly.aeval _ y
  have hprod := IsIntegral.prod _ hint
  have hLb : polyBar L ≠ 0 := polyBar_ne_zero hL
  set c₀ : Kzx m₁ m₂ m₃ := algebraMap _ _ P / algebraMap _ _ L
  have hc₀ : algebraMap (Kzx m₁ m₂ m₃) 𝕂 c₀ =
      ∏ s ∈ Δ, (xBar u * xBar w * Dx u (Dx w (S s) / S s)) := by
    rw [map_div₀]
    change polyBar P / polyBar L = _
    rw [hPL, mul_div_cancel_left₀ _ hLb]
  rw [← hc₀] at hprod
  obtain ⟨q, hqm, hq0⟩ := hprod
  have hroot : (q.map O.subtype).eval c₀ = 0 := by
    apply (algebraMap (Kzx m₁ m₂ m₃) 𝕂).injective
    rw [map_zero, Polynomial.eval_map, Polynomial.hom_eval₂]
    exact hq0
  have hv := Transfer.le_one_of_monic (vbK hcz b) (hqm.map _) hroot fun k => by
    rw [Polynomial.coeff_map]; exact (q.coeff k).2
  rw [map_div₀, vbK_alg, vbK_alg, vbP_ne_zero hcz b hP, vbP_ne_zero hcz b hL,
    div_le_one₀ (by simp [expNegR]), expNegR_le] at hv
  exact hv

theorem wtR_lo (T : Trio m₁ m₂ m₃) (s : ZX m₁ m₂ m₃ →₀ ℕ) :
    wtR 1 T.startOf s = Finsupp.weight (lo T 1) s := by
  rw [lo, weight_wt, wtR]
  simp only [Int.cast_one, one_mul, Nat.cast_one]
  congr 1
  exact Finset.sum_congr rfl fun a _ => mul_comm _ _

theorem wtR_hi (T : Trio m₁ m₂ m₃) (s : ZX m₁ m₂ m₃ →₀ ℕ) :
    wtR (-1) (fun a => -T.endOf a) s = -Finsupp.weight (hi T 1) s := by
  rw [hi, weight_wt, wtR]
  simp only [Int.cast_neg, Int.cast_one, neg_mul, one_mul, Nat.cast_one, neg_add,
    Finset.sum_neg_distrib]
  congr 2
  exact Finset.sum_congr rfl fun a _ => mul_comm _ _

theorem lowW_le_of_mu (T : Trio m₁ m₂ m₃) {P L : Pwx m₁ m₂ m₃} (hP : P ≠ 0) (hL : L ≠ 0)
    (h : mu 1 T.startOf L hL ≤ mu 1 T.startOf P hP) :
    ∀ s ∈ P.support, lowW (lo T 1) L hL ≤ Finsupp.weight (lo T 1) s := by
  intro s hs
  have h1 := h.trans (Finset.inf'_le _ hs)
  refine le_trans ?_ (h1.trans (wtR_lo T s).le)
  refine Finset.le_inf' _ _ fun t ht => ?_
  rw [wtR_lo]
  exact (inWin_self (lo := lo T 1) (hi := hi T 1) hL t ht).1

theorem topW_le_of_mu (T : Trio m₁ m₂ m₃) {P L : Pwx m₁ m₂ m₃} (hP : P ≠ 0) (hL : L ≠ 0)
    (h : mu (-1) (fun a => -T.endOf a) L hL ≤ mu (-1) (fun a => -T.endOf a) P hP) :
    ∀ s ∈ P.support, Finsupp.weight (hi T 1) s ≤ topWeight (hi T 1) L hL := by
  intro s hs
  have h1 := h.trans (Finset.inf'_le _ hs)
  have h2 : -topWeight (hi T 1) L hL ≤ -Finsupp.weight (hi T 1) s := by
    refine le_trans ?_ (h1.trans (wtR_hi T s).le)
    refine Finset.le_inf' _ _ fun t ht => ?_
    rw [wtR_hi]
    exact neg_le_neg (weight_le_topWeight _ hL ht)
  linarith

/-- **B4.11** (mixednorm.md l.170–227), from `L·M = A`, `w(L) < 1`, `A(1,x) = 0`: with
`M = ∏_{s∈Δ} ∂_u ∂_w log S_s`, `M = 0`. The regularity at `z = 0, ∞` (B4.10 (b)) is proved here, not
assumed. -/
theorem mixed_zero_full (T : Trio m₁ m₂ m₃) {ι : Type*} (Δ : Finset ι) (S : ι → 𝕂)
    (hS : ∀ s ∈ Δ, S s ≠ 0) {Dx : Idx m₁ m₂ m₃ → Derivation ℂ 𝕂 𝕂} (hDx : PdExt Dx)
    (u w : Idx m₁ m₂ m₃) {L A : Pwx m₁ m₂ m₃} (hL : L ≠ 0)
    (hA : polyBar L * ∏ s ∈ Δ, Dx u (Dx w (S s) / S s) = polyBar A) (hwL : width T 1 L < 1)
    (hA1 : atOne A = 0) :
    ∏ s ∈ Δ, Dx u (Dx w (S s) / S s) = 0 := by
  classical
  by_cases hA0 : A = 0
  · rw [hA0] at hA
    have : polyBar (0 : Pwx m₁ m₂ m₃) = 0 := by simp [polyBar]
    rw [this] at hA
    exact (mul_eq_zero.1 hA).resolve_left (polyBar_ne_zero hL)
  exfalso
  set P : Pwx m₁ m₂ m₃ := (X (some u) * X (some w)) ^ Δ.card * A
  have hX : (X (some u) * X (some w) : Pwx m₁ m₂ m₃) ^ Δ.card ≠ 0 :=
    pow_ne_zero _ (mul_ne_zero (X_ne_zero _) (X_ne_zero _))
  have hP : P ≠ 0 := mul_ne_zero hX hA0
  have hPL : polyBar P = polyBar L * ∏ s ∈ Δ, (xBar u * xBar w * Dx u (Dx w (S s) / S s)) := by
    have hx : polyBar (X (some u) * X (some w) : Pwx m₁ m₂ m₃) = xBar u * xBar w := polyBar_mul _ _
    rw [polyBar_mul, polyBar_pow, hx, ← hA, Finset.prod_mul_distrib, Finset.prod_const]; ring
  have h₀ := mu_le_of_integral hDx one_ne_zero T.startOf Δ S hS u w hL hP hPL
  have h₁ := mu_le_of_integral hDx (neg_ne_zero.2 one_ne_zero) (fun a => -T.endOf a) Δ S hS u w hL
    hP hPL
  have hwin : InWin (lo T 1) (hi T 1) (lowW (lo T 1) L hL) (topWeight (hi T 1) L hL) P :=
    fun s hs => ⟨lowW_le_of_mu T hP hL h₀ s hs, topW_le_of_mu T hP hL h₁ s hs⟩
  apply hP
  refine eq_zero_of_inWin T 1 hwin ?_ ?_
  · rw [← width_eq T 1 hL]; exact hwL
  · rw [atOne_eq, map_mul, ← atOne_eq A, hA1, mul_zero]

end S45

end Circle
