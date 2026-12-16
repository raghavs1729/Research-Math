/-
Fixed-size Fourier bounds: one-dimensional certificates at the actual parameter point.

For an extremal failure with sorted sizes `|A| = a ≤ |B| = b ≤ |C|` and excess `r`, the core
`Extremal.coreG` (MainZ.lean) needs its numeric certificate only at the point
`(u, t, w) = (1/a, b/a, 1 - (r+3)/a)` and for real `z ∈ [2 - 1/a, σ²/t]` (with `cLow ≤ 1`).
Here that certificate is a list of consecutive rational `z`-boxes `[z₀, z₁], [z₁, z₂], …` with
`z₀ = 2 - 1/a` and `z t > σ²` past the last one; on each box the project's checker `mainCheck4`
(Certificate4.lean: degree 4 with `innerMass3`, then degree 3 with `innerMassDeg3`) is run with
degenerate `u`, `t`, `w` intervals.  Its soundness is `main_soundZ` (CertificateZ.lean).
The checks are evaluated by the kernel (`decide +kernel`) in the files `FourierR0.lean`, …,
`FourierR3.lean` (one per excess); `FourierSizes.lean` collects the bounds in one statement.

Spectral ratio: `Cert.qFull` for `r ≥ 1` (as `Extremal.dense_lt4_of_one_le`), `Cert.qBasic` for
`r = 0` (as `Extremal.dense_lt_zero`); at a rational point both are rationals (`qFullQ`, `qBasicQ`).
Both cases go through `Extremal.coreG` (for `r ≥ 1` the project itself uses `Extremal.core4`, whose
certificate hypothesis is the domain statement `CertFor4`; `coreG` takes it pointwise), and
`Prop211 p` is supplied unconditionally as in `trio_lowDensity_unconditional`.
-/
import LowDensity.MainZ

open Finset
open scoped Pointwise

namespace LowDensity.SmallExcess

open LowDensity.Cert

variable {p : ℕ} [Fact p.Prime]

/-! ## The checker -/

/-- `mainCheck4` on the box `{u} × {t} × {w} × [zl, zh]`; `side = true`: `(y, v) = (t, 1)`. -/
def ptCheck (K q u t w : ℚ) (side : Bool) (zl zh : ℚ) : Bool :=
  if side then mainCheck4 K q u u t t w w zl zh t t 1 1
  else mainCheck4 K q u u t t w w zl zh 1 1 t t

/-- The boxes `[zl, z₁], [z₁, z₂], …, [z_{n-1}, z_n]` all pass, and `σ² < z_n t`. -/
def ptCover (K q u t w : ℚ) (side : Bool) : ℚ → List ℚ → Bool
  | zl, [] => decide ((2 + t - w - 3 * u) * (2 + t - w - 3 * u) < zl * t)
  | zl, zh :: rest => ptCheck K q u t w side zl zh && ptCover K q u t w side zh rest

/-- The rational point `(1/a, b/a, 1 - (r+3)/a)`. -/
def uQ (a : ℕ) : ℚ := 1 / a
def tQ (a b : ℕ) : ℚ := b / a
def wQ (a : ℕ) (r : ℤ) : ℚ := 1 - (r + 3) / a

/-- `qFull` and `qBasic` at a rational point. -/
def qFullQ (u t w : ℚ) : ℚ := 1 - mQ t / (2 + t - w - 3 * u)
def qBasicQ (u t w : ℚ) : ℚ := 1 - 1 / (2 + t - w - 3 * u)

/-- The certificate for sizes `(a, b)`, excess `r`, constant `K` (`K (r+3)` is the bound on `p`),
spectral ratio `qFull`, and one side. -/
def certFull (K : ℚ) (a b : ℕ) (r : ℤ) (side : Bool) (zs : List ℚ) : Bool :=
  ptCover K (qFullQ (uQ a) (tQ a b) (wQ a r)) (uQ a) (tQ a b) (wQ a r) side (2 - uQ a) zs

/-- The same with the basic spectral ratio `qBasic` (used for `r = 0`). -/
def certBasic (K : ℚ) (a b : ℕ) (r : ℤ) (side : Bool) (zs : List ℚ) : Bool :=
  ptCover K (qBasicQ (uQ a) (tQ a b) (wQ a r)) (uQ a) (tQ a b) (wQ a r) side (2 - uQ a) zs

/-! ## Soundness -/

theorem ptCheck_sound {K q u t w zl zh : ℚ} {side : Bool} (h : ptCheck K q u t w side zl zh = true)
    (hK : (0 : ℝ) < K) {qr : ℝ} (hq0 : 0 < qr) (hqq : qr ≤ q) (hq1 : (q : ℝ) ≤ 1)
    (hu0 : (0 : ℝ) < u) (hu3 : (u : ℝ) ≤ 1 / 3) (ht1 : (1 : ℝ) ≤ t) (ht2 : (t : ℝ) ≤ 2)
    (hw0 : (0 : ℝ) ≤ w) (hρ : (0 : ℝ) ≤ 1 - w - 2 * u)
    (hσ1 : 1 < sig u t w) (hσt : (t : ℝ) < sig u t w)
    {z : ℝ} (hz1 : (zl : ℝ) ≤ z) (hz2 : z ≤ zh) (hzge : 2 - (u : ℝ) ≤ z)
    (hzle : z * t ≤ sig u t w ^ 2) (hc : cLow side u t w z ≤ 1) :
    Refutes3 K qr side u t w z ∨ RefutesDeg3 K qr side u t w z := by
  have hq : ((2 + t - w - 3 * u : ℚ) : ℝ) ≥ sig u t w → 0 < qr ∧ qr ≤ q ∧ (q : ℝ) ≤ 1 :=
    fun _ => ⟨hq0, hqq, hq1⟩
  cases side
  · simp only [ptCheck, Bool.false_eq_true, ite_false] at h
    exact (main_soundZ (y := 1) (v := t) h hK hu0 hu3 ht1 ht2 hw0 hρ hσ1 hzge hzle
      le_rfl le_rfl le_rfl le_rfl le_rfl le_rfl hz1 hz2 (by simp) (by simp) le_rfl le_rfl
      (by simp) ht1 hc hq hσt).imp refutes3_false refutesD_false
  · simp only [ptCheck, ite_true] at h
    exact (main_soundZ (y := t) (v := 1) h hK hu0 hu3 ht1 ht2 hw0 hρ hσ1 hzge hzle
      le_rfl le_rfl le_rfl le_rfl le_rfl le_rfl hz1 hz2 le_rfl le_rfl (by simp) (by simp)
      ht1 (by simp) hc hq hσ1).imp refutes3_true refutesD_true

theorem ptCover_sound {K q u t w : ℚ} {side : Bool}
    (hK : (0 : ℝ) < K) {qr : ℝ} (hq0 : 0 < qr) (hqq : qr ≤ q) (hq1 : (q : ℝ) ≤ 1)
    (hu0 : (0 : ℝ) < u) (hu3 : (u : ℝ) ≤ 1 / 3) (ht1 : (1 : ℝ) ≤ t) (ht2 : (t : ℝ) ≤ 2)
    (hw0 : (0 : ℝ) ≤ w) (hρ : (0 : ℝ) ≤ 1 - w - 2 * u)
    (hσ1 : 1 < sig u t w) (hσt : (t : ℝ) < sig u t w) :
    ∀ (zs : List ℚ) (zl : ℚ), ptCover K q u t w side zl zs = true →
    ∀ z : ℝ, (zl : ℝ) ≤ z → 2 - (u : ℝ) ≤ z → z * t ≤ sig u t w ^ 2 →
      cLow side u t w z ≤ 1 →
      Refutes3 K qr side u t w z ∨ RefutesDeg3 K qr side u t w z
  | [], zl, h, z, hz1, _, hzle, _ => by
    exfalso
    simp only [ptCover, decide_eq_true_eq] at h
    have h' := (Rat.cast_lt (K := ℝ)).2 h
    push_cast at h'
    have hzt : (zl : ℝ) * t ≤ z * t := mul_le_mul_of_nonneg_right hz1 (by linarith)
    unfold sig at hzle
    nlinarith
  | zh :: rest, zl, h, z, hz1, hzge, hzle, hc => by
    simp only [ptCover, Bool.and_eq_true] at h
    rcases le_total z zh with hz2 | hz2
    · exact ptCheck_sound h.1 hK hq0 hqq hq1 hu0 hu3 ht1 ht2 hw0 hρ hσ1 hσt hz1 hz2 hzge hzle hc
    · exact ptCover_sound hK hq0 hqq hq1 hu0 hu3 ht1 ht2 hw0 hρ hσ1 hσt rest zh h.2 z hz2 hzge
        hzle hc

theorem uQ_cast (a : ℕ) : ((uQ a : ℚ) : ℝ) = 1 / (a : ℝ) := by unfold uQ; push_cast; ring
theorem tQ_cast (a b : ℕ) : ((tQ a b : ℚ) : ℝ) = (b : ℝ) / a := by unfold tQ; push_cast; ring
theorem wQ_cast (a : ℕ) (r : ℤ) : ((wQ a r : ℚ) : ℝ) = 1 - ((r : ℝ) + 3) / a := by
  unfold wQ; push_cast; ring

theorem sig_cast (u t w : ℚ) : sig (u : ℝ) t w = ((2 + t - w - 3 * u : ℚ) : ℝ) := by
  unfold sig; push_cast; ring

theorem qFull_cast (u t w : ℚ) : qFull (u : ℝ) t w = ((qFullQ u t w : ℚ) : ℝ) := by
  unfold qFullQ
  rw [Rat.cast_sub, Rat.cast_div, Rat.cast_one, mQ_cast, ← sig_cast]
  rfl

theorem qBasic_cast (u t w : ℚ) : qBasic (u : ℝ) t w = ((qBasicQ u t w : ℚ) : ℝ) := by
  unfold qBasicQ
  rw [Rat.cast_sub, Rat.cast_div, Rat.cast_one, ← sig_cast]
  rfl

/-- The pointwise certificate hypothesis of `Extremal.coreG`, from a passing cover. -/
theorem hC_of_cover {K : ℚ} (hK : 0 < K) {a b : ℕ} {r : ℤ} (hr0 : 0 ≤ r) (hra : r + 3 ≤ a)
    (hab : a ≤ b) (hb2 : b ≤ 2 * a) {q : ℚ} {qr : ℝ} (hq0 : 0 < qr) (hqq : qr = q)
    (hq1 : qr < 1) {side : Bool} {zs : List ℚ}
    (hcov : ptCover K q (uQ a) (tQ a b) (wQ a r) side (2 - uQ a) zs = true) :
    ∀ z : ℝ, 2 - 1 / (a : ℝ) ≤ z →
      z * ((b : ℝ) / a) ≤ sig (1 / a) (b / a) (1 - ((r : ℝ) + 3) / a) ^ 2 →
      cLow side (1 / a) (b / a) (1 - ((r : ℝ) + 3) / a) z ≤ 1 →
      Refutes3 K qr side (1 / a) (b / a) (1 - ((r : ℝ) + 3) / a) z ∨
      RefutesDeg3 K qr side (1 / a) (b / a) (1 - ((r : ℝ) + 3) / a) z := by
  have haR : (r : ℝ) + 3 ≤ (a : ℝ) := by exact_mod_cast hra
  have hr0R : (0 : ℝ) ≤ r := by exact_mod_cast hr0
  have ha3 : (3 : ℝ) ≤ a := by linarith
  have ha0 : (0 : ℝ) < a := by linarith
  have habR : (a : ℝ) ≤ b := by exact_mod_cast hab
  have hb2R : (b : ℝ) ≤ 2 * a := by exact_mod_cast hb2
  have hσ : sig (1 / (a : ℝ)) (b / a) (1 - ((r : ℝ) + 3) / a) = 1 + (b : ℝ) / a + (r : ℝ) / a := by
    unfold sig; field_simp; ring
  have hba : 0 < (b : ℝ) / a := div_pos (by linarith) ha0
  have hra' : 0 ≤ (r : ℝ) / a := div_nonneg hr0R ha0.le
  have hρ : 1 - (1 - ((r : ℝ) + 3) / a) - 2 * (1 / (a : ℝ)) = ((r : ℝ) + 1) / a := by
    field_simp; ring
  have e2 : ((2 - uQ a : ℚ) : ℝ) = 2 - 1 / (a : ℝ) := by
    rw [Rat.cast_sub, uQ_cast]; norm_num
  intro z hz1 hz2 hc
  have H := ptCover_sound (K := K) (q := q) (u := uQ a) (t := tQ a b) (w := wQ a r)
    (side := side) (qr := qr) (by exact_mod_cast hK) hq0 hqq.le (by rw [← hqq]; exact hq1.le)
    (by rw [uQ_cast]; positivity)
    (by rw [uQ_cast]; exact one_div_le_one_div_of_le (by norm_num) ha3)
    (by rw [tQ_cast]; exact (one_le_div ha0).2 habR)
    (by rw [tQ_cast]; exact (div_le_iff₀ ha0).2 hb2R)
    (by rw [wQ_cast]; have := (div_le_one ha0).2 haR; linarith)
    (by rw [wQ_cast, uQ_cast, hρ]; positivity)
    (by rw [uQ_cast, tQ_cast, wQ_cast, hσ]; linarith)
    (by rw [uQ_cast, tQ_cast, wQ_cast, hσ]; linarith)
    zs (2 - uQ a) hcov
  rw [uQ_cast, tQ_cast, wQ_cast, e2] at H
  exact H z hz1 hz1 hz2 hc

/-! ## Assembly -/

/-- `Extremal.dense_lt_zero` / `Extremal.dense_lt4` with the domain certificate replaced by the
certificate at the actual point, for a spectral ratio `qf` whose value there is the rational
`q`. -/
theorem Extremal.p_lt_of_cover {A B C : Finset (ZMod p)} (h : Extremal A B C) (P : Prop211 p)
    (hab : A.card ≤ B.card) (hbc : B.card ≤ C.card) (hr0 : 0 ≤ trioR A B C)
    (qf : ℝ → ℝ → ℝ → ℝ) (q : ℚ)
    (hq0 : 0 < qf (1 / (A.card : ℝ)) ((B.card : ℝ) / A.card)
      (1 - ((trioR A B C : ℝ) + 3) / A.card))
    (hq1 : qf (1 / (A.card : ℝ)) ((B.card : ℝ) / A.card)
      (1 - ((trioR A B C : ℝ) + 3) / A.card) < 1)
    (hqq : qf (1 / (A.card : ℝ)) ((B.card : ℝ) / A.card)
      (1 - ((trioR A B C : ℝ) + 3) / A.card) = q)
    (hspec : ∀ k : ZMod p, k ≠ 0 → ‖∑ z ∈ A + B, chi k z‖ ≤
      qf (1 / (A.card : ℝ)) ((B.card : ℝ) / A.card) (1 - ((trioR A B C : ℝ) + 3) / A.card) *
        ((A + B).card : ℝ))
    {K : ℚ} (hK : 0 < K) {zsT zsF : List ℚ}
    (hcT : ptCover K q (uQ A.card) (tQ A.card B.card) (wQ A.card (trioR A B C)) true
      (2 - uQ A.card) zsT = true)
    (hcF : ptCover K q (uQ A.card) (tQ A.card B.card) (wQ A.card (trioR A B C)) false
      (2 - uQ A.card) zsF = true) :
    (p : ℝ) < K * ((trioR A B C : ℝ) + 3) := by
  have hb2 := h.card_le_two_mul P hr0 hab hbc
  have hsw : trioR B A C = trioR A B C := by unfold trioR; ring
  obtain ⟨hAne, hBne, hCne, hav, cA, cB, cC⟩ := h.bad.1
  have dA := delta_nonneg (trioR A B C) A B C
  have hra : trioR A B C + 3 ≤ (A.card : ℤ) := by linarith
  have hK' : (0 : ℝ) < (K : ℝ) := by exact_mod_cast hK
  have hCs : ∀ (side : Bool) (zs : List ℚ),
      ptCover K q (uQ A.card) (tQ A.card B.card) (wQ A.card (trioR A B C)) side
        (2 - uQ A.card) zs = true →
      ∀ z : ℝ, 2 - 1 / (A.card : ℝ) ≤ z →
        z * ((B.card : ℝ) / A.card) ≤
          sig (1 / A.card) (B.card / A.card) (1 - ((trioR A B C : ℝ) + 3) / A.card) ^ 2 →
        cLow side (1 / A.card) (B.card / A.card) (1 - ((trioR A B C : ℝ) + 3) / A.card) z ≤ 1 →
        Refutes3 K (qf (1 / (A.card : ℝ)) ((B.card : ℝ) / A.card)
            (1 - ((trioR A B C : ℝ) + 3) / A.card)) side
          (1 / A.card) (B.card / A.card) (1 - ((trioR A B C : ℝ) + 3) / A.card) z ∨
        RefutesDeg3 K (qf (1 / (A.card : ℝ)) ((B.card : ℝ) / A.card)
            (1 - ((trioR A B C : ℝ) + 3) / A.card)) side
          (1 / A.card) (B.card / A.card) (1 - ((trioR A B C : ℝ) + 3) / A.card) z :=
    fun side zs hc => hC_of_cover hK hr0 hra hab hb2 hq0 hqq hq1 hc
  by_cases hz : (B - B).card * A.card ≤ (A - A).card * B.card
  · have := h.swap.coreG (K : ℝ) hK' qf P (by rw [hsw]; exact hr0) true A.card B.card
      (Or.inl ⟨rfl, rfl, rfl⟩) hab hbc (hab.trans hbc) hz (by rw [hsw]; exact hq0)
      (by rw [hsw]; exact hq1) (by rw [hsw]; exact hCs true zsT hcT)
      (fun k hk => by rw [hsw, add_comm B A]; exact hspec k hk)
    rwa [hsw] at this
  · exact h.coreG (K : ℝ) hK' qf P hr0 false A.card B.card (Or.inr ⟨rfl, rfl, rfl⟩)
      hab (hab.trans hbc) hbc (le_of_lt (not_le.1 hz)) hq0 hq1 (hCs false zsF hcF) hspec

/-- Excess `r ≥ 1`, spectral ratio `qFull` (as in `Extremal.dense_lt4_of_one_le`). -/
theorem Extremal.p_lt_of_certFull {A B C : Finset (ZMod p)} (h : Extremal A B C)
    (hab : A.card ≤ B.card) (hbc : B.card ≤ C.card) {a b : ℕ} {r T : ℤ}
    (hr : trioR A B C = r) (ha : A.card = a) (hb : B.card = b) (hr1 : 1 ≤ r)
    {K : ℚ} (hK : 0 < K) (hKT : K * ((r : ℚ) + 3) ≤ T) {zsT zsF : List ℚ}
    (hcT : certFull K a b r true zsT = true) (hcF : certFull K a b r false zsF = true) :
    (p : ℤ) < T := by
  have P : Prop211 p := prop211_of_published' (prop211Published_of_int intThreeKFour)
  subst ha hb hr
  have hs := h.card_add
  obtain ⟨hAne, hBne, hCne, hav, cA, cB, cC⟩ := h.bad.1
  have dA := delta_nonneg (trioR A B C) A B C
  have ha4 : (4 : ℝ) ≤ (A.card : ℝ) := by
    have : (4 : ℤ) ≤ A.card := by linarith
    exact_mod_cast this
  obtain ⟨hq0, hq1, hqs⟩ := qFull_facts (A.card : ℝ) B.card (trioR A B C : ℝ) (A + B).card ha4
    (by exact_mod_cast hab) (by exact_mod_cast hr1) (by exact_mod_cast hs)
  have hspec : ∀ k : ZMod p, k ≠ 0 → ‖∑ z ∈ A + B, chi k z‖ ≤
      Cert.qFull (1 / (A.card : ℝ)) ((B.card : ℝ) / A.card)
        (1 - ((trioR A B C : ℝ) + 3) / A.card) * ((A + B).card : ℝ) := by
    intro k hk
    rw [hqs]
    have c1 := h.spectral_covariance P hr1 hab hbc k hk
    have c2 := h.spectral_t P hr1 hab hbc k hk
    rcases max_choice (17 / 16 : ℝ) (1 + ((B.card : ℝ) / A.card - 1) ^ 2 /
        (((B.card : ℝ) / A.card) ^ 2 + 2 * ((B.card : ℝ) / A.card - 1))) with hm | hm <;> rw [hm]
    · linarith
    · exact c2
  have hqq : Cert.qFull (1 / (A.card : ℝ)) ((B.card : ℝ) / A.card)
      (1 - ((trioR A B C : ℝ) + 3) / A.card) =
      ((qFullQ (uQ A.card) (tQ A.card B.card) (wQ A.card (trioR A B C)) : ℚ) : ℝ) := by
    rw [← qFull_cast, uQ_cast, tQ_cast, wQ_cast]
  have key := Extremal.p_lt_of_cover h P hab hbc (by linarith) Cert.qFull _ hq0 hq1 hqq hspec hK hcT hcF
  have hKT' : (K : ℝ) * ((trioR A B C : ℝ) + 3) ≤ (T : ℝ) := by exact_mod_cast hKT
  have : (p : ℝ) < (T : ℝ) := by linarith
  exact_mod_cast this

/-- Excess `r = 0`, spectral ratio `qBasic` (as in `Extremal.dense_lt_zero`). -/
theorem Extremal.p_lt_of_certBasic {A B C : Finset (ZMod p)} (h : Extremal A B C)
    (hab : A.card ≤ B.card) (hbc : B.card ≤ C.card) {a b : ℕ} {r T : ℤ}
    (hr : trioR A B C = r) (ha : A.card = a) (hb : B.card = b) (hr0 : 0 ≤ r)
    {K : ℚ} (hK : 0 < K) (hKT : K * ((r : ℚ) + 3) ≤ T) {zsT zsF : List ℚ}
    (hcT : certBasic K a b r true zsT = true) (hcF : certBasic K a b r false zsF = true) :
    (p : ℤ) < T := by
  have P : Prop211 p := prop211_of_published' (prop211Published_of_int intThreeKFour)
  subst ha hb hr
  have hs := h.card_add
  obtain ⟨hAne, hBne, hCne, hav, cA, cB, cC⟩ := h.bad.1
  have dA := delta_nonneg (trioR A B C) A B C
  have ha0 : (0 : ℝ) < (A.card : ℝ) := by
    have : (3 : ℤ) ≤ A.card := by linarith
    have : (3 : ℝ) ≤ (A.card : ℝ) := by exact_mod_cast this
    linarith
  obtain ⟨hq0, hq1, hqs⟩ := qBasic_facts (A.card : ℝ) B.card (trioR A B C : ℝ) (A + B).card ha0
    (by exact_mod_cast hab) (by exact_mod_cast hr0) (by exact_mod_cast hs)
  have hspec : ∀ k : ZMod p, k ≠ 0 → ‖∑ z ∈ A + B, chi k z‖ ≤
      Cert.qBasic (1 / (A.card : ℝ)) ((B.card : ℝ) / A.card)
        (1 - ((trioR A B C : ℝ) + 3) / A.card) * ((A + B).card : ℝ) := by
    intro k hk
    rw [hqs]
    exact h.spectral_basic P hab k hk
  have hqq : Cert.qBasic (1 / (A.card : ℝ)) ((B.card : ℝ) / A.card)
      (1 - ((trioR A B C : ℝ) + 3) / A.card) =
      ((qBasicQ (uQ A.card) (tQ A.card B.card) (wQ A.card (trioR A B C)) : ℚ) : ℝ) := by
    rw [← qBasic_cast, uQ_cast, tQ_cast, wQ_cast]
  have key := Extremal.p_lt_of_cover h P hab hbc hr0 Cert.qBasic _ hq0 hq1 hqq hspec hK hcT hcF
  have hKT' : (K : ℝ) * ((trioR A B C : ℝ) + 3) ≤ (T : ℝ) := by exact_mod_cast hKT
  have : (p : ℝ) < (T : ℝ) := by linarith
  exact_mod_cast this

end LowDensity.SmallExcess
