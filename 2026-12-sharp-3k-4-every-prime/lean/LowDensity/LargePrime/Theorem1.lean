/-
Theorem 1 and Corollary 2 of `largeprime/T63-fourier.md`:
for every extremal failure `(A, B, C)` in `ZMod p` with `|A| ≤ |B| ≤ |C|` and `R = r + 3 ≥ 12`,
  `p K(a, b, r) ≤ Q₀(a, b, r) + b² s² / 50`,
at every prime, with no limits.  Corollary 2: on the box `R ≥ 3000`, `b ≤ (1 + 1/3000) R` this
gives `p < (63/4) R`.
-/
import LowDensity.LargePrime.Poly
import LowDensity.LargePrime.Fourier
import LowDensity.LargePrime.Summation
import LowDensity.LargePrime.Inputs63
import LowDensity.VosperNeg
import LowDensity.Int.Main

open Finset
open scoped Pointwise

namespace LowDensity

variable {p : ℕ} [Fact p.Prime]

/-- Lemma 5 of T63-fourier (the overlap side): `∑_t E(t) ≥ Λ(a, b, r)`. -/
theorem Extremal.overlap_side {A B C : Finset (ZMod p)} (h : Extremal A B C) (P : Prop211 p)
    (hab : A.card ≤ B.card) (hbc : B.card ≤ C.card) (hR : 12 ≤ trioR A B C + 3) :
    lam63 A.card B.card (trioR A B C) ≤
      ∑ t : ZMod p, ((ovl (A + B) t : ℝ) ^ 2 + 2 * ovl (A + B) t * ((ovl A t : ℝ) + ovl B t)
        - 6 * ((ovl A t : ℝ) ^ 2 + (ovl B t : ℝ) ^ 2) - 3 * ((ovl A t : ℝ) - ovl B t) ^ 2) := by
  obtain ⟨hAne, hBne, hCne, hav, cA, cB, cC⟩ := h.bad.1
  have dA := delta_nonneg (trioR A B C) A B C
  have hcard := h.card_add
  have hac : A.card ≤ C.card := hab.trans hbc
  have hsw : trioR B A C = trioR A B C := by unfold trioR; ring
  have hRa : ((trioR A B C : ℤ) : ℝ) + 3 ≤ (A.card : ℝ) := by
    have : trioR A B C + 3 ≤ (A.card : ℤ) := by linarith
    exact_mod_cast this
  have hR12 : (12 : ℝ) ≤ (trioR A B C : ℝ) + 3 := by exact_mod_cast hR
  have habR : (A.card : ℝ) ≤ B.card := by exact_mod_cast hab
  have hs : ((A + B).card : ℝ) = A.card + B.card + trioR A B C := by exact_mod_cast hcard
  have key := summation_bound A B hAne hBne ((A.card : ℝ) - 3) ((trioR A B C : ℝ) + 3)
    (3 * ((B.card : ℝ) - A.card + trioR A B C)) (by linarith) (by linarith) (by linarith)
    (fun t ht => by
      have h1 := h.overlap_le P hac t ht
      have h2 := h.swap.overlap_le P hbc t ht
      rw [hsw] at h2
      have h1' : ((ovl A t : ℤ) : ℝ) ≤ ((trioR A B C + 3 : ℤ) : ℝ) := by exact_mod_cast h1
      have h2' : ((ovl B t : ℤ) : ℝ) ≤ ((trioR A B C + 3 : ℤ) : ℝ) := by exact_mod_cast h2
      push_cast at h1' h2'
      exact ⟨h1', h2'⟩)
    (fun t ht hpos => by
      rcases le_total (ovl A t) (ovl B t) with hle | hle
      · have hB : 0 < ovl B t := by omega
        have := h.ovl_add_ge_B P hbc t ht hB
        have hm : max (ovl A t : ℝ) (ovl B t) = ovl B t := max_eq_right (by exact_mod_cast hle)
        rw [hm]; linarith
      · have hA : 0 < ovl A t := by omega
        have := h.ovl_add_ge_A P hac t ht hA
        have hm : max (ovl A t : ℝ) (ovl B t) = ovl A t := max_eq_left (by exact_mod_cast hle)
        rw [hm]; linarith)
    (h.card_SS_le P hab)
  refine le_trans (le_of_eq ?_) key
  unfold lam63
  rw [hs]
  ring

set_option maxHeartbeats 2000000 in
/-- Theorem 1 of T63-fourier. -/
theorem Extremal.theorem1 {A B C : Finset (ZMod p)} (h : Extremal A B C)
    (hab : A.card ≤ B.card) (hbc : B.card ≤ C.card) (hR : 12 ≤ trioR A B C + 3) :
    (p : ℝ) * K63 A.card B.card (trioR A B C) ≤
      Q63 A.card B.card (trioR A B C) + 1 / 50 * (B.card : ℝ) ^ 2 * ((A + B).card : ℝ) ^ 2 := by
  classical
  have P : Prop211 p := prop211_of_published' (prop211Published_of_int intThreeKFour)
  obtain ⟨hAne, hBne, hCne, hav, cA, cB, cC⟩ := h.bad.1
  have dA := delta_nonneg (trioR A B C) A B C
  have dB := delta_nonneg (trioR A B C) B A C
  have hr0 : 0 ≤ trioR A B C := h.bad.zero_le_trioR
  have hcard := h.card_add
  -- real-valued sizes
  have hs : ((A + B).card : ℝ) = A.card + B.card + trioR A B C := by exact_mod_cast hcard
  have hRa : (trioR A B C : ℝ) + 3 ≤ (A.card : ℝ) := by
    have : trioR A B C + 3 ≤ (A.card : ℤ) := by linarith
    exact_mod_cast this
  have hRb : (trioR A B C : ℝ) + 3 ≤ (B.card : ℝ) := by
    have : trioR A B C + 3 ≤ (B.card : ℤ) := by linarith
    exact_mod_cast this
  have hr0' : (0 : ℝ) ≤ (trioR A B C : ℝ) := by exact_mod_cast hr0
  have habR : (A.card : ℝ) ≤ B.card := by exact_mod_cast hab
  have hp0 : (0 : ℝ) ≤ (p : ℝ) := Nat.cast_nonneg p
  set a : ℝ := (A.card : ℝ) with ha_def
  set b : ℝ := (B.card : ℝ) with hb_def
  set r : ℝ := (trioR A B C : ℝ) with hr_def
  set s : ℝ := ((A + B).card : ℝ) with hs_def
  -- the frequency sums
  set sk : ZMod p → ℝ := fun k => ‖fhat (A + B) k‖ with hsk
  set xk : ZMod p → ℝ := fun k => ‖fhat A k‖ with hxk
  set zk : ZMod p → ℝ := fun k => ‖fhat B k‖ with hzk
  set Re3 : ZMod p → ℝ := fun k => (fhat A k * fhat B k * (starRingEnd ℂ) (fhat (A + B) k)).re
    with hRe3
  set T : ZMod p → ℝ := fun k => sk k ^ 4 + 2 * sk k ^ 2 * (xk k ^ 2 + zk k ^ 2)
    - 6 * (xk k ^ 4 + zk k ^ 4) - 3 * (xk k ^ 2 - zk k ^ 2) ^ 2 + 13 / 2 * b * Re3 k
    - 9 / 2 * b ^ 2 * sk k ^ 2 with hT
  -- Step 1: the Fourier identity
  set σ : ZMod p → ℝ := fun t => (ovl (A + B) t : ℝ) with hσ
  set α : ZMod p → ℝ := fun t => (ovl A t : ℝ) with hα
  set β : ZMod p → ℝ := fun t => (ovl B t : ℝ) with hβ
  have e1 := sum_fhat_sq_mul (A + B) (A + B)
  have e2 := sum_fhat_sq_mul (A + B) A
  have e3 := sum_fhat_sq_mul (A + B) B
  have e4 := sum_fhat_sq_mul A A
  have e5 := sum_fhat_sq_mul B B
  have e6 := sum_fhat_sq_mul A B
  have e7 := sum_fhat_triple A B (A + B) (Finset.Subset.refl _)
  have e8 := sum_fhat_sq (A + B)
  have hsumT : ∑ k : ZMod p, T k =
      ∑ k : ZMod p, sk k ^ 2 * sk k ^ 2 + 2 * ∑ k : ZMod p, sk k ^ 2 * xk k ^ 2
      + 2 * ∑ k : ZMod p, sk k ^ 2 * zk k ^ 2 - 9 * ∑ k : ZMod p, xk k ^ 2 * xk k ^ 2
      - 9 * ∑ k : ZMod p, zk k ^ 2 * zk k ^ 2 + 6 * ∑ k : ZMod p, xk k ^ 2 * zk k ^ 2
      + 13 / 2 * b * ∑ k : ZMod p, Re3 k - 9 / 2 * b ^ 2 * ∑ k : ZMod p, sk k ^ 2 := by
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl (fun k _ => by simp only [hT]; ring)
  set E : ZMod p → ℝ := fun t => σ t ^ 2 + 2 * σ t * (α t + β t) - 6 * (α t ^ 2 + β t ^ 2)
    - 3 * (α t - β t) ^ 2 with hE
  have hsumE : ∑ t : ZMod p, E t =
      ∑ t : ZMod p, σ t * σ t + 2 * ∑ t : ZMod p, σ t * α t + 2 * ∑ t : ZMod p, σ t * β t
      - 9 * ∑ t : ZMod p, α t * α t - 9 * ∑ t : ZMod p, β t * β t
      + 6 * ∑ t : ZMod p, α t * β t := by
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl (fun t _ => by simp only [hE]; ring)
  have hFourier : ∑ k : ZMod p, T k =
      (p : ℝ) * (∑ t : ZMod p, E t + 13 / 2 * a * b ^ 2 - 9 / 2 * b ^ 2 * s) := by
    rw [hsumT, hsumE]
    simp only [hsk, hxk, hzk, hRe3, hσ, hα, hβ]
    rw [e1, e2, e3, e4, e5, e6, e7, e8]
    ring
  -- Step 2: the overlap side
  have hLam : lam63 a b r ≤ ∑ t : ZMod p, E t := h.overlap_side P hab hbc hR
  -- Step 3: the per-frequency bound
  have hfreq : ∀ k : ZMod p, k ≠ 0 → T k + 1 / 50 * b ^ 2 * sk k ^ 2 ≤ 0 := by
    intro k hk
    have hx0 : 0 ≤ xk k := norm_nonneg _
    have hz0 : 0 ≤ zk k := norm_nonneg _
    have hs0 : 0 ≤ sk k := norm_nonneg _
    have hxa : xk k ≤ a := norm_fhat_le A k
    have hzb : zk k ≤ b := norm_fhat_le B k
    have hb0 : 0 < b := by linarith
    have hRe : Re3 k ≤ sk k * xk k * zk k := by
      simp only [hRe3, hsk, hxk, hzk]
      refine (Complex.re_le_norm _).trans (le_of_eq ?_)
      rw [norm_mul, norm_mul, Complex.norm_conj]
      ring
    have hTQ : T k ≤ sk k ^ 4 + 2 * sk k ^ 2 * (xk k ^ 2 + zk k ^ 2)
        - 6 * (xk k ^ 4 + zk k ^ 4) - 3 * (xk k ^ 2 - zk k ^ 2) ^ 2
        + 13 / 2 * b * sk k * xk k * zk k - 9 / 2 * b ^ 2 * sk k ^ 2 := by
      simp only [hT]
      nlinarith [mul_le_mul_of_nonneg_left hRe (by linarith : (0 : ℝ) ≤ 13 / 2 * b)]
    rcases h.zero_mem_hull P k hk with ⟨ν, hν, h0⟩ | ⟨ν, hν, h0⟩
    · -- weights on `B`: `|Ŝ| + |Â| ≤ s - a = b + r`
      have hom := omitted_points k A B (A + B) (fun x hx y hy => Finset.add_mem_add hx hy) ν hν h0
      have hdom : sk k + xk k ≤ 2 * b := by
        simp only [hsk, hxk]; rw [← hs_def, ← ha_def] at hom; linarith
      have := poly_margin b (sk k) (xk k) (zk k) hb0 hx0 (by linarith) hz0 hzb hs0 hdom
      linarith
    · -- weights on `A`: `|Ŝ| + |B̂| ≤ s - b = a + r`
      have hom := omitted_points k B A (A + B)
        (fun y hy x hx => by rw [add_comm y x]; exact Finset.add_mem_add hx hy) ν hν h0
      have hdom : sk k + zk k ≤ 2 * b := by
        simp only [hsk, hzk]; rw [← hs_def, ← hb_def] at hom; linarith
      have := poly_margin b (sk k) (zk k) (xk k) hb0 hz0 hzb hx0 (by linarith) hs0 hdom
      have hsym : sk k ^ 4 + 2 * sk k ^ 2 * (zk k ^ 2 + xk k ^ 2) - 6 * (zk k ^ 4 + xk k ^ 4)
          - 3 * (zk k ^ 2 - xk k ^ 2) ^ 2 + 13 / 2 * b * sk k * zk k * xk k - 9 / 2 * b ^ 2 * sk k ^ 2
          = sk k ^ 4 + 2 * sk k ^ 2 * (xk k ^ 2 + zk k ^ 2) - 6 * (xk k ^ 4 + zk k ^ 4)
          - 3 * (xk k ^ 2 - zk k ^ 2) ^ 2 + 13 / 2 * b * sk k * xk k * zk k
          - 9 / 2 * b ^ 2 * sk k ^ 2 := by ring
      linarith
  -- Step 4: the frequency `0`
  have hzero : T 0 + 1 / 50 * b ^ 2 * sk 0 ^ 2 = Q63 a b r + 1 / 50 * b ^ 2 * s ^ 2 := by
    have h1 : sk 0 = s := by simp only [hsk, fhat_zero, Complex.norm_natCast, hs_def]
    have h2 : xk 0 = a := by simp only [hxk, fhat_zero, Complex.norm_natCast, ha_def]
    have h3 : zk 0 = b := by simp only [hzk, fhat_zero, Complex.norm_natCast, hb_def]
    have h4 : Re3 0 = a * b * s := by
      simp only [hRe3, fhat_zero, map_natCast, ha_def, hb_def, hs_def]
      rw [show ((A.card : ℂ) * (B.card : ℂ) * ((A + B).card : ℂ)) =
        (((A.card : ℝ) * B.card * (A + B).card : ℝ) : ℂ) by push_cast; ring, Complex.ofReal_re]
    simp only [hT, h1, h2, h3, h4]
    unfold Q63
    rw [hs]
    ring
  -- Step 5: summing over frequencies
  have hsum_le : ∑ k : ZMod p, (T k + 1 / 50 * b ^ 2 * sk k ^ 2) ≤
      Q63 a b r + 1 / 50 * b ^ 2 * s ^ 2 := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : ZMod p)), hzero]
    have : ∑ k ∈ (Finset.univ : Finset (ZMod p)).erase 0, (T k + 1 / 50 * b ^ 2 * sk k ^ 2) ≤ 0 :=
      Finset.sum_nonpos (fun k hk => hfreq k (Finset.ne_of_mem_erase hk))
    linarith
  have hsum_eq : ∑ k : ZMod p, (T k + 1 / 50 * b ^ 2 * sk k ^ 2) =
      ∑ k : ZMod p, T k + 1 / 50 * b ^ 2 * ((p : ℝ) * s) := by
    rw [Finset.sum_add_distrib, ← Finset.mul_sum]
    simp only [hsk]
    rw [e8]
  -- Step 6: conclusion
  have hK : K63 a b r = lam63 a b r + 13 / 2 * a * b ^ 2 - (9 / 2 - 1 / 50) * b ^ 2 * s := by
    unfold K63; rw [hs]
  rw [hK]
  have hpL := mul_le_mul_of_nonneg_left hLam hp0
  have hexp : (p : ℝ) * (lam63 a b r + 13 / 2 * a * b ^ 2 - (9 / 2 - 1 / 50) * b ^ 2 * s) =
      (p : ℝ) * lam63 a b r + (p : ℝ) * (13 / 2 * a * b ^ 2 - 9 / 2 * b ^ 2 * s)
        + 1 / 50 * b ^ 2 * ((p : ℝ) * s) := by ring
  have hexp2 : (p : ℝ) * (∑ t : ZMod p, E t + 13 / 2 * a * b ^ 2 - 9 / 2 * b ^ 2 * s) =
      (p : ℝ) * ∑ t : ZMod p, E t + (p : ℝ) * (13 / 2 * a * b ^ 2 - 9 / 2 * b ^ 2 * s) := by ring
  rw [hexp]
  linarith [hsum_le, hsum_eq, hFourier, hpL, hexp2]

/-- Corollary 2 of T63-fourier on the box used by (T63). -/
theorem Extremal.cor2 {A B C : Finset (ZMod p)} (h : Extremal A B C)
    (hab : A.card ≤ B.card) (hbc : B.card ≤ C.card) (hR : 3000 ≤ trioR A B C + 3)
    (hb : 3000 * (B.card : ℝ) ≤ 3001 * ((trioR A B C : ℝ) + 3)) :
    (p : ℝ) < 63 / 4 * ((trioR A B C : ℝ) + 3) := by
  have h1 := h.theorem1 hab hbc (by linarith)
  obtain ⟨hAne, hBne, hCne, hav, cA, cB, cC⟩ := h.bad.1
  have dA := delta_nonneg (trioR A B C) A B C
  have hRa : (trioR A B C : ℝ) + 3 ≤ (A.card : ℝ) := by
    have : trioR A B C + 3 ≤ (A.card : ℤ) := by linarith
    exact_mod_cast this
  have hR' : (3000 : ℝ) ≤ (trioR A B C : ℝ) + 3 := by exact_mod_cast hR
  have habR : (A.card : ℝ) ≤ B.card := by exact_mod_cast hab
  have hs : ((A + B).card : ℝ) = A.card + B.card + trioR A B C := by exact_mod_cast h.card_add
  obtain ⟨hKpos, hlt⟩ := cor2_box (A.card : ℝ) (B.card : ℝ) ((trioR A B C : ℝ) + 3) hR' hRa habR hb
  have e : (trioR A B C : ℝ) + 3 - 3 = (trioR A B C : ℝ) := by ring
  rw [e] at hKpos hlt
  rw [hs] at h1
  have h2 : (p : ℝ) * K63 A.card B.card (trioR A B C) <
      63 / 4 * ((trioR A B C : ℝ) + 3) * K63 A.card B.card (trioR A B C) := by
    have e2 : (A.card : ℝ) + B.card + ((trioR A B C : ℝ)) =
        (A.card : ℝ) + B.card + ((trioR A B C : ℝ) + 3 - 3) := by ring
    rw [e2, e] at h1
    linarith
  exact lt_of_mul_lt_mul_right h2 hKpos.le

end LowDensity
