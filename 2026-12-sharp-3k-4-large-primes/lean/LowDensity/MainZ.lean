/-
The case of excess r = 0, and the unconditional low-density theorem.

For an extremal failure of excess 0 the same argument as for r ≥ 1 applies with the basic
spectral bound and the certificate on the line w = 1 - 3u (`CertificateZ.lean`); negative excess
is excluded by Vosper's theorem (`VosperNeg.lean`); Proposition 2.11 is a theorem
(`IntThreeKFour.lean`, `Int/Main.lean`).  So no hypothesis remains.
-/
import LowDensity.Main4
import LowDensity.CertificateZ
import LowDensity.Certificate4
import LowDensity.VosperNeg
import LowDensity.Int.Main

open Finset
open scoped Pointwise

namespace LowDensityLib

variable {p : ℕ} [Fact p.Prime]

set_option maxHeartbeats 1000000 in
/-- The real-variable core with the certificate supplied pointwise in `z` (so that it serves
any parameter domain): the certificate contradicts the combinatorial bounds.  Only `r ≥ 0` is
used. -/
theorem real_coreG (K₀ : ℝ) (hK₀ : 0 < K₀) (qf : ℝ → ℝ → ℝ → ℝ)
    (side : Bool)
    (a b nY nV r d m s p cnt cE cW cH cW3 cH3 α β : ℝ)
    (hcase : (side = true ∧ nY = b ∧ nV = a) ∨ (side = false ∧ nY = a ∧ nV = b))
    (hr : 0 ≤ r) (har : r + 3 ≤ a) (hab : a ≤ b)
    (hs : s = nY + nV + r)
    (hd : 2 * nY - 1 ≤ d) (hruz : d * nV ≤ s * s) (hseed : d * nV ≤ m * nY)
    (hcnt : s + (nY - 3) * (m - 1) + 2 * nV * (nV - 1) ≤ cnt) (hcnt2 : cnt ≤ s ^ 2)
    (hp : K₀ * (r + 3) ≤ p)
    (hq0 : 0 < qf (1 / a) (b / a) (1 - (r + 3) / a))
    (hq1 : qf (1 / a) (b / a) (1 - (r + 3) / a) < 1)
    (hC : ∀ z : ℝ, 2 - 1 / a ≤ z → z * (b / a) ≤ Cert.sig (1 / a) (b / a) (1 - (r + 3) / a) ^ 2 →
      Cert.cLow side (1 / a) (b / a) (1 - (r + 3) / a) z ≤ 1 →
      Cert.Refutes3 K₀ (qf (1 / a) (b / a) (1 - (r + 3) / a)) side (1 / a) (b / a) (1 - (r + 3) / a) z ∨
      Cert.RefutesDeg3 K₀ (qf (1 / a) (b / a) (1 - (r + 3) / a)) side (1 / a) (b / a) (1 - (r + 3) / a) z)
    (hα : α = 1 + (r + 1) / (nV - 1)) (hβ : β = 1 + (r + 1) / (nY - 1))
    (hE : cE ≤ β * (β * d + (s - β * nY)) + (s - β * nY))
    (hW : cW ≤ α * β * (α * β * cE + (β * (s - α * nV) + s - β * nY)) +
      (β * (s - α * nV) + s - β * nY))
    (hH : cH ≤ (β * α) ^ 4 * (d + (α * (s - β * nY) + s - α * nV) / (β * α - 1)) -
      (α * (s - β * nY) + s - α * nV) / (β * α - 1))
    (eng : ∀ c W H : ℝ, 0 ≤ c → c ≤ 1 → c * s ^ 2 ≤ cnt →
        0 < W → W < H → cW ≤ W → cH ≤ H →
        1 + (max 0 (innerMass3 (qf (1 / a) (b / a) (1 - (r + 3) / a)) c (nY / d) * H - W)) ^ 2 / (W * (H - W)) ≤
          H * (1 / p + (1 / d - 1 / p) / cheb4 (qf (1 / a) (b / a) (1 - (r + 3) / a)) ^ 2))
    (hW3 : cW3 ≤ α * β * cE + (β * (s - α * nV) + s - β * nY))
    (hH3 : cH3 ≤ (β * α) ^ 3 * (d + (α * (s - β * nY) + s - α * nV) / (β * α - 1)) -
      (α * (s - β * nY) + s - α * nV) / (β * α - 1))
    (eng3 : ∀ c W H : ℝ, 0 ≤ c → c ≤ 1 → c * s ^ 2 ≤ cnt →
        0 < W → W < H → cW3 ≤ W → cH3 ≤ H →
        1 + (max 0 (innerMassDeg3 (qf (1 / a) (b / a) (1 - (r + 3) / a)) c (nY / d) (nV / s) * H - W)) ^ 2 / (W * (H - W)) ≤
          H * (1 / p + (1 / d - 1 / p) / cheb3 (qf (1 / a) (b / a) (1 - (r + 3) / a)) ^ 2)) : False := by
  have ha : 0 < a := by linarith
  have ha0 : a ≠ 0 := ha.ne'
  obtain ⟨hy, hv, hsum, hprod, haY, haV⟩ :
      (Cert.yv side (b / a)).1 = nY / a ∧ (Cert.yv side (b / a)).2 = nV / a ∧
      nY + nV = a + b ∧ nY * nV = a * b ∧ a ≤ nY ∧ a ≤ nV := by
    rcases hcase with ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩
    · rw [h0, h1, h2]
      exact ⟨by simp [Cert.yv], by simp [Cert.yv, ha0], by ring, by ring, hab, le_refl _⟩
    · rw [h0, h1, h2]
      exact ⟨by simp [Cert.yv, ha0], by simp [Cert.yv], rfl, rfl, le_refl _, hab⟩
  have hnY : 0 < nY := by linarith
  have hnV : 0 < nV := by linarith
  have hnY1 : 0 < nY - 1 := by linarith
  have hnV1 : 0 < nV - 1 := by linarith
  have hd0 : 0 < d := by linarith
  have hs0 : 0 < s := by linarith
  have hsa : a < s := by linarith
  have hp0 : 0 < p := lt_of_lt_of_le (mul_pos hK₀ (by linarith)) hp
  have hα1 : 1 < α := by
    rw [hα]; have : 0 < (r + 1) / (nV - 1) := div_pos (by linarith) hnV1; linarith
  have hβ1 : 1 < β := by
    rw [hβ]; have : 0 < (r + 1) / (nY - 1) := div_pos (by linarith) hnY1; linarith
  have hαβ0 : 0 ≤ α * β := by nlinarith
  have hαβ1 : 1 < α * β := by nlinarith
  have hsσ : a + b + r = s := by linarith
  have hs' : s = nV + nY + r := by linarith
  -- the point
  obtain ⟨u, hu⟩ : ∃ u : ℝ, u = 1 / a := ⟨_, rfl⟩
  obtain ⟨t, ht⟩ : ∃ t : ℝ, t = b / a := ⟨_, rfl⟩
  obtain ⟨w, hw⟩ : ∃ w : ℝ, w = 1 - (r + 3) / a := ⟨_, rfl⟩
  obtain ⟨z, hz⟩ : ∃ z : ℝ, z = d / nY := ⟨_, rfl⟩
  rw [← ht] at hy hv
  rw [← hu, ← ht, ← hw] at hq0 hq1 eng eng3 hC
  have hsig : Cert.sig u t w = s / a := by rw [hu, ht, hw, Cert.sig_eq a b r ha0, hsσ]
  have hslY : Cert.slope u w (nY / a) = β := by
    rw [hu, hw]; exact Cert.slope_eq a nY r β ha0 hnY1.ne' hβ
  have hslV : Cert.slope u w (nV / a) = α := by
    rw [hu, hw]; exact Cert.slope_eq a nV r α ha0 hnV1.ne' hα
  have hicY : Cert.icpt u w (nY / a) (nV / a) = (s - β * nY) / a := by
    rw [hu, hw]; exact Cert.icpt_eq a nY nV r β s ha0 hnY1.ne' hβ hs
  have hicV : Cert.icpt u w (nV / a) (nY / a) = (s - α * nV) / a := by
    rw [hu, hw]; exact Cert.icpt_eq a nV nY r α s ha0 hnV1.ne' hα hs'
  have hyz : nY / a * z = d / a := by rw [hz]; field_simp
  -- domain
  have hzge : 2 - u ≤ z := by
    rw [hz, hu, le_div_iff₀ hnY]
    have : 1 ≤ nY / a := (one_le_div ha).2 haY
    have e : (2 - 1 / a) * nY = 2 * nY - nY / a := by ring
    rw [e]; linarith
  have hzle : z * t ≤ Cert.sig u t w ^ 2 := by
    rw [hsig, hz, ht]
    have e : d / nY * (b / a) = d * nV / a ^ 2 := by
      rw [div_mul_div_comm, div_eq_div_iff (by positivity) (by positivity)]
      have : d * nV * (nY * a) = d * (nY * nV) * a := by ring
      rw [this, hprod]; ring
    rw [e, div_pow, div_le_div_iff_of_pos_right (by positivity)]
    nlinarith
  -- pair probability
  have hcl : Cert.cLow side u t w z * s ^ 2 =
      (nY - 3) * (nV * z) + 2 * nV ^ 2 - nV + (r + 3) := by
    simp only [Cert.cLow, hy, hv, hsig]
    rw [hu, hw]
    field_simp
    ring
  have hzm : nV * z ≤ m := by
    rw [hz, show nV * (d / nY) = d * nV / nY by ring, div_le_iff₀ hnY]; exact hseed
  have hz0 : 0 ≤ nV * z := by rw [hz]; positivity
  have hs2 : 0 < s ^ 2 := by positivity
  have hc0 : 0 ≤ Cert.cLow side u t w z := by
    refine nonneg_of_mul_nonneg_left ?_ hs2
    rw [hcl]
    have h1 := mul_nonneg (by linarith : (0:ℝ) ≤ nY - 3) hz0
    have h2 := mul_nonneg hnV.le (by linarith : (0:ℝ) ≤ nV - 1)
    have h3 := sq_nonneg nV
    linarith
  have hcc : Cert.cLow side u t w z * s ^ 2 ≤ cnt := by
    rw [hcl]
    have h1 := mul_le_mul_of_nonneg_left hzm (by linarith : (0:ℝ) ≤ nY - 3)
    linarith
  have hc1 : Cert.cLow side u t w z ≤ 1 := by
    refine le_of_mul_le_mul_right ?_ hs2
    linarith
  have hnb : Cert.nBound K₀ side t w z = d / (K₀ * (r + 3)) := by
    unfold Cert.nBound; rw [hy, hyz, hw, show 1 - (1 - (r + 3) / a) = (r + 3) / a by ring]
    have hr3 : r + 3 ≠ 0 := by linarith
    have hK0 : K₀ ≠ 0 := hK₀.ne'
    field_simp
  have hz1 : 1 / z = nY / d := by rw [hz, one_div_div]
  -- growth chains in units of d
  have hEd : d * Cert.eE side u t w z = β * (β * d + (s - β * nY)) + (s - β * nY) := by
    simp only [Cert.eE, hy, hv, hslY, hicY, hyz]
    field_simp
    ring
  have hGd : ∀ n : ℝ, d * Cert.stepG side u t w z n =
      α * β * (d * n) + (β * (s - α * nV) + s - β * nY) := by
    intro n
    simp only [Cert.stepG, hy, hv, hslY, hslV, hicY, hicV, hyz]
    field_simp
    ring
  have step : ∀ x y c : ℝ, x ≤ y → α * β * x + c ≤ α * β * y + c := fun x y c h => by
    have := mul_le_mul_of_nonneg_left h hαβ0; linarith
  have hEle : cE ≤ d * Cert.eE side u t w z := by rw [hEd]; exact hE
  rcases hC z hzge hzle hc1 with
    ⟨W, H, hW', hH', hW0, hWH, href⟩ | ⟨W, H, hW', hH', hW0, hWH, href⟩
  · rw [hz1] at href
    have hWfin : cW ≤ d * W := by
      have h1 : d * Cert.eW side u t w z = α * β * (α * β * (d * Cert.eE side u t w z) +
          (β * (s - α * nV) + s - β * nY)) + (β * (s - α * nV) + s - β * nY) := by
        unfold Cert.eW; rw [hGd, hGd]
      calc cW ≤ _ := hW
        _ ≤ α * β * (α * β * (d * Cert.eE side u t w z) +
          (β * (s - α * nV) + s - β * nY)) + (β * (s - α * nV) + s - β * nY) :=
            step _ _ _ (step _ _ _ hEle)
        _ = d * Cert.eW side u t w z := h1.symm
        _ ≤ d * W := mul_le_mul_of_nonneg_left hW' hd0.le
    have hcst : α * (s - β * nY) + s - α * nV = β * (s - α * nV) + s - β * nY := by
      have hA : (α - 1) * (nV - 1) = r + 1 := by rw [hα]; field_simp; ring
      have hB : (β - 1) * (nY - 1) = r + 1 := by rw [hβ]; field_simp; ring
      rw [hs]; linear_combination β * hA - α * hB
    have hHfin : cH ≤ d * H := by
      have h1 : d * Cert.eH side u t w z = (β * α) ^ 4 * (d + (α * (s - β * nY) + s - α * nV) / (β * α - 1)) -
        (α * (s - β * nY) + s - α * nV) / (β * α - 1) := by
        unfold Cert.eH; rw [hGd, hGd, hGd, hGd, hcst, mul_one, mul_comm β α]
        exact (closed_form _ _ _ (by linarith)).symm
      calc cH ≤ _ := hH
        _ = d * Cert.eH side u t w z := h1.symm
        _ ≤ d * H := mul_le_mul_of_nonneg_left hH' hd0.le
    have E := eng (Cert.cLow side u t w z) (d * W) (d * H) hc0 hc1
      hcc (mul_pos hd0 hW0) (mul_lt_mul_of_pos_left hWH hd0) hWfin hHfin
    refine final_contra d p (Cert.nBound K₀ side t w z) (cheb4 (qf u t w)) W H
      (innerMass3 (qf u t w) (Cert.cLow side u t w z) (nY / d)) hd0 hp0 ?_
      (cheb4_ge_one _ hq0 hq1) hW0 hWH E href
    rw [hnb]
    exact div_le_div_of_nonneg_left hd0.le (mul_pos hK₀ (by linarith)) hp
  · have hνe : nV / a / (s / a) = nV / s := by field_simp
    rw [hz1, hv, hsig, hνe] at href
    have hWfin : cW3 ≤ d * W := by
      have h1 : d * Cert.eW3 side u t w z = α * β * (d * Cert.eE side u t w z) +
          (β * (s - α * nV) + s - β * nY) := by
        unfold Cert.eW3; rw [hGd]
      calc cW3 ≤ _ := hW3
        _ ≤ α * β * (d * Cert.eE side u t w z) + (β * (s - α * nV) + s - β * nY) :=
            step _ _ _ hEle
        _ = d * Cert.eW3 side u t w z := h1.symm
        _ ≤ d * W := mul_le_mul_of_nonneg_left hW' hd0.le
    have hcst : α * (s - β * nY) + s - α * nV = β * (s - α * nV) + s - β * nY := by
      have hA : (α - 1) * (nV - 1) = r + 1 := by rw [hα]; field_simp; ring
      have hB : (β - 1) * (nY - 1) = r + 1 := by rw [hβ]; field_simp; ring
      rw [hs]; linear_combination β * hA - α * hB
    have hHfin : cH3 ≤ d * H := by
      have h1 : d * Cert.eH3 side u t w z = (β * α) ^ 3 * (d + (α * (s - β * nY) + s - α * nV) / (β * α - 1)) -
        (α * (s - β * nY) + s - α * nV) / (β * α - 1) := by
        unfold Cert.eH3; rw [hGd, hGd, hGd, hcst, mul_one, mul_comm β α]
        exact (closed_form3 _ _ _ (by linarith)).symm
      calc cH3 ≤ _ := hH3
        _ = d * Cert.eH3 side u t w z := h1.symm
        _ ≤ d * H := mul_le_mul_of_nonneg_left hH' hd0.le
    have E := eng3 (Cert.cLow side u t w z) (d * W) (d * H) hc0 hc1
      hcc (mul_pos hd0 hW0) (mul_lt_mul_of_pos_left hWH hd0) hWfin hHfin
    refine final_contra d p (Cert.nBound K₀ side t w z) (cheb3 (qf u t w)) W H
      (innerMassDeg3 (qf u t w) (Cert.cLow side u t w z) (nY / d) (nV / s)) hd0 hp0 ?_
      (cheb3_ge_one _ hq0 hq1) hW0 hWH E href
    rw [hnb]
    exact div_le_div_of_nonneg_left hd0.le (mul_pos hK₀ (by linarith)) hp

/-- The seed-independent core: `(Y, V)` is `(B, A)` (`side = true`) or `(A, B)`. -/
theorem Extremal.coreG (K₀ : ℝ) (hK₀ : 0 < K₀) (qf : ℝ → ℝ → ℝ → ℝ) {Y V C : Finset (ZMod p)} (h : Extremal Y V C) (P : Prop211 p)
    (hr0 : 0 ≤ trioR Y V C) (side : Bool) (a b : ℕ)
    (hcase : (side = true ∧ Y.card = b ∧ V.card = a) ∨ (side = false ∧ Y.card = a ∧ V.card = b))
    (hab : a ≤ b)
    (hYC : Y.card ≤ C.card) (hVC : V.card ≤ C.card)
    (hseed : (Y - Y).card * V.card ≤ (V - V).card * Y.card)
    (hq0 : 0 < qf (1 / a) (b / a) (1 - ((trioR Y V C : ℝ) + 3) / a))
    (hq1 : qf (1 / a) (b / a) (1 - ((trioR Y V C : ℝ) + 3) / a) < 1)
    (hC : ∀ z : ℝ, 2 - 1 / (a : ℝ) ≤ z → z * ((b : ℝ) / a) ≤ Cert.sig (1 / a) (b / a) (1 - ((trioR Y V C : ℝ) + 3) / a) ^ 2 →
      Cert.cLow side (1 / a) (b / a) (1 - ((trioR Y V C : ℝ) + 3) / a) z ≤ 1 →
      Cert.Refutes3 K₀ (qf (1 / a) (b / a) (1 - ((trioR Y V C : ℝ) + 3) / a)) side (1 / a) (b / a) (1 - ((trioR Y V C : ℝ) + 3) / a) z ∨
      Cert.RefutesDeg3 K₀ (qf (1 / a) (b / a) (1 - ((trioR Y V C : ℝ) + 3) / a)) side (1 / a) (b / a) (1 - ((trioR Y V C : ℝ) + 3) / a) z)
    (hspec : ∀ k : ZMod p, k ≠ 0 → ‖∑ z ∈ Y + V, chi k z‖ ≤
      qf (1 / a) (b / a) (1 - ((trioR Y V C : ℝ) + 3) / a) * ((Y + V).card : ℝ)) :
    (p : ℝ) < K₀ * ((trioR Y V C : ℝ) + 3) := by
  by_contra hcon
  rw [not_lt] at hcon
  obtain ⟨hYne, hVne, hCne, hav, cY, cV, cC⟩ := h.bad.1
  have dY := delta_nonneg (trioR Y V C) Y V C
  have dV := delta_nonneg (trioR Y V C) V Y C
  have hs := h.card_add
  have hpairs := h.pairs_ge P hVC
  have haR : trioR Y V C + 3 ≤ (a : ℤ) := by
    rcases hcase with ⟨_, h1, h2⟩ | ⟨_, h1, h2⟩
    · rw [h2] at cV; linarith
    · rw [h1] at cY; linarith
  have hpZ : (p : ℤ) = Y.card + V.card + C.card + trioR Y V C := by unfold trioR; ring
  have hY4 : (3 : ℤ) ≤ Y.card := by linarith
  have hV4 : (3 : ℤ) ≤ V.card := by linarith
  have hCD : 2 * Y.card - 1 ≤ (Y - Y).card := by
    have := ZMod.cauchy_davenport (Fact.out : p.Prime) hYne hYne.neg
    rw [← sub_eq_add_neg, Finset.card_neg] at this
    have h2 : Y.card + Y.card - 1 ≤ p := by omega
    rw [min_eq_right h2] at this
    omega
  have hruz := Finset.ruzsa_triangle_inequality_sub_add_add Y V Y
  have hD0 : (0 : ZMod p) ∈ Y - Y := by
    obtain ⟨y, hy⟩ := hYne
    exact sub_self y ▸ Finset.sub_mem_sub hy hy
  have hDE : Y - Y ⊆ (Y + V) - (Y + V) := by
    intro x hx
    obtain ⟨y1, h1, y2, h2, rfl⟩ := Finset.mem_sub.1 hx
    obtain ⟨v, hv⟩ := hVne
    rw [show y1 - y2 = (y1 + v) - (y2 + v) by ring]
    exact Finset.sub_mem_sub (Finset.add_mem_add h1 hv) (Finset.add_mem_add h2 hv)
  have hDM : (Y - Y) + (V - V) ⊆ (Y + V) - (Y + V) := by
    intro x hx
    obtain ⟨x1, hx1, x2, hx2, rfl⟩ := Finset.mem_add.1 hx
    obtain ⟨y1, h1, y2, h2, rfl⟩ := Finset.mem_sub.1 hx1
    obtain ⟨v1, h3, v2, h4, rfl⟩ := Finset.mem_sub.1 hx2
    rw [show y1 - y2 + (v1 - v2) = (y1 + v1) - (y2 + v2) by ring]
    exact Finset.sub_mem_sub (Finset.add_mem_add h1 h3) (Finset.add_mem_add h2 h4)
  -- growth
  obtain ⟨α, hα⟩ : ∃ α : ℝ, α = 1 + ((trioR Y V C : ℝ) + 1) / ((V.card : ℝ) - 1) := ⟨_, rfl⟩
  obtain ⟨β, hβ⟩ : ∃ β : ℝ, β = 1 + ((trioR Y V C : ℝ) + 1) / ((Y.card : ℝ) - 1) := ⟨_, rfl⟩
  have hpair : Growth.Pair Y V α β := by
    have := pair_cast (h.growthPair P hr0)
    push_cast at this
    rw [hα, hβ]; exact this
  have hrR : (0 : ℝ) ≤ (trioR Y V C : ℝ) := by exact_mod_cast hr0
  have hY4R : (3 : ℝ) ≤ (Y.card : ℝ) := by exact_mod_cast hY4
  have hV4R : (3 : ℝ) ≤ (V.card : ℝ) := by exact_mod_cast hV4
  have hα1 : 1 < α := by
    rw [hα]
    have : 0 < ((trioR Y V C : ℝ) + 1) / ((V.card : ℝ) - 1) :=
      div_pos (by linarith) (by linarith)
    linarith
  have hβ1 : 1 < β := by
    rw [hβ]
    have : 0 < ((trioR Y V C : ℝ) + 1) / ((Y.card : ℝ) - 1) :=
      div_pos (by linarith) (by linarith)
    linarith
  have hα0 : 0 ≤ α := by linarith
  have hβ0 : 0 ≤ β := by linarith
  have hE : (((Y + V) - (Y + V)).card : ℝ) ≤
      β * (β * (Y - Y).card + ((Y + V).card - β * Y.card)) + ((Y + V).card - β * Y.card) := by
    have s1 := hpair.add_B_le (X := Y) .left false
    have s2 := hpair.add_B_le (X := -Y + -V) (.add (.neg .left) (.neg .right)) true
    simp only [Growth.sign_true, Growth.sign_false] at s1 s2
    have e1 : -Y + -V + Y = Y + -Y + -V := by ac_rfl
    have e2 : -Y + -V + Y + V = Y + V - (Y + V) := by
      rw [sub_eq_add_neg, neg_add]; ac_rfl
    rw [e2, e1] at s2
    rw [← sub_eq_add_neg Y Y] at s1 s2
    have := mul_le_mul_of_nonneg_left s1 hβ0
    linarith
  have hW : ((((Y + V) - (Y + V)) + ((Y + V) - (Y + V))).card : ℝ) ≤
      α * β * (α * β * ((Y + V) - (Y + V)).card +
        (β * ((Y + V).card - α * V.card) + (Y + V).card - β * Y.card)) +
        (β * ((Y + V).card - α * V.card) + (Y + V).card - β * Y.card) := by
    have t1 := hpair.add_S_le hβ0 (X := Y + -(Y + V)) (.add .left (.neg (.add .left .right))) true
    have t2 := hpair.add_S_le hβ0 (X := (Y + V) + -Y + (Y + V))
      (.add (.add (.add .left .right) (.neg .left)) (.add .left .right)) false
    simp only [Growth.sign_true, Growth.sign_false, Growth.cost] at t1 t2
    have f1 : Y + -(Y + V) + V = (Y + V) - (Y + V) := by
      rw [sub_eq_add_neg]; ac_rfl
    have f2 : (Y + V) + -Y + (Y + V) + -V = Y + -(Y + V) + V + (Y + V) := by
      rw [neg_add]; ac_rfl
    have f3 : (Y + V) + -Y + (Y + V) + -V + -(Y + V) =
        ((Y + V) - (Y + V)) + ((Y + V) - (Y + V)) := by
      rw [f2, f1, add_assoc, ← sub_eq_add_neg]
    rw [f3, f2, f1] at t2
    rw [f1] at t1
    have := mul_le_mul_of_nonneg_left t1 (mul_nonneg hα0 hβ0)
    linarith
  have hH : (((Y - Y) + ((Y + V) - (Y + V)) + ((Y + V) - (Y + V))).card : ℝ) ≤
      (β * α) ^ 4 * ((Y - Y).card + (α * ((Y + V).card - β * Y.card) + (Y + V).card -
        α * V.card) / (β * α - 1)) -
      (α * ((Y + V).card - β * Y.card) + (Y + V).card - α * V.card) / (β * α - 1) := by
    have := hpair.symm.four hα0 (by nlinarith)
    simp only [Growth.correction, Growth.cost, add_comm V Y] at this
    exact this
  have hcnt2 : ((((Y + V) ×ˢ (Y + V)).filter (fun zz => zz.1 - zz.2 ∈ V - V)).card : ℝ) ≤
      ((Y + V).card : ℝ) ^ 2 := by
    have := Finset.card_filter_le ((Y + V) ×ˢ (Y + V)) (fun zz => zz.1 - zz.2 ∈ V - V)
    rw [Finset.card_product] at this
    rw [sq]; exact_mod_cast this
  have hcaseR : (side = true ∧ (Y.card : ℝ) = b ∧ (V.card : ℝ) = a) ∨
      (side = false ∧ (Y.card : ℝ) = a ∧ (V.card : ℝ) = b) := by
    rcases hcase with ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩
    · exact Or.inl ⟨h0, by exact_mod_cast h1, by exact_mod_cast h2⟩
    · exact Or.inr ⟨h0, by exact_mod_cast h1, by exact_mod_cast h2⟩
  have hCDR : 2 * (Y.card : ℝ) - 1 ≤ ((Y - Y).card : ℝ) := by
    have : (2 * Y.card : ℤ) - 1 ≤ ((Y - Y).card : ℤ) := by omega
    exact_mod_cast this
  have hW3 : ((((Y + V) - (Y + V)) + (Y + V)).card : ℝ) ≤
      α * β * ((Y + V) - (Y + V)).card +
        (β * ((Y + V).card - α * V.card) + (Y + V).card - β * Y.card) := by
    have t1 := hpair.add_S_le hβ0 (X := Y + -(Y + V)) (.add .left (.neg (.add .left .right))) true
    simp only [Growth.sign_true, Growth.cost] at t1
    have f1 : Y + -(Y + V) + V = (Y + V) - (Y + V) := by
      rw [sub_eq_add_neg]; ac_rfl
    rw [f1] at t1
    exact t1
  have hH3 : (((Y - Y) + ((Y + V) - (Y + V)) + (Y + V)).card : ℝ) ≤
      (β * α) ^ 3 * ((Y - Y).card + (α * ((Y + V).card - β * Y.card) + (Y + V).card -
        α * V.card) / (β * α - 1)) -
      (α * ((Y + V).card - β * Y.card) + (Y + V).card - α * V.card) / (β * α - 1) := by
    have := hpair.symm.word_bound hα0 (by nlinarith) [true, false, true]
    have e : Growth.word (V + Y) [true, false, true] = (Y + V) - (Y + V) + (Y + V) := by
      simp only [Growth.word, Growth.sign_true, Growth.sign_false, zero_add, add_comm V Y,
        sub_eq_add_neg]
    rw [e, ← add_assoc] at this
    simp only [Growth.correction, Growth.cost, add_comm V Y, List.length_cons, List.length_nil,
      Nat.zero_add, Nat.reduceAdd] at this
    exact this
  have hd0 : (0 : ℝ) < ((Y - Y).card : ℝ) := by linarith
  have hsR : ((Y + V).card : ℝ) = Y.card + V.card + (trioR Y V C : ℝ) := by exact_mod_cast hs
  have hs0 : (0 : ℝ) < ((Y + V).card : ℝ) := by linarith
  have hT : ∀ z ∈ Y + V, ∃ T : Finset (ZMod p), T ⊆ Y - Y ∧
      (Y.card : ℝ) / (Y - Y).card * ((Y - Y).card : ℝ) ≤ (T.card : ℝ) ∧
      ∀ d ∈ T, ∀ z' ∈ Y + V, d + z - z' ∈ (Y + V) - (Y + V) := by
    intro z hz
    obtain ⟨y0, hy0, v0, hv0, rfl⟩ := Finset.mem_add.1 hz
    refine ⟨Y.image (fun y => y - y0), ?_, ?_, ?_⟩
    · intro x hx
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hx
      exact Finset.sub_mem_sub hy hy0
    · rw [Finset.card_image_of_injective _ sub_left_injective, div_mul_cancel₀ _ hd0.ne']
    · intro x hx z' hz'
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hx
      rw [show y - y0 + (y0 + v0) - z' = (y + v0) - z' by ring]
      exact Finset.sub_mem_sub (Finset.add_mem_add hy hv0) hz'
  have hν : ∀ z' ∈ Y + V, (V.card : ℝ) / (Y + V).card * ((Y + V).card : ℝ) ≤
      (((Y + V).filter (fun z => z - z' ∈ V - V)).card : ℝ) := by
    intro z' hz'
    obtain ⟨y', hy', v', hv', rfl⟩ := Finset.mem_add.1 hz'
    rw [div_mul_cancel₀ _ hs0.ne']
    have hsub : V.image (fun v => y' + v) ⊆ (Y + V).filter (fun z => z - (y' + v') ∈ V - V) := by
      intro x hx
      obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 hx
      refine Finset.mem_filter.2 ⟨Finset.add_mem_add hy' hv, ?_⟩
      rw [show y' + v - (y' + v') = v - v' by ring]
      exact Finset.sub_mem_sub hv hv'
    have := Finset.card_le_card hsub
    rw [Finset.card_image_of_injective _ (add_right_injective y')] at this
    exact_mod_cast this
  refine real_coreG K₀ hK₀ qf side a b Y.card V.card (trioR Y V C : ℝ) (Y - Y).card (V - V).card
    (Y + V).card p (((Y + V) ×ˢ (Y + V)).filter (fun zz => zz.1 - zz.2 ∈ V - V)).card
    ((Y + V) - (Y + V)).card (((Y + V) - (Y + V)) + ((Y + V) - (Y + V))).card
    ((Y - Y) + ((Y + V) - (Y + V)) + ((Y + V) - (Y + V))).card
    (((Y + V) - (Y + V)) + (Y + V)).card ((Y - Y) + ((Y + V) - (Y + V)) + (Y + V)).card α β hcaseR hrR
    (by exact_mod_cast haR) (by exact_mod_cast hab)
    (by exact_mod_cast hs) hCDR (by exact_mod_cast hruz)
    (by exact_mod_cast hseed) (by exact_mod_cast hpairs) hcnt2 hcon hq0 hq1 hC
    hα hβ hE hW hH ?_ hW3 hH3 ?_
  · intro c W H hc0 hc1 hcc hW0 hWH hIn hOut
    exact engine3 (Y + V) (Y - Y) (V - V) (hYne.add hVne) hD0 hDE hDM _ hq0 hq1 hspec c hc0 hc1 hcc
      ((Y.card : ℝ) / (Y - Y).card) (by positivity) ((div_le_one hd0).2 (by linarith)) hT
      W H hW0 hWH hIn hOut
  · intro c W H hc0 hc1 hcc hW0 hWH hIn hOut
    exact engineDeg3 (Y + V) (Y - Y) (V - V) (hYne.add hVne) hD0 hDE hDM _ hq0 hq1 hspec c hc0 hc1
      hcc ((V.card : ℝ) / (Y + V).card) (by positivity) ((div_le_one hs0).2 (by linarith)) hν
      ((Y.card : ℝ) / (Y - Y).card) (by positivity) ((div_le_one hd0).2 (by linarith)) hT
      W H hW0 hWH hIn hOut

theorem qBasic_facts (a b r s : ℝ) (ha : 0 < a) (hab : a ≤ b) (hr : 0 ≤ r) (hs : s = a + b + r) :
    0 < Cert.qBasic (1 / a) (b / a) (1 - (r + 3) / a) ∧
    Cert.qBasic (1 / a) (b / a) (1 - (r + 3) / a) < 1 ∧
    Cert.qBasic (1 / a) (b / a) (1 - (r + 3) / a) * s = s - a := by
  have hs0 : 0 < s := by linarith
  have hq : Cert.qBasic (1 / a) (b / a) (1 - (r + 3) / a) = 1 - a / s := by
    unfold Cert.qBasic; rw [Cert.sig_eq a b r ha.ne', ← hs, one_div_div]
  have h1 : a / s < 1 := (div_lt_one hs0).2 (by linarith)
  have h2 : 0 < a / s := div_pos ha hs0
  rw [hq]
  refine ⟨by linarith, by linarith, ?_⟩
  field_simp

/-- An extremal failure with sorted sizes and excess 0 has `p < 3 K₀`. -/
theorem Extremal.dense_lt_zero {A B C : Finset (ZMod p)} (h : Extremal A B C) (P : Prop211 p)
    (K₀ : ℕ) (hK₀ : 0 < K₀) (hC : Cert.CertZero (K₀ : ℝ))
    (hab : A.card ≤ B.card) (hbc : B.card ≤ C.card) (hr : trioR A B C = 0) :
    (p : ℝ) < K₀ * 3 := by
  have hr0 : 0 ≤ trioR A B C := hr.ge
  have hb2 := h.card_le_two_mul P hr0 hab hbc
  have hb3 := h.card_lt_three_mul P hr0 hab hbc
  have hsw : trioR B A C = trioR A B C := by unfold trioR; ring
  obtain ⟨hAne, hBne, hCne, hav, cA, cB, cC⟩ := h.bad.1
  have dA := delta_nonneg (trioR A B C) A B C
  have hs := h.card_add
  have hrR : (trioR A B C : ℝ) = 0 := by exact_mod_cast hr
  have ha3 : (3 : ℝ) ≤ (A.card : ℝ) := by
    have : (3 : ℤ) ≤ A.card := by linarith
    exact_mod_cast this
  have hb8 : (B.card : ℝ) ≤ 8 := by
    have : (B.card : ℤ) ≤ 8 := by linarith
    exact_mod_cast this
  have habR : (A.card : ℝ) ≤ (B.card : ℝ) := by exact_mod_cast hab
  have hb2R : (B.card : ℝ) ≤ 2 * (A.card : ℝ) := by exact_mod_cast hb2
  have ha0 : (0 : ℝ) < (A.card : ℝ) := by linarith
  obtain ⟨hq0, hq1, hqs⟩ := qBasic_facts (A.card : ℝ) B.card (trioR A B C : ℝ) (A + B).card ha0
    habR hrR.ge (by exact_mod_cast hs)
  have hspec : ∀ k : ZMod p, k ≠ 0 → ‖∑ z ∈ A + B, chi k z‖ ≤
      Cert.qBasic (1 / (A.card : ℝ)) ((B.card : ℝ) / A.card)
        (1 - ((trioR A B C : ℝ) + 3) / A.card) * ((A + B).card : ℝ) := by
    intro k hk
    rw [hqs]
    exact h.spectral_basic P hab k hk
  have hw : 1 - ((trioR A B C : ℝ) + 3) / (A.card : ℝ) = 1 - 3 * (1 / (A.card : ℝ)) := by
    rw [hrR]; ring
  have hCert : ∀ (side : Bool) (z : ℝ), 2 - 1 / (A.card : ℝ) ≤ z →
      z * ((B.card : ℝ) / A.card) ≤ Cert.sig (1 / (A.card : ℝ)) ((B.card : ℝ) / A.card)
        (1 - ((trioR A B C : ℝ) + 3) / A.card) ^ 2 →
      Cert.cLow side (1 / (A.card : ℝ)) ((B.card : ℝ) / A.card)
        (1 - ((trioR A B C : ℝ) + 3) / A.card) z ≤ 1 →
      Cert.Refutes3 K₀ (Cert.qBasic (1 / (A.card : ℝ)) ((B.card : ℝ) / A.card)
        (1 - ((trioR A B C : ℝ) + 3) / A.card)) side (1 / (A.card : ℝ)) ((B.card : ℝ) / A.card)
        (1 - ((trioR A B C : ℝ) + 3) / A.card) z ∨
      Cert.RefutesDeg3 K₀ (Cert.qBasic (1 / (A.card : ℝ)) ((B.card : ℝ) / A.card)
        (1 - ((trioR A B C : ℝ) + 3) / A.card)) side (1 / (A.card : ℝ)) ((B.card : ℝ) / A.card)
        (1 - ((trioR A B C : ℝ) + 3) / A.card) z := by
    intro side z h1 h2 h3
    rw [hw] at h2 h3 ⊢
    refine hC side _ _ z ⟨?_, one_div_le_one_div_of_le (by norm_num) ha3,
      (one_le_div ha0).2 habR, (div_le_iff₀ ha0).2 hb2R, ?_, h1, h2⟩ h3
    · exact one_div_le_one_div_of_le ha0 (by linarith)
    · rw [div_le_iff₀ ha0, mul_assoc, one_div_mul_cancel ha0.ne', mul_one]; exact hb8
  have hK₀' : (0 : ℝ) < (K₀ : ℝ) := by exact_mod_cast hK₀
  have key : (p : ℝ) < K₀ * ((trioR A B C : ℝ) + 3) := by
    by_cases hz : (B - B).card * A.card ≤ (A - A).card * B.card
    · have := h.swap.coreG (K₀ : ℝ) hK₀' Cert.qBasic P (by rw [hsw]; exact hr0) true A.card B.card
        (Or.inl ⟨rfl, rfl, rfl⟩) hab hbc (hab.trans hbc) hz (by rw [hsw]; exact hq0)
        (by rw [hsw]; exact hq1) (by rw [hsw]; exact hCert true)
        (fun k hk => by rw [hsw, add_comm B A]; exact hspec k hk)
      rwa [hsw] at this
    · exact h.coreG (K₀ : ℝ) hK₀' Cert.qBasic P hr0 false A.card B.card (Or.inr ⟨rfl, rfl, rfl⟩)
        hab (hab.trans hbc) hbc (le_of_lt (not_le.1 hz)) hq0 hq1 (hCert false) hspec
  rwa [hrR, zero_add] at key

/-- Trio form, no hypotheses. -/
theorem trio_lowDensity_unconditional (A B C : Finset (ZMod p)) (hadm : Admissible A B C)
    (hdense : (230 : ℤ) * (trioR A B C + 3) ≤ p) : Solved (trioR A B C) A B C := by
  have P : Prop211 p := prop211_of_published' (prop211Published_of_int intThreeKFour)
  by_contra hns
  obtain ⟨A', B', C', hext, hle⟩ := exists_extremal (⟨hadm, hns⟩ : Bad A B C)
  obtain ⟨A'', B'', C'', hext', hr, h1, h2⟩ := hext.exists_sorted
  have hr0 := hext'.bad.zero_le_trioR
  have key : (p : ℝ) < (230 : ℝ) * ((trioR A'' B'' C'' : ℝ) + 3) := by
    rcases hr0.eq_or_lt with h0 | h0
    · have := hext'.dense_lt_zero P 230 (by norm_num) (by exact_mod_cast Cert.certZero_230) h1 h2
        h0.symm
      rw [← h0]; push_cast at this ⊢; linarith
    · have := hext'.dense_lt4_of_one_le P 230 (by norm_num)
        (by exact_mod_cast Cert.certFor4_230) h1 h2 h0
      exact_mod_cast this
  rw [hr] at key
  have h3 : (p : ℤ) < (230 : ℤ) * (trioR A' B' C' + 3) := by exact_mod_cast key
  linarith

/-- Conjecture 1.2 of arXiv:2402.15028v1 (both tentative corrections) whenever `p ≥ 230 (r + 3)`. -/
theorem lowDensity_230_unconditional : LowDensityTarget 230 :=
  lowDensityTarget_of_trio 230 fun _ _ A B C hadm hd =>
    trio_lowDensity_unconditional A B C hadm (by exact_mod_cast hd)

/-- Conjecture 1.2 of arXiv:2402.15028v1 whenever `|B| ≤ p / 230`. -/
theorem smallSet_230_unconditional : SmallSetTarget 230 :=
  smallSetTarget_of_lowDensityTarget 230 lowDensity_230_unconditional

end LowDensityLib

#print axioms LowDensityLib.Extremal.dense_lt_zero
#print axioms LowDensityLib.trio_lowDensity_unconditional
#print axioms LowDensityLib.lowDensity_230_unconditional
#print axioms LowDensityLib.smallSet_230_unconditional
