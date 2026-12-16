/-
Assembly of the low-density theorem (Target 1 of PROOF-OUTLINE) with constant 3000, from
* the two published inputs `Prop211` and `KnownSmallExcess`,
* the numeric certificate `Cert.CertBasic3000` (proved separately by a verified checker).
-/
import LowDensity.Spectral
import LowDensity.CertStatement

open Finset
open scoped Pointwise

namespace LowDensity

variable {p : ℕ} [Fact p.Prime]

/-! ### Real-variable identities for the certificate parameters -/

namespace Cert

theorem sig_eq (a b r : ℝ) (ha : a ≠ 0) :
    sig (1 / a) (b / a) (1 - (r + 3) / a) = (a + b + r) / a := by
  unfold sig; field_simp; ring

theorem slope_eq (a n r β : ℝ) (ha : a ≠ 0) (hn : n - 1 ≠ 0) (hβ : β = 1 + (r + 1) / (n - 1)) :
    slope (1 / a) (1 - (r + 3) / a) (n / a) = β := by
  unfold slope rho
  have : n / a - 1 / a = (n - 1) / a := by ring
  rw [this, hβ]; field_simp; ring

theorem icpt_eq (a n n' r β s : ℝ) (ha : a ≠ 0) (hn : n - 1 ≠ 0)
    (hβ : β = 1 + (r + 1) / (n - 1)) (hs : s = n + n' + r) :
    icpt (1 / a) (1 - (r + 3) / a) (n / a) (n' / a) = (s - β * n) / a := by
  unfold icpt; rw [slope_eq a n r β ha hn hβ, hβ, hs]; field_simp; ring

end Cert

theorem cheb4_ge_one (q : ℝ) (hq0 : 0 < q) (hq1 : q < 1) : 1 ≤ cheb4 q := by
  unfold cheb4
  have hq4 : 0 < q ^ 4 := by positivity
  have : 8 / q ^ 4 - 8 / q ^ 2 = 8 * (1 - q ^ 2) / q ^ 4 := by field_simp
  have h2 : 0 ≤ 8 * (1 - q ^ 2) / q ^ 4 := by
    apply div_nonneg _ hq4.le; nlinarith
  linarith

theorem final_contra (d p n K W H v : ℝ) (hd : 0 < d) (hp : 0 < p) (hn : d / p ≤ n)
    (hK : 1 ≤ K) (hW : 0 < W) (hWH : W < H)
    (eng : 1 + (max 0 (v * (d * H) - d * W)) ^ 2 / (d * W * (d * H - d * W)) ≤
      d * H * (1 / p + (1 / d - 1 / p) / K ^ 2))
    (ref : H * (n + (1 - n) / K ^ 2) < 1 + (max 0 (v * H - W)) ^ 2 / (W * (H - W))) : False := by
  have e1 : max 0 (v * (d * H) - d * W) = d * max 0 (v * H - W) := by
    rw [show v * (d * H) - d * W = d * (v * H - W) by ring, mul_max_of_nonneg _ _ hd.le, mul_zero]
  have hne : W * (H - W) ≠ 0 := (mul_pos hW (by linarith)).ne'
  have hHW : H - W ≠ 0 := by intro h; linarith
  have e2 : (d * max 0 (v * H - W)) ^ 2 / (d * W * (d * H - d * W)) =
      (max 0 (v * H - W)) ^ 2 / (W * (H - W)) := by
    rw [show d * W * (d * H - d * W) = d ^ 2 * (W * (H - W)) by ring, mul_pow,
      mul_div_mul_left _ _ (by positivity)]
  rw [e1, e2] at eng
  have hK0 : 0 < K := by linarith
  have e3 : d * H * (1 / p + (1 / d - 1 / p) / K ^ 2) = H * (d / p + (1 - d / p) / K ^ 2) := by
    field_simp
  have hK2 : 1 ≤ K ^ 2 := by nlinarith
  have hinv : 1 / K ^ 2 ≤ 1 := by rw [div_le_one (by positivity)]; exact hK2
  have hm : 0 ≤ (n - d / p) * (1 - 1 / K ^ 2) := mul_nonneg (by linarith) (by linarith)
  have e : ∀ m : ℝ, m + (1 - m) / K ^ 2 = m * (1 - 1 / K ^ 2) + 1 / K ^ 2 := by intro m; ring
  have mono : d / p + (1 - d / p) / K ^ 2 ≤ n + (1 - n) / K ^ 2 := by
    rw [e, e]; nlinarith
  have := mul_le_mul_of_nonneg_left mono (hW.trans hWH).le
  rw [e3] at eng
  linarith

theorem closed_form (c Q x : ℝ) (hQ : Q - 1 ≠ 0) :
    Q ^ 4 * (x + c / (Q - 1)) - c / (Q - 1) = Q * (Q * (Q * (Q * x + c) + c) + c) + c := by
  field_simp
  ring

/-- The real-variable core: the certificate contradicts the combinatorial bounds. -/
theorem real_core (hC : Cert.CertBasic3000) (side : Bool)
    (a b nY nV r d m s p cnt cE cW cH α β : ℝ)
    (hcase : (side = true ∧ nY = b ∧ nV = a) ∨ (side = false ∧ nY = a ∧ nV = b))
    (hr : 1 ≤ r) (har : r + 3 ≤ a) (hab : a ≤ b) (hb2 : b ≤ 2 * a) (hb3 : b < 3 * (r + 3))
    (hs : s = nY + nV + r)
    (hd : 2 * nY - 1 ≤ d) (hruz : d * nV ≤ s * s) (hseed : d * nV ≤ m * nY)
    (hcnt : s + (nY - 3) * (m - 1) + 2 * nV * (nV - 1) ≤ cnt) (hcnt2 : cnt ≤ s ^ 2)
    (hp : 3000 * (r + 3) ≤ p)
    (hα : α = 1 + (r + 1) / (nV - 1)) (hβ : β = 1 + (r + 1) / (nY - 1))
    (hE : cE ≤ β * (β * d + (s - β * nY)) + (s - β * nY))
    (hW : cW ≤ α * β * (α * β * cE + (β * (s - α * nV) + s - β * nY)) +
      (β * (s - α * nV) + s - β * nY))
    (hH : cH ≤ (β * α) ^ 4 * (d + (α * (s - β * nY) + s - α * nV) / (β * α - 1)) -
      (α * (s - β * nY) + s - α * nV) / (β * α - 1))
    (eng : ∀ q c W H : ℝ, 0 < q → q < 1 → s - a ≤ q * s → 0 ≤ c → c ≤ 1 → c * s ^ 2 ≤ cnt →
        0 < W → W < H → cW ≤ W → cH ≤ H →
        1 + (max 0 (innerMass q c * H - W)) ^ 2 / (W * (H - W)) ≤
          H * (1 / p + (1 / d - 1 / p) / cheb4 q ^ 2)) : False := by
  have ha4 : 4 ≤ a := by linarith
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
  have hp0 : 0 < p := by linarith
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
  have dom : Cert.Dom u t w z := by
    refine ⟨hu ▸ one_div_pos.2 ha, hu ▸ one_div_le_one_div_of_le (by norm_num) ha4,
      ht ▸ (one_le_div ha).2 hab, ht ▸ (div_le_iff₀ ha).2 hb2, ?_, ?_, ?_, ?_, ?_⟩
    · have : (r + 3) / a ≤ 1 := (div_le_one ha).2 har
      rw [hw]; linarith
    · have : 1 / 3 ≤ (r + 3) / a := (le_div_iff₀ ha).2 (by linarith)
      rw [hw]; linarith
    · have : 4 * (1 / a) ≤ (r + 3) / a := by
        rw [show 4 * (1 / a) = 4 / a by ring, div_le_div_iff_of_pos_right ha]; linarith
      rw [hw, hu]; linarith
    · rw [hz, hu, le_div_iff₀ hnY]
      have : 1 ≤ nY / a := (one_le_div ha).2 haY
      have e : (2 - 1 / a) * nY = 2 * nY - nY / a := by ring
      rw [e]; linarith
    · rw [hsig, hz, ht]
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
  -- spectral ratio
  have hq : Cert.qBasic u t w = 1 - a / s := by
    unfold Cert.qBasic; rw [hsig, one_div_div]
  have has1 : a / s < 1 := (div_lt_one hs0).2 hsa
  have has0 : 0 < a / s := div_pos ha hs0
  have hq0 : 0 < Cert.qBasic u t w := by rw [hq]; linarith
  have hq1 : Cert.qBasic u t w < 1 := by rw [hq]; linarith
  have hqs : s - a ≤ Cert.qBasic u t w * s := by
    rw [hq]; have : (1 - a / s) * s = s - a := by field_simp
    rw [this]
  have hnb : Cert.nBound 3000 side t w z = d / (3000 * (r + 3)) := by
    unfold Cert.nBound; rw [hy, hyz, hw, show 1 - (1 - (r + 3) / a) = (r + 3) / a by ring]
    have hr3 : r + 3 ≠ 0 := by linarith
    field_simp
  obtain ⟨W, H, hW', hH', hW0, hWH, href⟩ := hC side u t w z dom hc1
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
  have E := eng (Cert.qBasic u t w) (Cert.cLow side u t w z) (d * W) (d * H) hq0 hq1 hqs hc0 hc1
    hcc (mul_pos hd0 hW0) (mul_lt_mul_of_pos_left hWH hd0) hWfin hHfin
  refine final_contra d p (Cert.nBound 3000 side t w z) (cheb4 (Cert.qBasic u t w)) W H
    (innerMass (Cert.qBasic u t w) (Cert.cLow side u t w z)) hd0 hp0 ?_
    (cheb4_ge_one _ hq0 hq1) hW0 hWH E href
  rw [hnb]
  exact div_le_div_of_nonneg_left hd0.le (by linarith) hp

/-! ### The combinatorial layer -/

theorem pair_cast {A B : Finset (ZMod p)} {α β : ℚ} (h : Growth.Pair A B α β) :
    Growth.Pair A B (α : ℝ) (β : ℝ) where
  neA := h.neA
  neB := h.neB
  connA := h.connA
  connB := h.connB
  lossA := fun F hF hne => by have := h.lossA F hF hne; exact_mod_cast this
  lossB := fun F hF hne => by have := h.lossB F hF hne; exact_mod_cast this

/-- The seed-independent core: `(Y, V)` is `(B, A)` (`side = true`) or `(A, B)`. -/
theorem Extremal.core {Y V C : Finset (ZMod p)} (h : Extremal Y V C) (P : Prop211 p)
    (hr1 : 1 ≤ trioR Y V C) (hC : Cert.CertBasic3000) (side : Bool) (a b : ℕ)
    (hcase : (side = true ∧ Y.card = b ∧ V.card = a) ∨ (side = false ∧ Y.card = a ∧ V.card = b))
    (hab : a ≤ b) (hb2 : b ≤ 2 * a) (hb3 : (b : ℤ) < 3 * (trioR Y V C + 3))
    (hYC : Y.card ≤ C.card) (hVC : V.card ≤ C.card)
    (hseed : (Y - Y).card * V.card ≤ (V - V).card * Y.card)
    (hspec : ∀ k : ZMod p, k ≠ 0 → ‖∑ z ∈ Y + V, chi k z‖ ≤ ((Y + V).card : ℝ) - a) :
    (p : ℤ) < 3000 * (trioR Y V C + 3) := by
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
  have hY4 : (4 : ℤ) ≤ Y.card := by linarith
  have hV4 : (4 : ℤ) ≤ V.card := by linarith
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
    have := pair_cast (h.growthPair P (le_trans zero_le_one hr1))
    push_cast at this
    rw [hα, hβ]; exact this
  have hrR : (1 : ℝ) ≤ (trioR Y V C : ℝ) := by exact_mod_cast hr1
  have hY4R : (4 : ℝ) ≤ (Y.card : ℝ) := by exact_mod_cast hY4
  have hV4R : (4 : ℝ) ≤ (V.card : ℝ) := by exact_mod_cast hV4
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
  refine real_core hC side a b Y.card V.card (trioR Y V C : ℝ) (Y - Y).card (V - V).card
    (Y + V).card p (((Y + V) ×ˢ (Y + V)).filter (fun zz => zz.1 - zz.2 ∈ V - V)).card
    ((Y + V) - (Y + V)).card (((Y + V) - (Y + V)) + ((Y + V) - (Y + V))).card
    ((Y - Y) + ((Y + V) - (Y + V)) + ((Y + V) - (Y + V))).card α β hcaseR hrR
    (by exact_mod_cast haR) (by exact_mod_cast hab) (by exact_mod_cast hb2)
    (by exact_mod_cast hb3) (by exact_mod_cast hs) hCDR (by exact_mod_cast hruz)
    (by exact_mod_cast hseed) (by exact_mod_cast hpairs) hcnt2 (by exact_mod_cast hcon)
    hα hβ hE hW hH ?_
  intro q c W H hq0 hq1 hqs hc0 hc1 hcc hW0 hWH hIn hOut
  exact engine (Y + V) (Y - Y) (V - V) (hYne.add hVne) hD0 hDE hDM q hq0 hq1
    (fun k hk => (hspec k hk).trans hqs) c hc0 hc1 hcc W H hW0 hWH hIn hOut

/-- An extremal failure with `|A| ≤ |B| ≤ |C|` has `p < 3000 (r + 3)`. -/
theorem Extremal.dense_lt {A B C : Finset (ZMod p)} (h : Extremal A B C) (P : Prop211 p)
    (hr1 : 1 ≤ trioR A B C) (hC : Cert.CertBasic3000)
    (hab : A.card ≤ B.card) (hbc : B.card ≤ C.card) :
    (p : ℤ) < 3000 * (trioR A B C + 3) := by
  have hb2 := h.card_le_two_mul P (le_trans zero_le_one hr1) hab hbc
  have hb3 := h.card_lt_three_mul P (le_trans zero_le_one hr1) hab hbc
  have hsw : trioR B A C = trioR A B C := by unfold trioR; ring
  by_cases hz : (B - B).card * A.card ≤ (A - A).card * B.card
  · have := h.swap.core P (by rw [hsw]; exact hr1) hC true A.card B.card (Or.inl ⟨rfl, rfl, rfl⟩) hab hb2
      (by rw [hsw]; exact hb3) hbc (hab.trans hbc) hz
      (fun k hk => by rw [add_comm B A]; exact h.spectral_basic P hab k hk)
    rwa [hsw] at this
  · exact h.core P hr1 hC false A.card B.card (Or.inr ⟨rfl, rfl, rfl⟩) hab hb2 hb3
      (hab.trans hbc) hbc (le_of_lt (not_le.1 hz)) (fun k hk => h.spectral_basic P hab k hk)

theorem Extremal.exists_sorted {A B C : Finset (ZMod p)} (h : Extremal A B C) :
    ∃ A' B' C' : Finset (ZMod p), Extremal A' B' C' ∧ trioR A' B' C' = trioR A B C ∧
      A'.card ≤ B'.card ∧ B'.card ≤ C'.card := by
  rcases le_total A.card B.card with h1 | h1 <;> rcases le_total B.card C.card with h2 | h2
  · exact ⟨A, B, C, h, rfl, h1, h2⟩
  · rcases le_total A.card C.card with h3 | h3
    · exact ⟨A, C, B, h.swap.rotate, by unfold trioR; ring, h3, h2⟩
    · exact ⟨C, A, B, h.rotate.rotate, by unfold trioR; ring, h3, h1⟩
  · rcases le_total A.card C.card with h3 | h3
    · exact ⟨B, A, C, h.swap, by unfold trioR; ring, h1, h3⟩
    · exact ⟨B, C, A, h.rotate, by unfold trioR; ring, h2, h3⟩
  · exact ⟨C, B, A, h.rotate.swap, by unfold trioR; ring, h2, h1⟩

/-- Trio form of the low-density theorem. -/
theorem trio_lowDensity (P : Prop211 p) (K : KnownSmallExcess p) (hC : Cert.CertBasic3000)
    (A B C : Finset (ZMod p)) (hadm : Admissible A B C)
    (hdense : (3000 : ℤ) * (trioR A B C + 3) ≤ p) : Solved (trioR A B C) A B C := by
  by_contra hns
  obtain ⟨A', B', C', hext, hle⟩ := exists_extremal (⟨hadm, hns⟩ : Bad A B C)
  obtain ⟨A'', B'', C'', hext', hr, h1, h2⟩ := hext.exists_sorted
  have := hext'.dense_lt P (hext'.one_le_trioR K) hC h1 h2
  rw [hr] at this
  linarith

/-- Conjecture 1.2 of arXiv:2402.15028 whenever `p ≥ 3000 (r + 3)`, given the two published
inputs at every prime and the numeric certificate. -/
theorem lowDensityTarget_3000_of_cert
    (hP : ∀ (p : ℕ) [Fact p.Prime], Prop211 p)
    (hK : ∀ (p : ℕ) [Fact p.Prime], KnownSmallExcess p)
    (hC : Cert.CertBasic3000) : LowDensityTarget 3000 :=
  lowDensityTarget_of_trio 3000 fun p _ A B C hadm hd =>
    trio_lowDensity (hP p) (hK p) hC A B C hadm (by exact_mod_cast hd)

end LowDensity

#print axioms LowDensity.lowDensityTarget_3000_of_cert
