/-
Verified interval-arithmetic certificate on the line of excess r = 0: `certZero_230 : CertZero 230`.

Variables `(u, t, z)` with `w = 1 - 3u` enclosed by `[1 - 3 u.hi, 1 - 3 u.lo]`; the per-box test is
`mainCheck4` of `Certificate4.lean` (degree 4, then degree 3) with the basic spectral ratio
`q ≤ 1 - 1/σ.hi`.  Boxes are `Box`es whose `w`-fields are unused (kept `0`).  The computation is
evaluated IN THE KERNEL (`decide +kernel`); no `native_decide`, no extra axioms.
-/
import LowDensity.Certificate4
import LowDensity.CertStatementZ

namespace LowDensityLib.Cert

def checkCZ (K : ℚ) (side : Bool) (ul uh tl th zl zh : ℚ) : Bool :=
  decide (zh < zl) ||
  (if side then
    mainCheck4 K (1 - 1 / (2 + th - (1 - 3 * uh) - 3 * ul)) ul uh tl th (1 - 3 * uh) (1 - 3 * ul)
      zl zh tl th 1 1
   else
    mainCheck4 K (1 - 1 / (2 + th - (1 - 3 * uh) - 3 * ul)) ul uh tl th (1 - 3 * uh) (1 - 3 * ul)
      zl zh 1 1 tl th)

def checkBoxZ (K : ℚ) (side : Bool) (b : Box) : Bool :=
  checkCZ K side b.ul b.uh b.tl b.th (if 2 - b.uh ≤ b.zl then b.zl else 2 - b.uh) b.zh

def coverZ (K : ℚ) (side : Bool) : ℕ → Box → Bool
  | 0, b => checkBoxZ K side b
  | n + 1, b => checkBoxZ K side b || (coverZ K side n (splitL b) && coverZ K side n (splitR b))

/-- root box: `u ∈ [1/8, 1/3]`, `t ∈ [1, 2]`, `z ∈ [5/3, 9/2]` (the `w`-fields are dummies). -/
def rootZ : Box := ⟨1/8, 1/3, 1, 2, 0, 0, 5/3, 9/2⟩

/-! ## Soundness -/

/-- `main_sound4` with the facts used from `Dom` made explicit. -/
theorem main_soundZ {K qh ul uh tl th wl wh zl zh yl yh vl vh : ℚ}
    (h : mainCheck4 K qh ul uh tl th wl wh zl zh yl yh vl vh = true) (hK : (0 : ℝ) < K)
    {u t w z y v : ℝ}
    (hu0 : 0 < u) (hu4 : u ≤ 1 / 3) (_ht1' : 1 ≤ t) (_ht2' : t ≤ 2) (hw0 : 0 ≤ w)
    (hρ : 0 ≤ 1 - w - 2 * u) (hσ1 : 1 < sig u t w) (hzge : 2 - u ≤ z)
    (hzle : z * t ≤ sig u t w ^ 2)
    (hu1 : (ul : ℝ) ≤ u) (hu2 : u ≤ uh) (ht1 : (tl : ℝ) ≤ t) (ht2 : t ≤ th)
    (hw1 : (wl : ℝ) ≤ w) (hw2 : w ≤ wh) (hz1 : (zl : ℝ) ≤ z) (hz2 : z ≤ zh)
    (hy1 : (yl : ℝ) ≤ y) (hy2 : y ≤ yh) (hv1 : (vl : ℝ) ≤ v) (hv2 : v ≤ vh)
    (hyl : (1 : ℝ) ≤ yl) (hvl : (1 : ℝ) ≤ vl)
    (hc : ((y - 3 * u) * v * z + 2 * v ^ 2 - u * (v - 1 + w)) / sig u t w ^ 2 ≤ 1)
    {q : ℝ} (hq : ((2 + th - wl - 3 * ul : ℚ) : ℝ) ≥ sig u t w →
      0 < q ∧ q ≤ qh ∧ (qh : ℝ) ≤ 1) (hvσ : v < sig u t w) :
    RefG3 K q u t w z y v ∨ RefGD K q u t w z y v := by
  simp only [mainCheck4, icptOK, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨hul0, huh1⟩, htl1⟩, hwh1⟩, hzl0⟩, hwl0⟩, h⟩ := h
  have hul0' : (0 : ℝ) ≤ ul := by exact_mod_cast hul0
  have huh1' : (uh : ℝ) < 1 := by exact_mod_cast huh1
  have htl1' : (1 : ℝ) ≤ tl := by exact_mod_cast htl1
  have hwh1' : (wh : ℝ) < 1 := by exact_mod_cast hwh1
  have hzl0' : (0 : ℝ) < zl := by exact_mod_cast hzl0
  have hwl0' : (0 : ℝ) ≤ wl := by exact_mod_cast hwl0
  have hσ : sig u t w ≤ ((2 + th - wl - 3 * ul : ℚ) : ℝ) := by
    unfold sig; push_cast; linarith
  obtain ⟨hq0, hqh, hq1⟩ := hq hσ
  have hσ2 : sig u t w ^ 2 ≤ ((2 + th - wl - 3 * ul : ℚ) : ℝ) * ((2 + th - wl - 3 * ul : ℚ) : ℝ) := by
    rw [sq]; exact mul_self_le_mul_self (by linarith) hσ
  rcases h with h | ⟨⟨⟨⟨hy3, hnum0⟩, hE1⟩, hE2⟩, h⟩
  · exfalso
    have h' := (Rat.cast_lt (K := ℝ)).2 h
    rw [Rat.cast_mul, Rat.cast_mul] at h'
    have : (zl : ℝ) * tl ≤ z * t := mul_le_mul hz1 ht1 (by linarith) (by linarith)
    linarith
  have hy3' := (Rat.cast_le (K := ℝ)).2 hy3
  have hnum0' := (Rat.cast_le (K := ℝ)).2 hnum0
  have hE1' := (Rat.cast_le (K := ℝ)).2 hE1
  have hE2' := (Rat.cast_le (K := ℝ)).2 hE2
  push_cast at hy3' hnum0' hE1' hE2'
  have hy0 : (1 : ℝ) ≤ y := by linarith
  have hv0 : (1 : ℝ) ≤ v := by linarith
  have hnum : (yl - 3 * uh) * vl * zl + 2 * ((vl : ℝ) * vl) - uh * (vh - 1 + wh) ≤
      (y - 3 * u) * v * z + 2 * v ^ 2 - u * (v - 1 + w) := by
    have a1 : ((yl : ℝ) - 3 * uh) * vl ≤ (y - 3 * u) * v :=
      mul_le_mul (by linarith) hv1 (by linarith) (by linarith)
    have a2 : ((yl : ℝ) - 3 * uh) * vl * zl ≤ (y - 3 * u) * v * z :=
      mul_le_mul a1 hz1 hzl0'.le (by nlinarith)
    have a3 : (vl : ℝ) * vl ≤ v ^ 2 := by rw [sq]; exact mul_self_le_mul_self (by linarith) hv1
    have a4 : u * (v - 1 + w) ≤ uh * (vh - 1 + wh) :=
      mul_le_mul hu2 (by linarith) (by linarith) (by linarith)
    linarith
  have hclo : (((yl - 3 * uh) * vl * zl + 2 * (vl * vl) - uh * (vh - 1 + wh)) /
        ((2 + th - wl - 3 * ul) * (2 + th - wl - 3 * ul)) : ℚ) ≤
      ((y - 3 * u) * v * z + 2 * v ^ 2 - u * (v - 1 + w)) / sig u t w ^ 2 := by
    push_cast
    have := div_mono hnum (hnum0'.trans hnum) (by positivity : 0 < sig u t w ^ 2)
      (by push_cast at hσ2; exact hσ2)
    exact this
  rw [or_assoc] at h
  rcases h with h | h
  · exfalso
    have h' := (Rat.cast_lt (K := ℝ)).2 h
    rw [Rat.cast_one] at h'
    linarith
  have hyu : u < y := by linarith
  have hvu : u < v := by linarith
  have hxx : slope u w y ≤ ((slopeHi ul wl yl : ℚ) : ℝ) := by
    unfold slopeHi; push_cast
    exact slope_le hu1 hw1 hy1 hw0 hyl (by linarith) hρ
  have hjj : slope u w v ≤ ((slopeHi ul wl vl : ℚ) : ℝ) := by
    unfold slopeHi; push_cast
    exact slope_le hu1 hw1 hv1 hw0 hvl (by linarith) hρ
  have hcL : icpt u w y v ≤ ((icptHi ul wh yh vh : ℚ) : ℝ) := by
    unfold icptHi; push_cast
    exact icpt_le hu1 hu2 hw2 hy2 hv2 hu0 hyu hρ hE1'
  have hcJ : icpt u w v y ≤ ((icptHi ul wh vh yh : ℚ) : ℝ) := by
    unfold icptHi; push_cast
    exact icpt_le hu1 hu2 hw2 hv2 hy2 hu0 hvu hρ hE2'
  have hz0 : 0 < z := by linarith
  have hd0 : (0 : ℝ) < ((yl * zl : ℚ) : ℝ) := by push_cast; positivity
  have hDD : ((yl * zl : ℚ) : ℝ) ≤ y * z := by
    push_cast; exact mul_le_mul hy1 hz1 hzl0'.le (by linarith)
  have hn1 : ((yl * zl / (K * (1 - wl)) : ℚ) : ℝ) ≤ y * z / (K * (1 - w)) := by
    push_cast
    push_cast at hDD
    exact div_mono hDD (by positivity)
      (mul_pos hK (by linarith)) (mul_le_mul_of_nonneg_left (by linarith) hK.le)
  have hn2 : y * z / (K * (1 - w)) ≤ ((yh * zh / (K * (1 - wh)) : ℚ) : ℝ) := by
    push_cast
    have : y * z ≤ (yh : ℝ) * zh := mul_le_mul hy2 hz2 hz0.le (by linarith)
    exact div_mono this (by nlinarith)
      (mul_pos hK (by linarith)) (mul_le_mul_of_nonneg_left (by linarith) hK.le)
  have hτ0 : 0 ≤ 1 - 1 / z := by
    have : 1 / z ≤ 1 := by rw [div_le_one hz0]; linarith
    linarith
  have hτ : 1 - 1 / z ≤ ((1 - 1 / zh : ℚ) : ℝ) := by
    push_cast
    have : 1 / (zh : ℝ) ≤ 1 / z := div_le_div_of_nonneg_left (by norm_num) hz0 hz2
    linarith
  rcases h with h | h
  · exact Or.inl (fin0''_sound h (one_le_slope hyu hρ) hxx (one_le_slope hvu hρ) hjj hcL hcJ hd0
      hDD hn1 hn2 hclo hc hq0 hqh hq1 hτ0 hτ)
  · have hσ0 : 0 < sig u t w := by linarith
    have hν0 : 0 ≤ 1 - v / sig u t w := by
      have : v / sig u t w ≤ 1 := by rw [div_le_one hσ0]; exact hvσ.le
      linarith
    have hν : 1 - v / sig u t w ≤ 1 - ((vl / (2 + th - wl - 3 * ul) : ℚ) : ℝ) := by
      have := div_mono hv1 (by linarith : (0 : ℝ) ≤ v) hσ0 hσ
      push_cast at this ⊢
      linarith
    exact Or.inr (fin0d_sound h (one_le_slope hyu hρ) hxx (one_le_slope hvu hρ) hjj hcL hcJ hd0
      hDD hn1 hn2 hclo hc hq0 hqh hq1 hτ0 hτ hν0 hν)

theorem checkBoxZ_sound {K : ℚ} (hK : (0 : ℝ) < K) {side : Bool} {b : Box}
    (h : checkBoxZ K side b = true) {u t z : ℝ}
    (hb : InBox b u t 0 z) (hD : DomZ u t z) (hc : cLow side u t (1 - 3 * u) z ≤ 1) :
    Refutes3 K (qBasic u t (1 - 3 * u)) side u t (1 - 3 * u) z ∨
      RefutesDeg3 K (qBasic u t (1 - 3 * u)) side u t (1 - 3 * u) z := by
  obtain ⟨h1, h2, h3, h4, -, -, h7, h8⟩ := hb
  obtain ⟨hu8, hu3, ht1, ht2, htu, hzge, hzle⟩ := hD
  have hz : ((if 2 - b.uh ≤ b.zl then b.zl else 2 - b.uh : ℚ) : ℝ) ≤ z := by
    split_ifs
    · exact h7
    · push_cast; linarith
  unfold checkBoxZ at h
  generalize (if 2 - b.uh ≤ b.zl then b.zl else 2 - b.uh : ℚ) = zl at h hz
  simp only [checkCZ, Bool.or_eq_true, decide_eq_true_eq] at h
  rcases h with h | h
  · exfalso
    have : (b.zh : ℝ) < zl := by exact_mod_cast h
    linarith
  have htl : (1 : ℝ) ≤ b.tl := by
    cases side <;>
    · simp only [mainCheck4, Bool.and_eq_true, decide_eq_true_eq, ite_true, Bool.false_eq_true,
        ite_false] at h
      exact_mod_cast h.1.1.1.1.2
  have hw1 : ((1 - 3 * b.uh : ℚ) : ℝ) ≤ 1 - 3 * u := by push_cast; linarith
  have hw2 : 1 - 3 * u ≤ ((1 - 3 * b.ul : ℚ) : ℝ) := by push_cast; linarith
  have hσe : sig u t (1 - 3 * u) = 1 + t := by unfold sig; ring
  have hσ1 : 1 < sig u t (1 - 3 * u) := by rw [hσe]; linarith
  have hσt : t < sig u t (1 - 3 * u) := by rw [hσe]; linarith
  have hq : ((2 + b.th - (1 - 3 * b.uh) - 3 * b.ul : ℚ) : ℝ) ≥ sig u t (1 - 3 * u) →
      0 < qBasic u t (1 - 3 * u) ∧
        qBasic u t (1 - 3 * u) ≤ ((1 - 1 / (2 + b.th - (1 - 3 * b.uh) - 3 * b.ul) : ℚ) : ℝ) ∧
        ((1 - 1 / (2 + b.th - (1 - 3 * b.uh) - 3 * b.ul) : ℚ) : ℝ) ≤ 1 := by
    intro hσ
    have hσ0 : 0 < sig u t (1 - 3 * u) := by linarith
    have hsh0 : (0 : ℝ) < ((2 + b.th - (1 - 3 * b.uh) - 3 * b.ul : ℚ) : ℝ) := by linarith
    unfold qBasic
    rw [Rat.cast_sub, Rat.cast_div, Rat.cast_one]
    refine ⟨?_, ?_, ?_⟩
    · have : 1 / sig u t (1 - 3 * u) < 1 := by rw [div_lt_one hσ0]; exact hσ1
      linarith
    · have := div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 1) hσ0 hσ
      linarith
    · have : (0 : ℝ) ≤ 1 / ((2 + b.th - (1 - 3 * b.uh) - 3 * b.ul : ℚ) : ℝ) :=
        div_nonneg zero_le_one hsh0.le
      linarith
  cases side
  · simp only [Bool.false_eq_true, ite_false] at h
    exact (main_soundZ (y := 1) (v := t) h hK (by linarith) hu3 ht1 ht2 (by linarith)
      (by linarith) hσ1 hzge hzle h1 h2 h3 h4 hw1 hw2 hz h8 (by simp) (by simp)
      h3 h4 (by simp) htl hc hq hσt).imp refutes3_false refutesD_false
  · simp only [ite_true] at h
    exact (main_soundZ (y := t) (v := 1) h hK (by linarith) hu3 ht1 ht2 (by linarith)
      (by linarith) hσ1 hzge hzle h1 h2 h3 h4 hw1 hw2 hz h8 h3 h4 (by simp)
      (by simp) htl (by simp) hc hq hσ1).imp refutes3_true refutesD_true

theorem coverZ_sound {K : ℚ} (hK : (0 : ℝ) < K) {side : Bool} :
    ∀ (n : ℕ) (b : Box), coverZ K side n b = true →
    ∀ {u t z : ℝ}, InBox b u t 0 z → DomZ u t z → cLow side u t (1 - 3 * u) z ≤ 1 →
      Refutes3 K (qBasic u t (1 - 3 * u)) side u t (1 - 3 * u) z ∨
        RefutesDeg3 K (qBasic u t (1 - 3 * u)) side u t (1 - 3 * u) z
  | 0, b, h, u, t, z, hb, hD, hc => checkBoxZ_sound hK h hb hD hc
  | n + 1, b, h, u, t, z, hb, hD, hc => by
    simp only [coverZ, Bool.or_eq_true, Bool.and_eq_true] at h
    rcases h with h | ⟨hl, hr⟩
    · exact checkBoxZ_sound hK h hb hD hc
    · rcases split_cover hb with h' | h'
      · exact coverZ_sound hK n _ hl h' hD hc
      · exact coverZ_sound hK n _ hr h' hD hc

theorem rootZ_mem {u t z : ℝ} (hD : DomZ u t z) : InBox rootZ u t 0 z := by
  obtain ⟨hu8, hu3, ht1, ht2, htu, hzge, hzle⟩ := hD
  have hσe : sig u t (1 - 3 * u) = 1 + t := by unfold sig; ring
  rw [hσe] at hzle
  have hp : (0 : ℝ) ≤ (2 * t - 1) * (2 - t) := mul_nonneg (by linarith) (by linarith)
  have hz9 : z ≤ 9 / 2 := by nlinarith
  simp only [InBox, rootZ]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num <;> linarith

/-- soundness of the whole computation for a rational constant `K`. -/
theorem certZero_of_cover {K : ℚ} (hK : 0 < K) (n : ℕ)
    (h : coverZ K true n rootZ = true ∧ coverZ K false n rootZ = true) :
    CertZero (K : ℝ) := by
  have hK' : (0 : ℝ) < K := by exact_mod_cast hK
  intro side u t z hD hc
  cases side
  · exact coverZ_sound hK' n rootZ h.2 (rootZ_mem hD) hD hc
  · exact coverZ_sound hK' n rootZ h.1 (rootZ_mem hD) hD hc

/-- The computation (16 + 16 terminal boxes), evaluated by the kernel. -/
theorem coverZ_root_230 : coverZ 230 true 40 rootZ = true ∧ coverZ 230 false 40 rootZ = true := by
  constructor <;> decide +kernel

theorem certZero_230 : CertZero 230 := by
  have h := certZero_of_cover (K := 230) (by norm_num) 40 coverZ_root_230
  have e : ((230 : ℚ) : ℝ) = 230 := by norm_num
  rw [e] at h
  exact h

end LowDensityLib.Cert

#print axioms LowDensityLib.Cert.certZero_230
