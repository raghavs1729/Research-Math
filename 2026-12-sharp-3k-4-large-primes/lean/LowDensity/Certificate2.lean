/-
Verified interval-arithmetic certificates for the full spectral ratio `qFull`:
`certFull1200 : CertFull1200` and `certFull1040 : CertFull1040`.

Same one-sided rational checker as `Certificate.lean`, parametric in the constant `K₀ : ℚ`, with
the spectral ratio bounded by `q ≤ 1 - max(17/16, 1 + φ(t.lo)) / σ.hi`.  Both computations
(`cover_root_1200`, `cover_root_1040`) are evaluated IN THE KERNEL (`decide +kernel`);
no `native_decide`, no extra axioms.
-/
import LowDensity.Certificate
import LowDensity.CertStatement2

namespace LowDensityLib.Cert

def fin0' (xh jh cLh cJh d0 clo qh nhi nlo : ℚ) : Bool :=
  decide (0 ≤ cLh) && decide (0 ≤ cJh) &&
  fin3 (stepHi (xh * jh) (xh * cJh + cLh) d0 (stepHi (xh * jh) (xh * cJh + cLh) d0
      (xh * xh + (xh + 1) * cLh / d0)))
    (stepHi (xh * jh) (xh * cJh + cLh) d0 (stepHi (xh * jh) (xh * cJh + cLh) d0
      (stepHi (xh * jh) (xh * cJh + cLh) d0 (stepHi (xh * jh) (xh * cJh + cLh) d0 1))))
    (dnQ qh) (kcQ qh) clo nhi nlo

/-- rational `max(17/16, 1 + φ(t))`. -/
def mQ (t : ℚ) : ℚ :=
  if 17 / 16 ≤ 1 + (t - 1) * (t - 1) / (t * t + 2 * (t - 1)) then
    1 + (t - 1) * (t - 1) / (t * t + 2 * (t - 1)) else 17 / 16

def mainCheck2 (K qh ul uh tl th wl wh zl zh yl yh vl vh : ℚ) : Bool :=
  decide (0 ≤ ul) && decide (uh < 1) && decide (1 ≤ tl) && decide (wh < 1) && decide (0 < zl) &&
  decide (0 ≤ wl) &&
  (decide (zl * tl > (2 + th - wl - 3 * ul) * (2 + th - wl - 3 * ul)) ||
   (decide (0 ≤ yl - 3 * uh) &&
    decide (0 ≤ (yl - 3 * uh) * vl * zl + 2 * (vl * vl) - uh * (vh - 1 + wh)) &&
    icptOK ul uh wh yh && icptOK ul uh wh vh &&
    (decide (1 < ((yl - 3 * uh) * vl * zl + 2 * (vl * vl) - uh * (vh - 1 + wh)) /
        ((2 + th - wl - 3 * ul) * (2 + th - wl - 3 * ul))) ||
     fin0' (slopeHi ul wl yl) (slopeHi ul wl vl) (icptHi ul wh yh vh) (icptHi ul wh vh yh)
      (yl * zl) (((yl - 3 * uh) * vl * zl + 2 * (vl * vl) - uh * (vh - 1 + wh)) /
        ((2 + th - wl - 3 * ul) * (2 + th - wl - 3 * ul))) qh
      (yh * zh / (K * (1 - wh))) (yl * zl / (K * (1 - wl))))))

def checkC2 (K : ℚ) (side : Bool) (ul uh tl th wl wh zl zh : ℚ) : Bool :=
  decide (wh < wl) || decide (zh < zl) ||
  (if side then
    mainCheck2 K (1 - mQ tl / (2 + th - wl - 3 * ul)) ul uh tl th wl wh zl zh tl th 1 1
   else mainCheck2 K (1 - mQ tl / (2 + th - wl - 3 * ul)) ul uh tl th wl wh zl zh 1 1 tl th)

def checkBox2 (K : ℚ) (side : Bool) (b : Box) : Bool :=
  checkC2 K side b.ul b.uh b.tl b.th b.wl (if b.wh ≤ 1 - 4 * b.ul then b.wh else 1 - 4 * b.ul)
    (if 2 - b.uh ≤ b.zl then b.zl else 2 - b.uh) b.zh

def cover2 (K : ℚ) (side : Bool) : ℕ → Box → Bool
  | 0, b => checkBox2 K side b
  | n + 1, b => checkBox2 K side b || (cover2 K side n (splitL b) && cover2 K side n (splitR b))

/-! ## Soundness -/

theorem phi_mono {t₁ t₂ : ℝ} (h1 : 1 ≤ t₁) (h12 : t₁ ≤ t₂) :
    (t₁ - 1) ^ 2 / (t₁ ^ 2 + 2 * (t₁ - 1)) ≤ (t₂ - 1) ^ 2 / (t₂ ^ 2 + 2 * (t₂ - 1)) := by
  have d1 : 0 < t₁ ^ 2 + 2 * (t₁ - 1) := by nlinarith
  have d2 : 0 < t₂ ^ 2 + 2 * (t₂ - 1) := by nlinarith
  rw [div_le_div_iff₀ d1 d2]
  have hs1 : 0 ≤ t₁ - 1 := by linarith
  have hs2 : 0 ≤ t₂ - 1 := by linarith
  have hd : 0 ≤ t₂ - t₁ := by linarith
  nlinarith [mul_nonneg (mul_nonneg hs1 hs2) hd, mul_nonneg hd (add_nonneg hs1 hs2)]

theorem phi_le {t : ℝ} (h1 : 1 ≤ t) : (t - 1) ^ 2 / (t ^ 2 + 2 * (t - 1)) ≤ t - 1 := by
  have d1 : 0 < t ^ 2 + 2 * (t - 1) := by nlinarith
  rw [div_le_iff₀ d1]
  nlinarith [mul_nonneg (sub_nonneg.2 h1) (by nlinarith : 0 ≤ t ^ 2 + t - 1)]

theorem mQ_cast (t : ℚ) :
    ((mQ t : ℚ) : ℝ) = max (17 / 16) (1 + ((t : ℝ) - 1) ^ 2 / ((t : ℝ) ^ 2 + 2 * ((t : ℝ) - 1))) := by
  unfold mQ
  split_ifs with h
  · have h' := (Rat.cast_le (K := ℝ)).2 h
    push_cast at h' ⊢
    rw [max_eq_right (by rw [sq, sq]; exact h'), sq, sq]
  · have h' := (Rat.cast_lt (K := ℝ)).2 (not_le.1 h)
    push_cast at h' ⊢
    rw [max_eq_left (by rw [sq, sq]; exact h'.le)]

/-- bounds for `qFull` on a box. -/
theorem qFull_bounds {u t w z : ℝ} (hD : Dom u t w z) {tl sh : ℚ} (htl1 : (1 : ℝ) ≤ tl)
    (htl : (tl : ℝ) ≤ t) (hσ : sig u t w ≤ sh) :
    0 < qFull u t w ∧ qFull u t w ≤ ((1 - mQ tl / sh : ℚ) : ℝ) ∧
      ((1 - mQ tl / sh : ℚ) : ℝ) ≤ 1 := by
  obtain ⟨hu0, hu4, ht1, ht2, hw0, hw23, hwu, hzge, hzle⟩ := hD
  have hσ1 : 2 + u ≤ sig u t w := by unfold sig; linarith
  have hσt : t < sig u t w := by unfold sig; linarith
  have hσ0 : 0 < sig u t w := by linarith
  have hsh0 : (0 : ℝ) < sh := by linarith
  have hm0 : (0 : ℝ) < mQ tl := by
    rw [mQ_cast]; exact lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  have hmle : ((mQ tl : ℚ) : ℝ) ≤ max (17 / 16) (1 + (t - 1) ^ 2 / (t ^ 2 + 2 * (t - 1))) := by
    rw [mQ_cast]
    exact max_le_max le_rfl (by linarith [phi_mono htl1 htl])
  have hMlt : max (17 / 16) (1 + (t - 1) ^ 2 / (t ^ 2 + 2 * (t - 1))) < sig u t w :=
    max_lt (by linarith) (by linarith [phi_le ht1])
  unfold qFull
  push_cast
  refine ⟨?_, ?_, ?_⟩
  · have : max (17 / 16) (1 + (t - 1) ^ 2 / (t ^ 2 + 2 * (t - 1))) / sig u t w < 1 := by
      rw [div_lt_one hσ0]; exact hMlt
    linarith
  · have := div_mono hmle (hm0.le.trans hmle) hσ0 hσ
    linarith
  · have : (0 : ℝ) ≤ mQ tl / sh := div_nonneg hm0.le hsh0.le
    linarith

theorem fin0'_sound {xh jh cLh cJh d0 clo qh nhi nlo : ℚ}
    (h : fin0' xh jh cLh cJh d0 clo qh nhi nlo = true)
    {x j cL cJ D0 c q n : ℝ} (hx1 : 1 ≤ x) (hx : x ≤ xh) (hj1 : 1 ≤ j) (hj : j ≤ jh)
    (hcL : cL ≤ cLh) (hcJ : cJ ≤ cJh) (hd0 : (0 : ℝ) < d0) (hD : (d0 : ℝ) ≤ D0)
    (hn1 : (nlo : ℝ) ≤ n) (hn2 : n ≤ nhi)
    (hc1 : (clo : ℝ) ≤ c) (hc2 : c ≤ 1) (hq0 : 0 < q) (hq : q ≤ qh) (hq1 : (qh : ℝ) ≤ 1) :
    Concl (stp (x * j) (x * cJ + cL) D0 (stp (x * j) (x * cJ + cL) D0
        (x ^ 2 + (x + 1) * cL / D0)))
      (stp (x * j) (x * cJ + cL) D0 (stp (x * j) (x * cJ + cL) D0
        (stp (x * j) (x * cJ + cL) D0 (stp (x * j) (x * cJ + cL) D0 1))))
      n q c := by
  simp only [fin0', Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨hcL0, hcJ0⟩, h⟩ := h
  have hcL0' : (0 : ℝ) ≤ cLh := by exact_mod_cast hcL0
  have hcJ0' : (0 : ℝ) ≤ cJh := by exact_mod_cast hcJ0
  have hxh0 : (0 : ℝ) ≤ xh := by linarith
  have hg0 : 0 ≤ x * j := by positivity
  have hg : x * j ≤ ((xh * jh : ℚ) : ℝ) := by
    push_cast; exact mul_le_mul hx hj (by linarith) hxh0
  have hb : x * cJ + cL ≤ ((xh * cJh + cLh : ℚ) : ℝ) := by
    push_cast
    have : x * cJ ≤ xh * cJh := by
      nlinarith [mul_le_mul_of_nonneg_left hcJ (by linarith : (0 : ℝ) ≤ x),
        mul_le_mul_of_nonneg_right hx hcJ0']
    linarith
  have hb0 : (0 : ℝ) ≤ ((xh * cJh + cLh : ℚ) : ℝ) := by push_cast; positivity
  have he : x ^ 2 + (x + 1) * cL / D0 ≤ ((xh * xh + (xh + 1) * cLh / d0 : ℚ) : ℝ) ∧
      (0 : ℝ) ≤ ((xh * xh + (xh + 1) * cLh / d0 : ℚ) : ℝ) := by
    push_cast
    have h1 : x ^ 2 ≤ (xh : ℝ) * xh := by nlinarith
    have h2 : (x + 1) * cL ≤ ((xh : ℝ) + 1) * cLh := by
      nlinarith [mul_le_mul_of_nonneg_left hcL (by linarith : (0 : ℝ) ≤ x + 1),
        mul_le_mul_of_nonneg_right (by linarith : x + 1 ≤ (xh : ℝ) + 1) hcL0']
    have h3 : (0 : ℝ) ≤ ((xh : ℝ) + 1) * cLh := by positivity
    have h4 := div_mono h2 h3 hd0 hD
    have h5 : (0 : ℝ) ≤ ((xh : ℝ) + 1) * cLh / d0 := div_nonneg h3 hd0.le
    exact ⟨by linarith, by nlinarith⟩
  have s1 := stp_le hg0 hg hb hb0 hd0 hD he.1 he.2
  have s2 := stp_le hg0 hg hb hb0 hd0 hD s1.1 s1.2
  have t1 := stp_le hg0 hg hb hb0 hd0 hD (le_refl (1 : ℝ)) zero_le_one
  have t2 := stp_le hg0 hg hb hb0 hd0 hD t1.1 t1.2
  have t3 := stp_le hg0 hg hb hb0 hd0 hD t2.1 t2.2
  have t4 := stp_le hg0 hg hb hb0 hd0 hD t3.1 t3.2
  refine fin3_sound h ?_ ?_ hn1 hn2 hc1 hc2 ?_ ?_
  · simp only [stepHi_cast]; exact s2.1
  · simp only [stepHi_cast]; push_cast; exact t4.1
  · unfold dnQ; push_cast; exact dn_le hq0 hq hq1
  · unfold kcQ; push_cast; exact kc_le hq0 hq hq1

/-- `Refutes` with `(y, v)`, `K₀`, `q` explicit. -/
def RefG2 (K q u t w z y v : ℝ) : Prop :=
  Concl (stp (slope u w y * slope u w v) (slope u w y * icpt u w v y + icpt u w y v) (y * z)
      (stp (slope u w y * slope u w v) (slope u w y * icpt u w v y + icpt u w y v) (y * z)
        (slope u w y ^ 2 + (slope u w y + 1) * icpt u w y v / (y * z))))
    (stp (slope u w y * slope u w v) (slope u w y * icpt u w v y + icpt u w y v) (y * z)
      (stp (slope u w y * slope u w v) (slope u w y * icpt u w v y + icpt u w y v) (y * z)
        (stp (slope u w y * slope u w v) (slope u w y * icpt u w v y + icpt u w y v) (y * z)
          (stp (slope u w y * slope u w v) (slope u w y * icpt u w v y + icpt u w y v) (y * z)
            1))))
    (y * z / (K * (1 - w))) q
    (((y - 3 * u) * v * z + 2 * v ^ 2 - u * (v - 1 + w)) / sig u t w ^ 2)

theorem main_sound2 {K qh ul uh tl th wl wh zl zh yl yh vl vh : ℚ}
    (h : mainCheck2 K qh ul uh tl th wl wh zl zh yl yh vl vh = true) (hK : (0 : ℝ) < K)
    {u t w z y v : ℝ}
    (hD : Dom u t w z)
    (hu1 : (ul : ℝ) ≤ u) (hu2 : u ≤ uh) (ht1 : (tl : ℝ) ≤ t) (ht2 : t ≤ th)
    (hw1 : (wl : ℝ) ≤ w) (hw2 : w ≤ wh) (hz1 : (zl : ℝ) ≤ z) (hz2 : z ≤ zh)
    (hy1 : (yl : ℝ) ≤ y) (hy2 : y ≤ yh) (hv1 : (vl : ℝ) ≤ v) (hv2 : v ≤ vh)
    (hyl : (1 : ℝ) ≤ yl) (hvl : (1 : ℝ) ≤ vl)
    (hc : ((y - 3 * u) * v * z + 2 * v ^ 2 - u * (v - 1 + w)) / sig u t w ^ 2 ≤ 1)
    {q : ℝ} (hq : ((2 + th - wl - 3 * ul : ℚ) : ℝ) ≥ sig u t w →
      0 < q ∧ q ≤ qh ∧ (qh : ℝ) ≤ 1) :
    RefG2 K q u t w z y v := by
  simp only [mainCheck2, icptOK, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨hul0, huh1⟩, htl1⟩, hwh1⟩, hzl0⟩, hwl0⟩, h⟩ := h
  have hul0' : (0 : ℝ) ≤ ul := by exact_mod_cast hul0
  have huh1' : (uh : ℝ) < 1 := by exact_mod_cast huh1
  have htl1' : (1 : ℝ) ≤ tl := by exact_mod_cast htl1
  have hwh1' : (wh : ℝ) < 1 := by exact_mod_cast hwh1
  have hzl0' : (0 : ℝ) < zl := by exact_mod_cast hzl0
  have hwl0' : (0 : ℝ) ≤ wl := by exact_mod_cast hwl0
  obtain ⟨hu0, hu4, ht1', ht2', hw0, hw23, hwu, hzge, hzle⟩ := hD
  have hρ : 0 ≤ 1 - w - 2 * u := by linarith
  have hσ1 : 1 < sig u t w := by unfold sig; linarith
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
  exact fin0'_sound h (one_le_slope hyu hρ) hxx (one_le_slope hvu hρ) hjj hcL hcJ hd0 hDD
    hn1 hn2 hclo hc hq0 hqh hq1

theorem refutes2_true {K q u t w z : ℝ} (h : RefG2 K q u t w z t 1) :
    Refutes K q true u t w z := h

theorem refutes2_false {K q u t w z : ℝ} (h : RefG2 K q u t w z 1 t) :
    Refutes K q false u t w z := h

theorem checkBox2_sound {K : ℚ} (hK : (0 : ℝ) < K) {side : Bool} {b : Box}
    (h : checkBox2 K side b = true) {u t w z : ℝ}
    (hb : InBox b u t w z) (hD : Dom u t w z) (hc : cLow side u t w z ≤ 1) :
    Refutes K (qFull u t w) side u t w z := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := hb
  have hw : w ≤ ((if b.wh ≤ 1 - 4 * b.ul then b.wh else 1 - 4 * b.ul : ℚ) : ℝ) := by
    split_ifs
    · exact h6
    · push_cast; linarith [hD.w_u]
  have hz : ((if 2 - b.uh ≤ b.zl then b.zl else 2 - b.uh : ℚ) : ℝ) ≤ z := by
    split_ifs
    · exact h7
    · push_cast; linarith [hD.z_ge]
  unfold checkBox2 at h
  generalize (if b.wh ≤ 1 - 4 * b.ul then b.wh else 1 - 4 * b.ul : ℚ) = wh at h hw
  generalize (if 2 - b.uh ≤ b.zl then b.zl else 2 - b.uh : ℚ) = zl at h hz
  simp only [checkC2, Bool.or_eq_true, decide_eq_true_eq] at h
  rcases h with (h | h) | h
  · exfalso
    have : (wh : ℝ) < b.wl := by exact_mod_cast h
    linarith
  · exfalso
    have : (b.zh : ℝ) < zl := by exact_mod_cast h
    linarith
  have htl : (1 : ℝ) ≤ b.tl := by
    cases side <;>
    · simp only [mainCheck2, Bool.and_eq_true, decide_eq_true_eq, ite_true, Bool.false_eq_true,
        ite_false] at h
      exact_mod_cast h.1.1.1.1.2
  have hq : ((2 + b.th - b.wl - 3 * b.ul : ℚ) : ℝ) ≥ sig u t w →
      0 < qFull u t w ∧ qFull u t w ≤ ((1 - mQ b.tl / (2 + b.th - b.wl - 3 * b.ul) : ℚ) : ℝ) ∧
        ((1 - mQ b.tl / (2 + b.th - b.wl - 3 * b.ul) : ℚ) : ℝ) ≤ 1 :=
    fun hσ => qFull_bounds hD htl h3 hσ
  cases side
  · simp only [Bool.false_eq_true, ite_false] at h
    exact refutes2_false <| main_sound2 (y := 1) (v := t) h hK hD h1 h2 h3 h4 h5 hw hz h8 (by simp) (by simp) h3 h4 (by simp) htl hc hq
  · simp only [ite_true] at h
    exact refutes2_true <| main_sound2 (y := t) (v := 1) h hK hD h1 h2 h3 h4 h5 hw hz h8 h3 h4 (by simp) (by simp) htl (by simp) hc hq

theorem cover2_sound {K : ℚ} (hK : (0 : ℝ) < K) {side : Bool} :
    ∀ (n : ℕ) (b : Box), cover2 K side n b = true →
    ∀ {u t w z : ℝ}, InBox b u t w z → Dom u t w z → cLow side u t w z ≤ 1 →
      Refutes K (qFull u t w) side u t w z
  | 0, b, h, u, t, w, z, hb, hD, hc => checkBox2_sound hK h hb hD hc
  | n + 1, b, h, u, t, w, z, hb, hD, hc => by
    simp only [cover2, Bool.or_eq_true, Bool.and_eq_true] at h
    rcases h with h | ⟨hl, hr⟩
    · exact checkBox2_sound hK h hb hD hc
    · rcases split_cover hb with h' | h'
      · exact cover2_sound hK n _ hl h' hD hc
      · exact cover2_sound hK n _ hr h' hD hc

/-- soundness of the whole computation for a rational constant `K`. -/
theorem certFor_of_cover {K : ℚ} (hK : 0 < K) (n : ℕ)
    (h : cover2 K true n root = true ∧ cover2 K false n root = true) :
    CertFor (K : ℝ) qFull := by
  have hK' : (0 : ℝ) < K := by exact_mod_cast hK
  intro side u t w z hD hc
  cases side
  · exact cover2_sound hK' n root h.2 (root_mem hD) hD hc
  · exact cover2_sound hK' n root h.1 (root_mem hD) hD hc

theorem cover2_step {K : ℚ} {side : Bool} {n : ℕ} {b : Box}
    (hl : cover2 K side n (splitL b) = true) (hr : cover2 K side n (splitR b) = true) :
    cover2 K side (n + 1) b = true := by
  simp only [cover2, hl, hr, Bool.and_self, Bool.or_true]

/-! ## The computations

To keep the kernel's memory bounded, each computation is cut along the bisection tree into
sub-boxes carrying at most 50 terminal boxes each (171 pieces in all); every piece is evaluated
by the kernel (`decide +kernel`) in its own theorem and the pieces are glued by `cover2_step`
(machine-generated block; fuel 45 at the root).  Terminal boxes: K₀ = 1200: 639 + 201;
K₀ = 1040: 1994 + 325. -/

theorem cov1200_t_LLLLLLLLLLL : cover2 1200 true 34 (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL root))))))))))) = true := by decide +kernel
theorem cov1200_t_LLLLLLLLLLR : cover2 1200 true 34 (splitR (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL root))))))))))) = true := by decide +kernel
theorem cov1200_t_LLLLLLLLLL : cover2 1200 true 35 (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL root)))))))))) = true :=
  cover2_step cov1200_t_LLLLLLLLLLL cov1200_t_LLLLLLLLLLR
theorem cov1200_t_LLLLLLLLLR : cover2 1200 true 35 (splitR (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL root)))))))))) = true := by decide +kernel
theorem cov1200_t_LLLLLLLLL : cover2 1200 true 36 (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL root))))))))) = true :=
  cover2_step cov1200_t_LLLLLLLLLL cov1200_t_LLLLLLLLLR
theorem cov1200_t_LLLLLLLLRLL : cover2 1200 true 34 (splitL (splitL (splitR (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL root))))))))))) = true := by decide +kernel
theorem cov1200_t_LLLLLLLLRLR : cover2 1200 true 34 (splitR (splitL (splitR (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL root))))))))))) = true := by decide +kernel
theorem cov1200_t_LLLLLLLLRL : cover2 1200 true 35 (splitL (splitR (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL root)))))))))) = true :=
  cover2_step cov1200_t_LLLLLLLLRLL cov1200_t_LLLLLLLLRLR
theorem cov1200_t_LLLLLLLLRR : cover2 1200 true 35 (splitR (splitR (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL root)))))))))) = true := by decide +kernel
theorem cov1200_t_LLLLLLLLR : cover2 1200 true 36 (splitR (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL root))))))))) = true :=
  cover2_step cov1200_t_LLLLLLLLRL cov1200_t_LLLLLLLLRR
theorem cov1200_t_LLLLLLLL : cover2 1200 true 37 (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL root)))))))) = true :=
  cover2_step cov1200_t_LLLLLLLLL cov1200_t_LLLLLLLLR
theorem cov1200_t_LLLLLLLR : cover2 1200 true 37 (splitR (splitL (splitL (splitL (splitL (splitL (splitL (splitL root)))))))) = true := by decide +kernel
theorem cov1200_t_LLLLLLL : cover2 1200 true 38 (splitL (splitL (splitL (splitL (splitL (splitL (splitL root))))))) = true :=
  cover2_step cov1200_t_LLLLLLLL cov1200_t_LLLLLLLR
theorem cov1200_t_LLLLLLR : cover2 1200 true 38 (splitR (splitL (splitL (splitL (splitL (splitL (splitL root))))))) = true := by decide +kernel
theorem cov1200_t_LLLLLL : cover2 1200 true 39 (splitL (splitL (splitL (splitL (splitL (splitL root)))))) = true :=
  cover2_step cov1200_t_LLLLLLL cov1200_t_LLLLLLR
theorem cov1200_t_LLLLLR : cover2 1200 true 39 (splitR (splitL (splitL (splitL (splitL (splitL root)))))) = true := by decide +kernel
theorem cov1200_t_LLLLL : cover2 1200 true 40 (splitL (splitL (splitL (splitL (splitL root))))) = true :=
  cover2_step cov1200_t_LLLLLL cov1200_t_LLLLLR
theorem cov1200_t_LLLLRLLLLLLL : cover2 1200 true 33 (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitL root)))))))))))) = true := by decide +kernel
theorem cov1200_t_LLLLRLLLLLLR : cover2 1200 true 33 (splitR (splitL (splitL (splitL (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitL root)))))))))))) = true := by decide +kernel
theorem cov1200_t_LLLLRLLLLLL : cover2 1200 true 34 (splitL (splitL (splitL (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitL root))))))))))) = true :=
  cover2_step cov1200_t_LLLLRLLLLLLL cov1200_t_LLLLRLLLLLLR
theorem cov1200_t_LLLLRLLLLLR : cover2 1200 true 34 (splitR (splitL (splitL (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitL root))))))))))) = true := by decide +kernel
theorem cov1200_t_LLLLRLLLLL : cover2 1200 true 35 (splitL (splitL (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitL root)))))))))) = true :=
  cover2_step cov1200_t_LLLLRLLLLLL cov1200_t_LLLLRLLLLLR
theorem cov1200_t_LLLLRLLLLR : cover2 1200 true 35 (splitR (splitL (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitL root)))))))))) = true := by decide +kernel
theorem cov1200_t_LLLLRLLLL : cover2 1200 true 36 (splitL (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitL root))))))))) = true :=
  cover2_step cov1200_t_LLLLRLLLLL cov1200_t_LLLLRLLLLR
theorem cov1200_t_LLLLRLLLRLLLL : cover2 1200 true 32 (splitL (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitL root))))))))))))) = true := by decide +kernel
theorem cov1200_t_LLLLRLLLRLLLR : cover2 1200 true 32 (splitR (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitL root))))))))))))) = true := by decide +kernel
theorem cov1200_t_LLLLRLLLRLLL : cover2 1200 true 33 (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitL root)))))))))))) = true :=
  cover2_step cov1200_t_LLLLRLLLRLLLL cov1200_t_LLLLRLLLRLLLR
theorem cov1200_t_LLLLRLLLRLLR : cover2 1200 true 33 (splitR (splitL (splitL (splitR (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitL root)))))))))))) = true := by decide +kernel
theorem cov1200_t_LLLLRLLLRLL : cover2 1200 true 34 (splitL (splitL (splitR (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitL root))))))))))) = true :=
  cover2_step cov1200_t_LLLLRLLLRLLL cov1200_t_LLLLRLLLRLLR
theorem cov1200_t_LLLLRLLLRLR : cover2 1200 true 34 (splitR (splitL (splitR (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitL root))))))))))) = true := by decide +kernel
theorem cov1200_t_LLLLRLLLRL : cover2 1200 true 35 (splitL (splitR (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitL root)))))))))) = true :=
  cover2_step cov1200_t_LLLLRLLLRLL cov1200_t_LLLLRLLLRLR
theorem cov1200_t_LLLLRLLLRR : cover2 1200 true 35 (splitR (splitR (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitL root)))))))))) = true := by decide +kernel
theorem cov1200_t_LLLLRLLLR : cover2 1200 true 36 (splitR (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitL root))))))))) = true :=
  cover2_step cov1200_t_LLLLRLLLRL cov1200_t_LLLLRLLLRR
theorem cov1200_t_LLLLRLLL : cover2 1200 true 37 (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitL root)))))))) = true :=
  cover2_step cov1200_t_LLLLRLLLL cov1200_t_LLLLRLLLR
theorem cov1200_t_LLLLRLLR : cover2 1200 true 37 (splitR (splitL (splitL (splitR (splitL (splitL (splitL (splitL root)))))))) = true := by decide +kernel
theorem cov1200_t_LLLLRLL : cover2 1200 true 38 (splitL (splitL (splitR (splitL (splitL (splitL (splitL root))))))) = true :=
  cover2_step cov1200_t_LLLLRLLL cov1200_t_LLLLRLLR
theorem cov1200_t_LLLLRLR : cover2 1200 true 38 (splitR (splitL (splitR (splitL (splitL (splitL (splitL root))))))) = true := by decide +kernel
theorem cov1200_t_LLLLRL : cover2 1200 true 39 (splitL (splitR (splitL (splitL (splitL (splitL root)))))) = true :=
  cover2_step cov1200_t_LLLLRLL cov1200_t_LLLLRLR
theorem cov1200_t_LLLLRR : cover2 1200 true 39 (splitR (splitR (splitL (splitL (splitL (splitL root)))))) = true := by decide +kernel
theorem cov1200_t_LLLLR : cover2 1200 true 40 (splitR (splitL (splitL (splitL (splitL root))))) = true :=
  cover2_step cov1200_t_LLLLRL cov1200_t_LLLLRR
theorem cov1200_t_LLLL : cover2 1200 true 41 (splitL (splitL (splitL (splitL root)))) = true :=
  cover2_step cov1200_t_LLLLL cov1200_t_LLLLR
theorem cov1200_t_LLLR : cover2 1200 true 41 (splitR (splitL (splitL (splitL root)))) = true := by decide +kernel
theorem cov1200_t_LLL : cover2 1200 true 42 (splitL (splitL (splitL root))) = true :=
  cover2_step cov1200_t_LLLL cov1200_t_LLLR
theorem cov1200_t_LLR : cover2 1200 true 42 (splitR (splitL (splitL root))) = true := by decide +kernel
theorem cov1200_t_LL : cover2 1200 true 43 (splitL (splitL root)) = true :=
  cover2_step cov1200_t_LLL cov1200_t_LLR
theorem cov1200_t_LR : cover2 1200 true 43 (splitR (splitL root)) = true := by decide +kernel
theorem cov1200_t_L : cover2 1200 true 44 (splitL root) = true :=
  cover2_step cov1200_t_LL cov1200_t_LR
theorem cov1200_t_RLLLLLLLLL : cover2 1200 true 35 (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitR root)))))))))) = true := by decide +kernel
theorem cov1200_t_RLLLLLLLLR : cover2 1200 true 35 (splitR (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitR root)))))))))) = true := by decide +kernel
theorem cov1200_t_RLLLLLLLL : cover2 1200 true 36 (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitR root))))))))) = true :=
  cover2_step cov1200_t_RLLLLLLLLL cov1200_t_RLLLLLLLLR
theorem cov1200_t_RLLLLLLLR : cover2 1200 true 36 (splitR (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitR root))))))))) = true := by decide +kernel
theorem cov1200_t_RLLLLLLL : cover2 1200 true 37 (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitR root)))))))) = true :=
  cover2_step cov1200_t_RLLLLLLLL cov1200_t_RLLLLLLLR
theorem cov1200_t_RLLLLLLR : cover2 1200 true 37 (splitR (splitL (splitL (splitL (splitL (splitL (splitL (splitR root)))))))) = true := by decide +kernel
theorem cov1200_t_RLLLLLL : cover2 1200 true 38 (splitL (splitL (splitL (splitL (splitL (splitL (splitR root))))))) = true :=
  cover2_step cov1200_t_RLLLLLLL cov1200_t_RLLLLLLR
theorem cov1200_t_RLLLLLR : cover2 1200 true 38 (splitR (splitL (splitL (splitL (splitL (splitL (splitR root))))))) = true := by decide +kernel
theorem cov1200_t_RLLLLL : cover2 1200 true 39 (splitL (splitL (splitL (splitL (splitL (splitR root)))))) = true :=
  cover2_step cov1200_t_RLLLLLL cov1200_t_RLLLLLR
theorem cov1200_t_RLLLLR : cover2 1200 true 39 (splitR (splitL (splitL (splitL (splitL (splitR root)))))) = true := by decide +kernel
theorem cov1200_t_RLLLL : cover2 1200 true 40 (splitL (splitL (splitL (splitL (splitR root))))) = true :=
  cover2_step cov1200_t_RLLLLL cov1200_t_RLLLLR
theorem cov1200_t_RLLLRLL : cover2 1200 true 38 (splitL (splitL (splitR (splitL (splitL (splitL (splitR root))))))) = true := by decide +kernel
theorem cov1200_t_RLLLRLR : cover2 1200 true 38 (splitR (splitL (splitR (splitL (splitL (splitL (splitR root))))))) = true := by decide +kernel
theorem cov1200_t_RLLLRL : cover2 1200 true 39 (splitL (splitR (splitL (splitL (splitL (splitR root)))))) = true :=
  cover2_step cov1200_t_RLLLRLL cov1200_t_RLLLRLR
theorem cov1200_t_RLLLRR : cover2 1200 true 39 (splitR (splitR (splitL (splitL (splitL (splitR root)))))) = true := by decide +kernel
theorem cov1200_t_RLLLR : cover2 1200 true 40 (splitR (splitL (splitL (splitL (splitR root))))) = true :=
  cover2_step cov1200_t_RLLLRL cov1200_t_RLLLRR
theorem cov1200_t_RLLL : cover2 1200 true 41 (splitL (splitL (splitL (splitR root)))) = true :=
  cover2_step cov1200_t_RLLLL cov1200_t_RLLLR
theorem cov1200_t_RLLR : cover2 1200 true 41 (splitR (splitL (splitL (splitR root)))) = true := by decide +kernel
theorem cov1200_t_RLL : cover2 1200 true 42 (splitL (splitL (splitR root))) = true :=
  cover2_step cov1200_t_RLLL cov1200_t_RLLR
theorem cov1200_t_RLR : cover2 1200 true 42 (splitR (splitL (splitR root))) = true := by decide +kernel
theorem cov1200_t_RL : cover2 1200 true 43 (splitL (splitR root)) = true :=
  cover2_step cov1200_t_RLL cov1200_t_RLR
theorem cov1200_t_RR : cover2 1200 true 43 (splitR (splitR root)) = true := by decide +kernel
theorem cov1200_t_R : cover2 1200 true 44 (splitR root) = true :=
  cover2_step cov1200_t_RL cov1200_t_RR
theorem cov1200_t_root : cover2 1200 true 45 root = true :=
  cover2_step cov1200_t_L cov1200_t_R
theorem cov1200_f_LLLLLLLLL : cover2 1200 false 36 (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL root))))))))) = true := by decide +kernel
theorem cov1200_f_LLLLLLLLR : cover2 1200 false 36 (splitR (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL root))))))))) = true := by decide +kernel
theorem cov1200_f_LLLLLLLL : cover2 1200 false 37 (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL root)))))))) = true :=
  cover2_step cov1200_f_LLLLLLLLL cov1200_f_LLLLLLLLR
theorem cov1200_f_LLLLLLLR : cover2 1200 false 37 (splitR (splitL (splitL (splitL (splitL (splitL (splitL (splitL root)))))))) = true := by decide +kernel
theorem cov1200_f_LLLLLLL : cover2 1200 false 38 (splitL (splitL (splitL (splitL (splitL (splitL (splitL root))))))) = true :=
  cover2_step cov1200_f_LLLLLLLL cov1200_f_LLLLLLLR
theorem cov1200_f_LLLLLLR : cover2 1200 false 38 (splitR (splitL (splitL (splitL (splitL (splitL (splitL root))))))) = true := by decide +kernel
theorem cov1200_f_LLLLLL : cover2 1200 false 39 (splitL (splitL (splitL (splitL (splitL (splitL root)))))) = true :=
  cover2_step cov1200_f_LLLLLLL cov1200_f_LLLLLLR
theorem cov1200_f_LLLLLR : cover2 1200 false 39 (splitR (splitL (splitL (splitL (splitL (splitL root)))))) = true := by decide +kernel
theorem cov1200_f_LLLLL : cover2 1200 false 40 (splitL (splitL (splitL (splitL (splitL root))))) = true :=
  cover2_step cov1200_f_LLLLLL cov1200_f_LLLLLR
theorem cov1200_f_LLLLR : cover2 1200 false 40 (splitR (splitL (splitL (splitL (splitL root))))) = true := by decide +kernel
theorem cov1200_f_LLLL : cover2 1200 false 41 (splitL (splitL (splitL (splitL root)))) = true :=
  cover2_step cov1200_f_LLLLL cov1200_f_LLLLR
theorem cov1200_f_LLLR : cover2 1200 false 41 (splitR (splitL (splitL (splitL root)))) = true := by decide +kernel
theorem cov1200_f_LLL : cover2 1200 false 42 (splitL (splitL (splitL root))) = true :=
  cover2_step cov1200_f_LLLL cov1200_f_LLLR
theorem cov1200_f_LLR : cover2 1200 false 42 (splitR (splitL (splitL root))) = true := by decide +kernel
theorem cov1200_f_LL : cover2 1200 false 43 (splitL (splitL root)) = true :=
  cover2_step cov1200_f_LLL cov1200_f_LLR
theorem cov1200_f_LR : cover2 1200 false 43 (splitR (splitL root)) = true := by decide +kernel
theorem cov1200_f_L : cover2 1200 false 44 (splitL root) = true :=
  cover2_step cov1200_f_LL cov1200_f_LR
theorem cov1200_f_R : cover2 1200 false 44 (splitR root) = true := by decide +kernel
theorem cov1200_f_root : cover2 1200 false 45 root = true :=
  cover2_step cov1200_f_L cov1200_f_R

theorem cover_root_1200 : cover2 1200 true 45 root = true ∧ cover2 1200 false 45 root = true :=
  ⟨cov1200_t_root, cov1200_f_root⟩

theorem cov1040_t_LLLLLLLLLLLLLLLLL : cover2 1040 true 28 (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL root))))))))))))))))) = true := by decide +kernel
theorem cov1040_t_LLLLLLLLLLLLLLLLR : cover2 1040 true 28 (splitR (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL root))))))))))))))))) = true := by decide +kernel
theorem cov1040_t_LLLLLLLLLLLLLLLL : cover2 1040 true 29 (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL root)))))))))))))))) = true :=
  cover2_step cov1040_t_LLLLLLLLLLLLLLLLL cov1040_t_LLLLLLLLLLLLLLLLR
theorem cov1040_t_LLLLLLLLLLLLLLLR : cover2 1040 true 29 (splitR (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL root)))))))))))))))) = true := by decide +kernel
theorem cov1040_t_LLLLLLLLLLLLLLL : cover2 1040 true 30 (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL root))))))))))))))) = true :=
  cover2_step cov1040_t_LLLLLLLLLLLLLLLL cov1040_t_LLLLLLLLLLLLLLLR
theorem cov1040_t_LLLLLLLLLLLLLLR : cover2 1040 true 30 (splitR (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL root))))))))))))))) = true := by decide +kernel
theorem cov1040_t_LLLLLLLLLLLLLL : cover2 1040 true 31 (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL root)))))))))))))) = true :=
  cover2_step cov1040_t_LLLLLLLLLLLLLLL cov1040_t_LLLLLLLLLLLLLLR
theorem cov1040_t_LLLLLLLLLLLLLR : cover2 1040 true 31 (splitR (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL root)))))))))))))) = true := by decide +kernel
theorem cov1040_t_LLLLLLLLLLLLL : cover2 1040 true 32 (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL root))))))))))))) = true :=
  cover2_step cov1040_t_LLLLLLLLLLLLLL cov1040_t_LLLLLLLLLLLLLR
theorem cov1040_t_LLLLLLLLLLLLRLL : cover2 1040 true 30 (splitL (splitL (splitR (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL root))))))))))))))) = true := by decide +kernel
theorem cov1040_t_LLLLLLLLLLLLRLR : cover2 1040 true 30 (splitR (splitL (splitR (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL root))))))))))))))) = true := by decide +kernel
theorem cov1040_t_LLLLLLLLLLLLRL : cover2 1040 true 31 (splitL (splitR (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL root)))))))))))))) = true :=
  cover2_step cov1040_t_LLLLLLLLLLLLRLL cov1040_t_LLLLLLLLLLLLRLR
theorem cov1040_t_LLLLLLLLLLLLRR : cover2 1040 true 31 (splitR (splitR (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL root)))))))))))))) = true := by decide +kernel
theorem cov1040_t_LLLLLLLLLLLLR : cover2 1040 true 32 (splitR (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL root))))))))))))) = true :=
  cover2_step cov1040_t_LLLLLLLLLLLLRL cov1040_t_LLLLLLLLLLLLRR
theorem cov1040_t_LLLLLLLLLLLL : cover2 1040 true 33 (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL root)))))))))))) = true :=
  cover2_step cov1040_t_LLLLLLLLLLLLL cov1040_t_LLLLLLLLLLLLR
theorem cov1040_t_LLLLLLLLLLLR : cover2 1040 true 33 (splitR (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL root)))))))))))) = true := by decide +kernel
theorem cov1040_t_LLLLLLLLLLL : cover2 1040 true 34 (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL root))))))))))) = true :=
  cover2_step cov1040_t_LLLLLLLLLLLL cov1040_t_LLLLLLLLLLLR
theorem cov1040_t_LLLLLLLLLLR : cover2 1040 true 34 (splitR (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL root))))))))))) = true := by decide +kernel
theorem cov1040_t_LLLLLLLLLL : cover2 1040 true 35 (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL root)))))))))) = true :=
  cover2_step cov1040_t_LLLLLLLLLLL cov1040_t_LLLLLLLLLLR
theorem cov1040_t_LLLLLLLLLR : cover2 1040 true 35 (splitR (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL root)))))))))) = true := by decide +kernel
theorem cov1040_t_LLLLLLLLL : cover2 1040 true 36 (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL root))))))))) = true :=
  cover2_step cov1040_t_LLLLLLLLLL cov1040_t_LLLLLLLLLR
theorem cov1040_t_LLLLLLLLRLLLLLL : cover2 1040 true 30 (splitL (splitL (splitL (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL root))))))))))))))) = true := by decide +kernel
theorem cov1040_t_LLLLLLLLRLLLLLR : cover2 1040 true 30 (splitR (splitL (splitL (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL root))))))))))))))) = true := by decide +kernel
theorem cov1040_t_LLLLLLLLRLLLLL : cover2 1040 true 31 (splitL (splitL (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL root)))))))))))))) = true :=
  cover2_step cov1040_t_LLLLLLLLRLLLLLL cov1040_t_LLLLLLLLRLLLLLR
theorem cov1040_t_LLLLLLLLRLLLLR : cover2 1040 true 31 (splitR (splitL (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL root)))))))))))))) = true := by decide +kernel
theorem cov1040_t_LLLLLLLLRLLLL : cover2 1040 true 32 (splitL (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL root))))))))))))) = true :=
  cover2_step cov1040_t_LLLLLLLLRLLLLL cov1040_t_LLLLLLLLRLLLLR
theorem cov1040_t_LLLLLLLLRLLLRLLLL : cover2 1040 true 28 (splitL (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL root))))))))))))))))) = true := by decide +kernel
theorem cov1040_t_LLLLLLLLRLLLRLLLR : cover2 1040 true 28 (splitR (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL root))))))))))))))))) = true := by decide +kernel
theorem cov1040_t_LLLLLLLLRLLLRLLL : cover2 1040 true 29 (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL root)))))))))))))))) = true :=
  cover2_step cov1040_t_LLLLLLLLRLLLRLLLL cov1040_t_LLLLLLLLRLLLRLLLR
theorem cov1040_t_LLLLLLLLRLLLRLLR : cover2 1040 true 29 (splitR (splitL (splitL (splitR (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL root)))))))))))))))) = true := by decide +kernel
theorem cov1040_t_LLLLLLLLRLLLRLL : cover2 1040 true 30 (splitL (splitL (splitR (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL root))))))))))))))) = true :=
  cover2_step cov1040_t_LLLLLLLLRLLLRLLL cov1040_t_LLLLLLLLRLLLRLLR
theorem cov1040_t_LLLLLLLLRLLLRLR : cover2 1040 true 30 (splitR (splitL (splitR (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL root))))))))))))))) = true := by decide +kernel
theorem cov1040_t_LLLLLLLLRLLLRL : cover2 1040 true 31 (splitL (splitR (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL root)))))))))))))) = true :=
  cover2_step cov1040_t_LLLLLLLLRLLLRLL cov1040_t_LLLLLLLLRLLLRLR
theorem cov1040_t_LLLLLLLLRLLLRR : cover2 1040 true 31 (splitR (splitR (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL root)))))))))))))) = true := by decide +kernel
theorem cov1040_t_LLLLLLLLRLLLR : cover2 1040 true 32 (splitR (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL root))))))))))))) = true :=
  cover2_step cov1040_t_LLLLLLLLRLLLRL cov1040_t_LLLLLLLLRLLLRR
theorem cov1040_t_LLLLLLLLRLLL : cover2 1040 true 33 (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL root)))))))))))) = true :=
  cover2_step cov1040_t_LLLLLLLLRLLLL cov1040_t_LLLLLLLLRLLLR
theorem cov1040_t_LLLLLLLLRLLR : cover2 1040 true 33 (splitR (splitL (splitL (splitR (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL root)))))))))))) = true := by decide +kernel
theorem cov1040_t_LLLLLLLLRLL : cover2 1040 true 34 (splitL (splitL (splitR (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL root))))))))))) = true :=
  cover2_step cov1040_t_LLLLLLLLRLLL cov1040_t_LLLLLLLLRLLR
theorem cov1040_t_LLLLLLLLRLR : cover2 1040 true 34 (splitR (splitL (splitR (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL root))))))))))) = true := by decide +kernel
theorem cov1040_t_LLLLLLLLRL : cover2 1040 true 35 (splitL (splitR (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL root)))))))))) = true :=
  cover2_step cov1040_t_LLLLLLLLRLL cov1040_t_LLLLLLLLRLR
theorem cov1040_t_LLLLLLLLRR : cover2 1040 true 35 (splitR (splitR (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL root)))))))))) = true := by decide +kernel
theorem cov1040_t_LLLLLLLLR : cover2 1040 true 36 (splitR (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL root))))))))) = true :=
  cover2_step cov1040_t_LLLLLLLLRL cov1040_t_LLLLLLLLRR
theorem cov1040_t_LLLLLLLL : cover2 1040 true 37 (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL root)))))))) = true :=
  cover2_step cov1040_t_LLLLLLLLL cov1040_t_LLLLLLLLR
theorem cov1040_t_LLLLLLLR : cover2 1040 true 37 (splitR (splitL (splitL (splitL (splitL (splitL (splitL (splitL root)))))))) = true := by decide +kernel
theorem cov1040_t_LLLLLLL : cover2 1040 true 38 (splitL (splitL (splitL (splitL (splitL (splitL (splitL root))))))) = true :=
  cover2_step cov1040_t_LLLLLLLL cov1040_t_LLLLLLLR
theorem cov1040_t_LLLLLLR : cover2 1040 true 38 (splitR (splitL (splitL (splitL (splitL (splitL (splitL root))))))) = true := by decide +kernel
theorem cov1040_t_LLLLLL : cover2 1040 true 39 (splitL (splitL (splitL (splitL (splitL (splitL root)))))) = true :=
  cover2_step cov1040_t_LLLLLLL cov1040_t_LLLLLLR
theorem cov1040_t_LLLLLR : cover2 1040 true 39 (splitR (splitL (splitL (splitL (splitL (splitL root)))))) = true := by decide +kernel
theorem cov1040_t_LLLLL : cover2 1040 true 40 (splitL (splitL (splitL (splitL (splitL root))))) = true :=
  cover2_step cov1040_t_LLLLLL cov1040_t_LLLLLR
theorem cov1040_t_LLLLRLLLLLLLLLLLL : cover2 1040 true 28 (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitL root))))))))))))))))) = true := by decide +kernel
theorem cov1040_t_LLLLRLLLLLLLLLLLR : cover2 1040 true 28 (splitR (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitL root))))))))))))))))) = true := by decide +kernel
theorem cov1040_t_LLLLRLLLLLLLLLLL : cover2 1040 true 29 (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitL root)))))))))))))))) = true :=
  cover2_step cov1040_t_LLLLRLLLLLLLLLLLL cov1040_t_LLLLRLLLLLLLLLLLR
theorem cov1040_t_LLLLRLLLLLLLLLLR : cover2 1040 true 29 (splitR (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitL root)))))))))))))))) = true := by decide +kernel
theorem cov1040_t_LLLLRLLLLLLLLLL : cover2 1040 true 30 (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitL root))))))))))))))) = true :=
  cover2_step cov1040_t_LLLLRLLLLLLLLLLL cov1040_t_LLLLRLLLLLLLLLLR
theorem cov1040_t_LLLLRLLLLLLLLLR : cover2 1040 true 30 (splitR (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitL root))))))))))))))) = true := by decide +kernel
theorem cov1040_t_LLLLRLLLLLLLLL : cover2 1040 true 31 (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitL root)))))))))))))) = true :=
  cover2_step cov1040_t_LLLLRLLLLLLLLLL cov1040_t_LLLLRLLLLLLLLLR
theorem cov1040_t_LLLLRLLLLLLLLR : cover2 1040 true 31 (splitR (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitL root)))))))))))))) = true := by decide +kernel
theorem cov1040_t_LLLLRLLLLLLLL : cover2 1040 true 32 (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitL root))))))))))))) = true :=
  cover2_step cov1040_t_LLLLRLLLLLLLLL cov1040_t_LLLLRLLLLLLLLR
theorem cov1040_t_LLLLRLLLLLLLRLLLL : cover2 1040 true 28 (splitL (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitL root))))))))))))))))) = true := by decide +kernel
theorem cov1040_t_LLLLRLLLLLLLRLLLRL : cover2 1040 true 27 (splitL (splitR (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitL root)))))))))))))))))) = true := by decide +kernel
theorem cov1040_t_LLLLRLLLLLLLRLLLRRLL : cover2 1040 true 25 (splitL (splitL (splitR (splitR (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitL root)))))))))))))))))))) = true := by decide +kernel
theorem cov1040_t_LLLLRLLLLLLLRLLLRRLR : cover2 1040 true 25 (splitR (splitL (splitR (splitR (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitL root)))))))))))))))))))) = true := by decide +kernel
theorem cov1040_t_LLLLRLLLLLLLRLLLRRL : cover2 1040 true 26 (splitL (splitR (splitR (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitL root))))))))))))))))))) = true :=
  cover2_step cov1040_t_LLLLRLLLLLLLRLLLRRLL cov1040_t_LLLLRLLLLLLLRLLLRRLR
theorem cov1040_t_LLLLRLLLLLLLRLLLRRR : cover2 1040 true 26 (splitR (splitR (splitR (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitL root))))))))))))))))))) = true := by decide +kernel
theorem cov1040_t_LLLLRLLLLLLLRLLLRR : cover2 1040 true 27 (splitR (splitR (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitL root)))))))))))))))))) = true :=
  cover2_step cov1040_t_LLLLRLLLLLLLRLLLRRL cov1040_t_LLLLRLLLLLLLRLLLRRR
theorem cov1040_t_LLLLRLLLLLLLRLLLR : cover2 1040 true 28 (splitR (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitL root))))))))))))))))) = true :=
  cover2_step cov1040_t_LLLLRLLLLLLLRLLLRL cov1040_t_LLLLRLLLLLLLRLLLRR
theorem cov1040_t_LLLLRLLLLLLLRLLL : cover2 1040 true 29 (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitL root)))))))))))))))) = true :=
  cover2_step cov1040_t_LLLLRLLLLLLLRLLLL cov1040_t_LLLLRLLLLLLLRLLLR
theorem cov1040_t_LLLLRLLLLLLLRLLR : cover2 1040 true 29 (splitR (splitL (splitL (splitR (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitL root)))))))))))))))) = true := by decide +kernel
theorem cov1040_t_LLLLRLLLLLLLRLL : cover2 1040 true 30 (splitL (splitL (splitR (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitL root))))))))))))))) = true :=
  cover2_step cov1040_t_LLLLRLLLLLLLRLLL cov1040_t_LLLLRLLLLLLLRLLR
theorem cov1040_t_LLLLRLLLLLLLRLR : cover2 1040 true 30 (splitR (splitL (splitR (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitL root))))))))))))))) = true := by decide +kernel
theorem cov1040_t_LLLLRLLLLLLLRL : cover2 1040 true 31 (splitL (splitR (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitL root)))))))))))))) = true :=
  cover2_step cov1040_t_LLLLRLLLLLLLRLL cov1040_t_LLLLRLLLLLLLRLR
theorem cov1040_t_LLLLRLLLLLLLRR : cover2 1040 true 31 (splitR (splitR (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitL root)))))))))))))) = true := by decide +kernel
theorem cov1040_t_LLLLRLLLLLLLR : cover2 1040 true 32 (splitR (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitL root))))))))))))) = true :=
  cover2_step cov1040_t_LLLLRLLLLLLLRL cov1040_t_LLLLRLLLLLLLRR
theorem cov1040_t_LLLLRLLLLLLL : cover2 1040 true 33 (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitL root)))))))))))) = true :=
  cover2_step cov1040_t_LLLLRLLLLLLLL cov1040_t_LLLLRLLLLLLLR
theorem cov1040_t_LLLLRLLLLLLR : cover2 1040 true 33 (splitR (splitL (splitL (splitL (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitL root)))))))))))) = true := by decide +kernel
theorem cov1040_t_LLLLRLLLLLL : cover2 1040 true 34 (splitL (splitL (splitL (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitL root))))))))))) = true :=
  cover2_step cov1040_t_LLLLRLLLLLLL cov1040_t_LLLLRLLLLLLR
theorem cov1040_t_LLLLRLLLLLR : cover2 1040 true 34 (splitR (splitL (splitL (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitL root))))))))))) = true := by decide +kernel
theorem cov1040_t_LLLLRLLLLL : cover2 1040 true 35 (splitL (splitL (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitL root)))))))))) = true :=
  cover2_step cov1040_t_LLLLRLLLLLL cov1040_t_LLLLRLLLLLR
theorem cov1040_t_LLLLRLLLLR : cover2 1040 true 35 (splitR (splitL (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitL root)))))))))) = true := by decide +kernel
theorem cov1040_t_LLLLRLLLL : cover2 1040 true 36 (splitL (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitL root))))))))) = true :=
  cover2_step cov1040_t_LLLLRLLLLL cov1040_t_LLLLRLLLLR
theorem cov1040_t_LLLLRLLLRLLLLLLLLL : cover2 1040 true 27 (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitL root)))))))))))))))))) = true := by decide +kernel
theorem cov1040_t_LLLLRLLLRLLLLLLLLRLLL : cover2 1040 true 24 (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitL root))))))))))))))))))))) = true := by decide +kernel
theorem cov1040_t_LLLLRLLLRLLLLLLLLRLLR : cover2 1040 true 24 (splitR (splitL (splitL (splitR (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitL root))))))))))))))))))))) = true := by decide +kernel
theorem cov1040_t_LLLLRLLLRLLLLLLLLRLL : cover2 1040 true 25 (splitL (splitL (splitR (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitL root)))))))))))))))))))) = true :=
  cover2_step cov1040_t_LLLLRLLLRLLLLLLLLRLLL cov1040_t_LLLLRLLLRLLLLLLLLRLLR
theorem cov1040_t_LLLLRLLLRLLLLLLLLRLR : cover2 1040 true 25 (splitR (splitL (splitR (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitL root)))))))))))))))))))) = true := by decide +kernel
theorem cov1040_t_LLLLRLLLRLLLLLLLLRL : cover2 1040 true 26 (splitL (splitR (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitL root))))))))))))))))))) = true :=
  cover2_step cov1040_t_LLLLRLLLRLLLLLLLLRLL cov1040_t_LLLLRLLLRLLLLLLLLRLR
theorem cov1040_t_LLLLRLLLRLLLLLLLLRR : cover2 1040 true 26 (splitR (splitR (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitL root))))))))))))))))))) = true := by decide +kernel
theorem cov1040_t_LLLLRLLLRLLLLLLLLR : cover2 1040 true 27 (splitR (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitL root)))))))))))))))))) = true :=
  cover2_step cov1040_t_LLLLRLLLRLLLLLLLLRL cov1040_t_LLLLRLLLRLLLLLLLLRR
theorem cov1040_t_LLLLRLLLRLLLLLLLL : cover2 1040 true 28 (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitL root))))))))))))))))) = true :=
  cover2_step cov1040_t_LLLLRLLLRLLLLLLLLL cov1040_t_LLLLRLLLRLLLLLLLLR
theorem cov1040_t_LLLLRLLLRLLLLLLLRL : cover2 1040 true 27 (splitL (splitR (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitL root)))))))))))))))))) = true := by decide +kernel
theorem cov1040_t_LLLLRLLLRLLLLLLLRRLLLL : cover2 1040 true 23 (splitL (splitL (splitL (splitL (splitR (splitR (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitL root)))))))))))))))))))))) = true := by decide +kernel
theorem cov1040_t_LLLLRLLLRLLLLLLLRRLLLR : cover2 1040 true 23 (splitR (splitL (splitL (splitL (splitR (splitR (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitL root)))))))))))))))))))))) = true := by decide +kernel
theorem cov1040_t_LLLLRLLLRLLLLLLLRRLLL : cover2 1040 true 24 (splitL (splitL (splitL (splitR (splitR (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitL root))))))))))))))))))))) = true :=
  cover2_step cov1040_t_LLLLRLLLRLLLLLLLRRLLLL cov1040_t_LLLLRLLLRLLLLLLLRRLLLR
theorem cov1040_t_LLLLRLLLRLLLLLLLRRLLRLL : cover2 1040 true 22 (splitL (splitL (splitR (splitL (splitL (splitR (splitR (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitL root))))))))))))))))))))))) = true := by decide +kernel
theorem cov1040_t_LLLLRLLLRLLLLLLLRRLLRLR : cover2 1040 true 22 (splitR (splitL (splitR (splitL (splitL (splitR (splitR (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitL root))))))))))))))))))))))) = true := by decide +kernel
theorem cov1040_t_LLLLRLLLRLLLLLLLRRLLRL : cover2 1040 true 23 (splitL (splitR (splitL (splitL (splitR (splitR (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitL root)))))))))))))))))))))) = true :=
  cover2_step cov1040_t_LLLLRLLLRLLLLLLLRRLLRLL cov1040_t_LLLLRLLLRLLLLLLLRRLLRLR
theorem cov1040_t_LLLLRLLLRLLLLLLLRRLLRR : cover2 1040 true 23 (splitR (splitR (splitL (splitL (splitR (splitR (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitL root)))))))))))))))))))))) = true := by decide +kernel
theorem cov1040_t_LLLLRLLLRLLLLLLLRRLLR : cover2 1040 true 24 (splitR (splitL (splitL (splitR (splitR (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitL root))))))))))))))))))))) = true :=
  cover2_step cov1040_t_LLLLRLLLRLLLLLLLRRLLRL cov1040_t_LLLLRLLLRLLLLLLLRRLLRR
theorem cov1040_t_LLLLRLLLRLLLLLLLRRLL : cover2 1040 true 25 (splitL (splitL (splitR (splitR (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitL root)))))))))))))))))))) = true :=
  cover2_step cov1040_t_LLLLRLLLRLLLLLLLRRLLL cov1040_t_LLLLRLLLRLLLLLLLRRLLR
theorem cov1040_t_LLLLRLLLRLLLLLLLRRLR : cover2 1040 true 25 (splitR (splitL (splitR (splitR (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitL root)))))))))))))))))))) = true := by decide +kernel
theorem cov1040_t_LLLLRLLLRLLLLLLLRRL : cover2 1040 true 26 (splitL (splitR (splitR (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitL root))))))))))))))))))) = true :=
  cover2_step cov1040_t_LLLLRLLLRLLLLLLLRRLL cov1040_t_LLLLRLLLRLLLLLLLRRLR
theorem cov1040_t_LLLLRLLLRLLLLLLLRRR : cover2 1040 true 26 (splitR (splitR (splitR (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitL root))))))))))))))))))) = true := by decide +kernel
theorem cov1040_t_LLLLRLLLRLLLLLLLRR : cover2 1040 true 27 (splitR (splitR (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitL root)))))))))))))))))) = true :=
  cover2_step cov1040_t_LLLLRLLLRLLLLLLLRRL cov1040_t_LLLLRLLLRLLLLLLLRRR
theorem cov1040_t_LLLLRLLLRLLLLLLLR : cover2 1040 true 28 (splitR (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitL root))))))))))))))))) = true :=
  cover2_step cov1040_t_LLLLRLLLRLLLLLLLRL cov1040_t_LLLLRLLLRLLLLLLLRR
theorem cov1040_t_LLLLRLLLRLLLLLLL : cover2 1040 true 29 (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitL root)))))))))))))))) = true :=
  cover2_step cov1040_t_LLLLRLLLRLLLLLLLL cov1040_t_LLLLRLLLRLLLLLLLR
theorem cov1040_t_LLLLRLLLRLLLLLLR : cover2 1040 true 29 (splitR (splitL (splitL (splitL (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitL root)))))))))))))))) = true := by decide +kernel
theorem cov1040_t_LLLLRLLLRLLLLLL : cover2 1040 true 30 (splitL (splitL (splitL (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitL root))))))))))))))) = true :=
  cover2_step cov1040_t_LLLLRLLLRLLLLLLL cov1040_t_LLLLRLLLRLLLLLLR
theorem cov1040_t_LLLLRLLLRLLLLLR : cover2 1040 true 30 (splitR (splitL (splitL (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitL root))))))))))))))) = true := by decide +kernel
theorem cov1040_t_LLLLRLLLRLLLLL : cover2 1040 true 31 (splitL (splitL (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitL root)))))))))))))) = true :=
  cover2_step cov1040_t_LLLLRLLLRLLLLLL cov1040_t_LLLLRLLLRLLLLLR
theorem cov1040_t_LLLLRLLLRLLLLR : cover2 1040 true 31 (splitR (splitL (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitL root)))))))))))))) = true := by decide +kernel
theorem cov1040_t_LLLLRLLLRLLLL : cover2 1040 true 32 (splitL (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitL root))))))))))))) = true :=
  cover2_step cov1040_t_LLLLRLLLRLLLLL cov1040_t_LLLLRLLLRLLLLR
theorem cov1040_t_LLLLRLLLRLLLRLLLLL : cover2 1040 true 27 (splitL (splitL (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitL root)))))))))))))))))) = true := by decide +kernel
theorem cov1040_t_LLLLRLLLRLLLRLLLLRLLL : cover2 1040 true 24 (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitL root))))))))))))))))))))) = true := by decide +kernel
theorem cov1040_t_LLLLRLLLRLLLRLLLLRLLR : cover2 1040 true 24 (splitR (splitL (splitL (splitR (splitL (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitL root))))))))))))))))))))) = true := by decide +kernel
theorem cov1040_t_LLLLRLLLRLLLRLLLLRLL : cover2 1040 true 25 (splitL (splitL (splitR (splitL (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitL root)))))))))))))))))))) = true :=
  cover2_step cov1040_t_LLLLRLLLRLLLRLLLLRLLL cov1040_t_LLLLRLLLRLLLRLLLLRLLR
theorem cov1040_t_LLLLRLLLRLLLRLLLLRLR : cover2 1040 true 25 (splitR (splitL (splitR (splitL (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitL root)))))))))))))))))))) = true := by decide +kernel
theorem cov1040_t_LLLLRLLLRLLLRLLLLRL : cover2 1040 true 26 (splitL (splitR (splitL (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitL root))))))))))))))))))) = true :=
  cover2_step cov1040_t_LLLLRLLLRLLLRLLLLRLL cov1040_t_LLLLRLLLRLLLRLLLLRLR
theorem cov1040_t_LLLLRLLLRLLLRLLLLRR : cover2 1040 true 26 (splitR (splitR (splitL (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitL root))))))))))))))))))) = true := by decide +kernel
theorem cov1040_t_LLLLRLLLRLLLRLLLLR : cover2 1040 true 27 (splitR (splitL (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitL root)))))))))))))))))) = true :=
  cover2_step cov1040_t_LLLLRLLLRLLLRLLLLRL cov1040_t_LLLLRLLLRLLLRLLLLRR
theorem cov1040_t_LLLLRLLLRLLLRLLLL : cover2 1040 true 28 (splitL (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitL root))))))))))))))))) = true :=
  cover2_step cov1040_t_LLLLRLLLRLLLRLLLLL cov1040_t_LLLLRLLLRLLLRLLLLR
theorem cov1040_t_LLLLRLLLRLLLRLLLRL : cover2 1040 true 27 (splitL (splitR (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitL root)))))))))))))))))) = true := by decide +kernel
theorem cov1040_t_LLLLRLLLRLLLRLLLRRLL : cover2 1040 true 25 (splitL (splitL (splitR (splitR (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitL root)))))))))))))))))))) = true := by decide +kernel
theorem cov1040_t_LLLLRLLLRLLLRLLLRRLR : cover2 1040 true 25 (splitR (splitL (splitR (splitR (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitL root)))))))))))))))))))) = true := by decide +kernel
theorem cov1040_t_LLLLRLLLRLLLRLLLRRL : cover2 1040 true 26 (splitL (splitR (splitR (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitL root))))))))))))))))))) = true :=
  cover2_step cov1040_t_LLLLRLLLRLLLRLLLRRLL cov1040_t_LLLLRLLLRLLLRLLLRRLR
theorem cov1040_t_LLLLRLLLRLLLRLLLRRR : cover2 1040 true 26 (splitR (splitR (splitR (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitL root))))))))))))))))))) = true := by decide +kernel
theorem cov1040_t_LLLLRLLLRLLLRLLLRR : cover2 1040 true 27 (splitR (splitR (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitL root)))))))))))))))))) = true :=
  cover2_step cov1040_t_LLLLRLLLRLLLRLLLRRL cov1040_t_LLLLRLLLRLLLRLLLRRR
theorem cov1040_t_LLLLRLLLRLLLRLLLR : cover2 1040 true 28 (splitR (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitL root))))))))))))))))) = true :=
  cover2_step cov1040_t_LLLLRLLLRLLLRLLLRL cov1040_t_LLLLRLLLRLLLRLLLRR
theorem cov1040_t_LLLLRLLLRLLLRLLL : cover2 1040 true 29 (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitL root)))))))))))))))) = true :=
  cover2_step cov1040_t_LLLLRLLLRLLLRLLLL cov1040_t_LLLLRLLLRLLLRLLLR
theorem cov1040_t_LLLLRLLLRLLLRLLR : cover2 1040 true 29 (splitR (splitL (splitL (splitR (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitL root)))))))))))))))) = true := by decide +kernel
theorem cov1040_t_LLLLRLLLRLLLRLL : cover2 1040 true 30 (splitL (splitL (splitR (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitL root))))))))))))))) = true :=
  cover2_step cov1040_t_LLLLRLLLRLLLRLLL cov1040_t_LLLLRLLLRLLLRLLR
theorem cov1040_t_LLLLRLLLRLLLRLR : cover2 1040 true 30 (splitR (splitL (splitR (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitL root))))))))))))))) = true := by decide +kernel
theorem cov1040_t_LLLLRLLLRLLLRL : cover2 1040 true 31 (splitL (splitR (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitL root)))))))))))))) = true :=
  cover2_step cov1040_t_LLLLRLLLRLLLRLL cov1040_t_LLLLRLLLRLLLRLR
theorem cov1040_t_LLLLRLLLRLLLRR : cover2 1040 true 31 (splitR (splitR (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitL root)))))))))))))) = true := by decide +kernel
theorem cov1040_t_LLLLRLLLRLLLR : cover2 1040 true 32 (splitR (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitL root))))))))))))) = true :=
  cover2_step cov1040_t_LLLLRLLLRLLLRL cov1040_t_LLLLRLLLRLLLRR
theorem cov1040_t_LLLLRLLLRLLL : cover2 1040 true 33 (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitL root)))))))))))) = true :=
  cover2_step cov1040_t_LLLLRLLLRLLLL cov1040_t_LLLLRLLLRLLLR
theorem cov1040_t_LLLLRLLLRLLR : cover2 1040 true 33 (splitR (splitL (splitL (splitR (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitL root)))))))))))) = true := by decide +kernel
theorem cov1040_t_LLLLRLLLRLL : cover2 1040 true 34 (splitL (splitL (splitR (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitL root))))))))))) = true :=
  cover2_step cov1040_t_LLLLRLLLRLLL cov1040_t_LLLLRLLLRLLR
theorem cov1040_t_LLLLRLLLRLR : cover2 1040 true 34 (splitR (splitL (splitR (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitL root))))))))))) = true := by decide +kernel
theorem cov1040_t_LLLLRLLLRL : cover2 1040 true 35 (splitL (splitR (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitL root)))))))))) = true :=
  cover2_step cov1040_t_LLLLRLLLRLL cov1040_t_LLLLRLLLRLR
theorem cov1040_t_LLLLRLLLRR : cover2 1040 true 35 (splitR (splitR (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitL root)))))))))) = true := by decide +kernel
theorem cov1040_t_LLLLRLLLR : cover2 1040 true 36 (splitR (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitL root))))))))) = true :=
  cover2_step cov1040_t_LLLLRLLLRL cov1040_t_LLLLRLLLRR
theorem cov1040_t_LLLLRLLL : cover2 1040 true 37 (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitL root)))))))) = true :=
  cover2_step cov1040_t_LLLLRLLLL cov1040_t_LLLLRLLLR
theorem cov1040_t_LLLLRLLR : cover2 1040 true 37 (splitR (splitL (splitL (splitR (splitL (splitL (splitL (splitL root)))))))) = true := by decide +kernel
theorem cov1040_t_LLLLRLL : cover2 1040 true 38 (splitL (splitL (splitR (splitL (splitL (splitL (splitL root))))))) = true :=
  cover2_step cov1040_t_LLLLRLLL cov1040_t_LLLLRLLR
theorem cov1040_t_LLLLRLR : cover2 1040 true 38 (splitR (splitL (splitR (splitL (splitL (splitL (splitL root))))))) = true := by decide +kernel
theorem cov1040_t_LLLLRL : cover2 1040 true 39 (splitL (splitR (splitL (splitL (splitL (splitL root)))))) = true :=
  cover2_step cov1040_t_LLLLRLL cov1040_t_LLLLRLR
theorem cov1040_t_LLLLRR : cover2 1040 true 39 (splitR (splitR (splitL (splitL (splitL (splitL root)))))) = true := by decide +kernel
theorem cov1040_t_LLLLR : cover2 1040 true 40 (splitR (splitL (splitL (splitL (splitL root))))) = true :=
  cover2_step cov1040_t_LLLLRL cov1040_t_LLLLRR
theorem cov1040_t_LLLL : cover2 1040 true 41 (splitL (splitL (splitL (splitL root)))) = true :=
  cover2_step cov1040_t_LLLLL cov1040_t_LLLLR
theorem cov1040_t_LLLR : cover2 1040 true 41 (splitR (splitL (splitL (splitL root)))) = true := by decide +kernel
theorem cov1040_t_LLL : cover2 1040 true 42 (splitL (splitL (splitL root))) = true :=
  cover2_step cov1040_t_LLLL cov1040_t_LLLR
theorem cov1040_t_LLR : cover2 1040 true 42 (splitR (splitL (splitL root))) = true := by decide +kernel
theorem cov1040_t_LL : cover2 1040 true 43 (splitL (splitL root)) = true :=
  cover2_step cov1040_t_LLL cov1040_t_LLR
theorem cov1040_t_LRL : cover2 1040 true 42 (splitL (splitR (splitL root))) = true := by decide +kernel
theorem cov1040_t_LRR : cover2 1040 true 42 (splitR (splitR (splitL root))) = true := by decide +kernel
theorem cov1040_t_LR : cover2 1040 true 43 (splitR (splitL root)) = true :=
  cover2_step cov1040_t_LRL cov1040_t_LRR
theorem cov1040_t_L : cover2 1040 true 44 (splitL root) = true :=
  cover2_step cov1040_t_LL cov1040_t_LR
theorem cov1040_t_RLLLLLLLLLLLLLLLL : cover2 1040 true 28 (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitR root))))))))))))))))) = true := by decide +kernel
theorem cov1040_t_RLLLLLLLLLLLLLLLR : cover2 1040 true 28 (splitR (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitR root))))))))))))))))) = true := by decide +kernel
theorem cov1040_t_RLLLLLLLLLLLLLLL : cover2 1040 true 29 (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitR root)))))))))))))))) = true :=
  cover2_step cov1040_t_RLLLLLLLLLLLLLLLL cov1040_t_RLLLLLLLLLLLLLLLR
theorem cov1040_t_RLLLLLLLLLLLLLLR : cover2 1040 true 29 (splitR (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitR root)))))))))))))))) = true := by decide +kernel
theorem cov1040_t_RLLLLLLLLLLLLLL : cover2 1040 true 30 (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitR root))))))))))))))) = true :=
  cover2_step cov1040_t_RLLLLLLLLLLLLLLL cov1040_t_RLLLLLLLLLLLLLLR
theorem cov1040_t_RLLLLLLLLLLLLLR : cover2 1040 true 30 (splitR (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitR root))))))))))))))) = true := by decide +kernel
theorem cov1040_t_RLLLLLLLLLLLLL : cover2 1040 true 31 (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitR root)))))))))))))) = true :=
  cover2_step cov1040_t_RLLLLLLLLLLLLLL cov1040_t_RLLLLLLLLLLLLLR
theorem cov1040_t_RLLLLLLLLLLLLR : cover2 1040 true 31 (splitR (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitR root)))))))))))))) = true := by decide +kernel
theorem cov1040_t_RLLLLLLLLLLLL : cover2 1040 true 32 (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitR root))))))))))))) = true :=
  cover2_step cov1040_t_RLLLLLLLLLLLLL cov1040_t_RLLLLLLLLLLLLR
theorem cov1040_t_RLLLLLLLLLLLRL : cover2 1040 true 31 (splitL (splitR (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitR root)))))))))))))) = true := by decide +kernel
theorem cov1040_t_RLLLLLLLLLLLRR : cover2 1040 true 31 (splitR (splitR (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitR root)))))))))))))) = true := by decide +kernel
theorem cov1040_t_RLLLLLLLLLLLR : cover2 1040 true 32 (splitR (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitR root))))))))))))) = true :=
  cover2_step cov1040_t_RLLLLLLLLLLLRL cov1040_t_RLLLLLLLLLLLRR
theorem cov1040_t_RLLLLLLLLLLL : cover2 1040 true 33 (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitR root)))))))))))) = true :=
  cover2_step cov1040_t_RLLLLLLLLLLLL cov1040_t_RLLLLLLLLLLLR
theorem cov1040_t_RLLLLLLLLLLR : cover2 1040 true 33 (splitR (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitR root)))))))))))) = true := by decide +kernel
theorem cov1040_t_RLLLLLLLLLL : cover2 1040 true 34 (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitR root))))))))))) = true :=
  cover2_step cov1040_t_RLLLLLLLLLLL cov1040_t_RLLLLLLLLLLR
theorem cov1040_t_RLLLLLLLLLR : cover2 1040 true 34 (splitR (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitR root))))))))))) = true := by decide +kernel
theorem cov1040_t_RLLLLLLLLL : cover2 1040 true 35 (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitR root)))))))))) = true :=
  cover2_step cov1040_t_RLLLLLLLLLL cov1040_t_RLLLLLLLLLR
theorem cov1040_t_RLLLLLLLLR : cover2 1040 true 35 (splitR (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitR root)))))))))) = true := by decide +kernel
theorem cov1040_t_RLLLLLLLL : cover2 1040 true 36 (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitR root))))))))) = true :=
  cover2_step cov1040_t_RLLLLLLLLL cov1040_t_RLLLLLLLLR
theorem cov1040_t_RLLLLLLLRLLLL : cover2 1040 true 32 (splitL (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitR root))))))))))))) = true := by decide +kernel
theorem cov1040_t_RLLLLLLLRLLLR : cover2 1040 true 32 (splitR (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitR root))))))))))))) = true := by decide +kernel
theorem cov1040_t_RLLLLLLLRLLL : cover2 1040 true 33 (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitR root)))))))))))) = true :=
  cover2_step cov1040_t_RLLLLLLLRLLLL cov1040_t_RLLLLLLLRLLLR
theorem cov1040_t_RLLLLLLLRLLR : cover2 1040 true 33 (splitR (splitL (splitL (splitR (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitR root)))))))))))) = true := by decide +kernel
theorem cov1040_t_RLLLLLLLRLL : cover2 1040 true 34 (splitL (splitL (splitR (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitR root))))))))))) = true :=
  cover2_step cov1040_t_RLLLLLLLRLLL cov1040_t_RLLLLLLLRLLR
theorem cov1040_t_RLLLLLLLRLR : cover2 1040 true 34 (splitR (splitL (splitR (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitR root))))))))))) = true := by decide +kernel
theorem cov1040_t_RLLLLLLLRL : cover2 1040 true 35 (splitL (splitR (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitR root)))))))))) = true :=
  cover2_step cov1040_t_RLLLLLLLRLL cov1040_t_RLLLLLLLRLR
theorem cov1040_t_RLLLLLLLRR : cover2 1040 true 35 (splitR (splitR (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitR root)))))))))) = true := by decide +kernel
theorem cov1040_t_RLLLLLLLR : cover2 1040 true 36 (splitR (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitR root))))))))) = true :=
  cover2_step cov1040_t_RLLLLLLLRL cov1040_t_RLLLLLLLRR
theorem cov1040_t_RLLLLLLL : cover2 1040 true 37 (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitR root)))))))) = true :=
  cover2_step cov1040_t_RLLLLLLLL cov1040_t_RLLLLLLLR
theorem cov1040_t_RLLLLLLR : cover2 1040 true 37 (splitR (splitL (splitL (splitL (splitL (splitL (splitL (splitR root)))))))) = true := by decide +kernel
theorem cov1040_t_RLLLLLL : cover2 1040 true 38 (splitL (splitL (splitL (splitL (splitL (splitL (splitR root))))))) = true :=
  cover2_step cov1040_t_RLLLLLLL cov1040_t_RLLLLLLR
theorem cov1040_t_RLLLLLR : cover2 1040 true 38 (splitR (splitL (splitL (splitL (splitL (splitL (splitR root))))))) = true := by decide +kernel
theorem cov1040_t_RLLLLL : cover2 1040 true 39 (splitL (splitL (splitL (splitL (splitL (splitR root)))))) = true :=
  cover2_step cov1040_t_RLLLLLL cov1040_t_RLLLLLR
theorem cov1040_t_RLLLLR : cover2 1040 true 39 (splitR (splitL (splitL (splitL (splitL (splitR root)))))) = true := by decide +kernel
theorem cov1040_t_RLLLL : cover2 1040 true 40 (splitL (splitL (splitL (splitL (splitR root))))) = true :=
  cover2_step cov1040_t_RLLLLL cov1040_t_RLLLLR
theorem cov1040_t_RLLLRLLLLLLLL : cover2 1040 true 32 (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitR root))))))))))))) = true := by decide +kernel
theorem cov1040_t_RLLLRLLLLLLLR : cover2 1040 true 32 (splitR (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitR root))))))))))))) = true := by decide +kernel
theorem cov1040_t_RLLLRLLLLLLL : cover2 1040 true 33 (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitR root)))))))))))) = true :=
  cover2_step cov1040_t_RLLLRLLLLLLLL cov1040_t_RLLLRLLLLLLLR
theorem cov1040_t_RLLLRLLLLLLR : cover2 1040 true 33 (splitR (splitL (splitL (splitL (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitR root)))))))))))) = true := by decide +kernel
theorem cov1040_t_RLLLRLLLLLL : cover2 1040 true 34 (splitL (splitL (splitL (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitR root))))))))))) = true :=
  cover2_step cov1040_t_RLLLRLLLLLLL cov1040_t_RLLLRLLLLLLR
theorem cov1040_t_RLLLRLLLLLR : cover2 1040 true 34 (splitR (splitL (splitL (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitR root))))))))))) = true := by decide +kernel
theorem cov1040_t_RLLLRLLLLL : cover2 1040 true 35 (splitL (splitL (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitR root)))))))))) = true :=
  cover2_step cov1040_t_RLLLRLLLLLL cov1040_t_RLLLRLLLLLR
theorem cov1040_t_RLLLRLLLLR : cover2 1040 true 35 (splitR (splitL (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitR root)))))))))) = true := by decide +kernel
theorem cov1040_t_RLLLRLLLL : cover2 1040 true 36 (splitL (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitR root))))))))) = true :=
  cover2_step cov1040_t_RLLLRLLLLL cov1040_t_RLLLRLLLLR
theorem cov1040_t_RLLLRLLLRL : cover2 1040 true 35 (splitL (splitR (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitR root)))))))))) = true := by decide +kernel
theorem cov1040_t_RLLLRLLLRR : cover2 1040 true 35 (splitR (splitR (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitR root)))))))))) = true := by decide +kernel
theorem cov1040_t_RLLLRLLLR : cover2 1040 true 36 (splitR (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitR root))))))))) = true :=
  cover2_step cov1040_t_RLLLRLLLRL cov1040_t_RLLLRLLLRR
theorem cov1040_t_RLLLRLLL : cover2 1040 true 37 (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitR root)))))))) = true :=
  cover2_step cov1040_t_RLLLRLLLL cov1040_t_RLLLRLLLR
theorem cov1040_t_RLLLRLLR : cover2 1040 true 37 (splitR (splitL (splitL (splitR (splitL (splitL (splitL (splitR root)))))))) = true := by decide +kernel
theorem cov1040_t_RLLLRLL : cover2 1040 true 38 (splitL (splitL (splitR (splitL (splitL (splitL (splitR root))))))) = true :=
  cover2_step cov1040_t_RLLLRLLL cov1040_t_RLLLRLLR
theorem cov1040_t_RLLLRLR : cover2 1040 true 38 (splitR (splitL (splitR (splitL (splitL (splitL (splitR root))))))) = true := by decide +kernel
theorem cov1040_t_RLLLRL : cover2 1040 true 39 (splitL (splitR (splitL (splitL (splitL (splitR root)))))) = true :=
  cover2_step cov1040_t_RLLLRLL cov1040_t_RLLLRLR
theorem cov1040_t_RLLLRR : cover2 1040 true 39 (splitR (splitR (splitL (splitL (splitL (splitR root)))))) = true := by decide +kernel
theorem cov1040_t_RLLLR : cover2 1040 true 40 (splitR (splitL (splitL (splitL (splitR root))))) = true :=
  cover2_step cov1040_t_RLLLRL cov1040_t_RLLLRR
theorem cov1040_t_RLLL : cover2 1040 true 41 (splitL (splitL (splitL (splitR root)))) = true :=
  cover2_step cov1040_t_RLLLL cov1040_t_RLLLR
theorem cov1040_t_RLLR : cover2 1040 true 41 (splitR (splitL (splitL (splitR root)))) = true := by decide +kernel
theorem cov1040_t_RLL : cover2 1040 true 42 (splitL (splitL (splitR root))) = true :=
  cover2_step cov1040_t_RLLL cov1040_t_RLLR
theorem cov1040_t_RLR : cover2 1040 true 42 (splitR (splitL (splitR root))) = true := by decide +kernel
theorem cov1040_t_RL : cover2 1040 true 43 (splitL (splitR root)) = true :=
  cover2_step cov1040_t_RLL cov1040_t_RLR
theorem cov1040_t_RR : cover2 1040 true 43 (splitR (splitR root)) = true := by decide +kernel
theorem cov1040_t_R : cover2 1040 true 44 (splitR root) = true :=
  cover2_step cov1040_t_RL cov1040_t_RR
theorem cov1040_t_root : cover2 1040 true 45 root = true :=
  cover2_step cov1040_t_L cov1040_t_R
theorem cov1040_f_LLLLLLLLLLLLLL : cover2 1040 false 31 (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL root)))))))))))))) = true := by decide +kernel
theorem cov1040_f_LLLLLLLLLLLLLR : cover2 1040 false 31 (splitR (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL root)))))))))))))) = true := by decide +kernel
theorem cov1040_f_LLLLLLLLLLLLL : cover2 1040 false 32 (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL root))))))))))))) = true :=
  cover2_step cov1040_f_LLLLLLLLLLLLLL cov1040_f_LLLLLLLLLLLLLR
theorem cov1040_f_LLLLLLLLLLLLR : cover2 1040 false 32 (splitR (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL root))))))))))))) = true := by decide +kernel
theorem cov1040_f_LLLLLLLLLLLL : cover2 1040 false 33 (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL root)))))))))))) = true :=
  cover2_step cov1040_f_LLLLLLLLLLLLL cov1040_f_LLLLLLLLLLLLR
theorem cov1040_f_LLLLLLLLLLLR : cover2 1040 false 33 (splitR (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL root)))))))))))) = true := by decide +kernel
theorem cov1040_f_LLLLLLLLLLL : cover2 1040 false 34 (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL root))))))))))) = true :=
  cover2_step cov1040_f_LLLLLLLLLLLL cov1040_f_LLLLLLLLLLLR
theorem cov1040_f_LLLLLLLLLLR : cover2 1040 false 34 (splitR (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL root))))))))))) = true := by decide +kernel
theorem cov1040_f_LLLLLLLLLL : cover2 1040 false 35 (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL root)))))))))) = true :=
  cover2_step cov1040_f_LLLLLLLLLLL cov1040_f_LLLLLLLLLLR
theorem cov1040_f_LLLLLLLLLR : cover2 1040 false 35 (splitR (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL root)))))))))) = true := by decide +kernel
theorem cov1040_f_LLLLLLLLL : cover2 1040 false 36 (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL root))))))))) = true :=
  cover2_step cov1040_f_LLLLLLLLLL cov1040_f_LLLLLLLLLR
theorem cov1040_f_LLLLLLLLR : cover2 1040 false 36 (splitR (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL root))))))))) = true := by decide +kernel
theorem cov1040_f_LLLLLLLL : cover2 1040 false 37 (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL root)))))))) = true :=
  cover2_step cov1040_f_LLLLLLLLL cov1040_f_LLLLLLLLR
theorem cov1040_f_LLLLLLLR : cover2 1040 false 37 (splitR (splitL (splitL (splitL (splitL (splitL (splitL (splitL root)))))))) = true := by decide +kernel
theorem cov1040_f_LLLLLLL : cover2 1040 false 38 (splitL (splitL (splitL (splitL (splitL (splitL (splitL root))))))) = true :=
  cover2_step cov1040_f_LLLLLLLL cov1040_f_LLLLLLLR
theorem cov1040_f_LLLLLLR : cover2 1040 false 38 (splitR (splitL (splitL (splitL (splitL (splitL (splitL root))))))) = true := by decide +kernel
theorem cov1040_f_LLLLLL : cover2 1040 false 39 (splitL (splitL (splitL (splitL (splitL (splitL root)))))) = true :=
  cover2_step cov1040_f_LLLLLLL cov1040_f_LLLLLLR
theorem cov1040_f_LLLLLR : cover2 1040 false 39 (splitR (splitL (splitL (splitL (splitL (splitL root)))))) = true := by decide +kernel
theorem cov1040_f_LLLLL : cover2 1040 false 40 (splitL (splitL (splitL (splitL (splitL root))))) = true :=
  cover2_step cov1040_f_LLLLLL cov1040_f_LLLLLR
theorem cov1040_f_LLLLR : cover2 1040 false 40 (splitR (splitL (splitL (splitL (splitL root))))) = true := by decide +kernel
theorem cov1040_f_LLLL : cover2 1040 false 41 (splitL (splitL (splitL (splitL root)))) = true :=
  cover2_step cov1040_f_LLLLL cov1040_f_LLLLR
theorem cov1040_f_LLLR : cover2 1040 false 41 (splitR (splitL (splitL (splitL root)))) = true := by decide +kernel
theorem cov1040_f_LLL : cover2 1040 false 42 (splitL (splitL (splitL root))) = true :=
  cover2_step cov1040_f_LLLL cov1040_f_LLLR
theorem cov1040_f_LLR : cover2 1040 false 42 (splitR (splitL (splitL root))) = true := by decide +kernel
theorem cov1040_f_LL : cover2 1040 false 43 (splitL (splitL root)) = true :=
  cover2_step cov1040_f_LLL cov1040_f_LLR
theorem cov1040_f_LR : cover2 1040 false 43 (splitR (splitL root)) = true := by decide +kernel
theorem cov1040_f_L : cover2 1040 false 44 (splitL root) = true :=
  cover2_step cov1040_f_LL cov1040_f_LR
theorem cov1040_f_R : cover2 1040 false 44 (splitR root) = true := by decide +kernel
theorem cov1040_f_root : cover2 1040 false 45 root = true :=
  cover2_step cov1040_f_L cov1040_f_R

theorem cover_root_1040 : cover2 1040 true 45 root = true ∧ cover2 1040 false 45 root = true :=
  ⟨cov1040_t_root, cov1040_f_root⟩

theorem certFull1200 : CertFull1200 := by
  have h := certFor_of_cover (K := 1200) (by norm_num) 45 cover_root_1200
  have e : ((1200 : ℚ) : ℝ) = 1200 := by norm_num
  rw [e] at h
  exact h

theorem certFull1040 : CertFull1040 := by
  have h := certFor_of_cover (K := 1040) (by norm_num) 45 cover_root_1040
  have e : ((1040 : ℚ) : ℝ) = 1040 := by norm_num
  rw [e] at h
  exact h

end LowDensityLib.Cert

#print axioms LowDensityLib.Cert.certFull1200
#print axioms LowDensityLib.Cert.certFull1040
