/-
Verified interval-arithmetic certificates with the improved inner mass `innerMass3` (τ = 1/z):
`certFor3_600 : CertFor3 600 qFull` and `certFor3_570 : CertFor3 570 qFull`.

Same checker as `Certificate2.lean` except that the inner-mass lower bound is
`1 - 8 (1 - 1/z.hi) (1 - c.lo)² / den.lo`.  All computations are evaluated IN THE KERNEL
(`decide +kernel`, chunked); no `native_decide`, no extra axioms.
-/
import LowDensity.Certificate2
import LowDensity.CertStatement3

namespace LowDensityLib.Cert

def fin3b (W H den K clo bon nhi nlo : ℚ) : Bool :=
  decide (0 < W) && decide (W < H) && decide (0 < den) && decide (0 < K) && decide (nlo ≤ 1) &&
  decide (H * (nhi + (1 - nlo) / (K * K)) <
    1 + pos0 ((1 - 8 * (bon * ((1 - clo) * (1 - clo))) / den) * H - W) *
        pos0 ((1 - 8 * (bon * ((1 - clo) * (1 - clo))) / den) * H - W) / (W * (H - W)))

def fin0'' (xh jh cLh cJh d0 clo bon qh nhi nlo : ℚ) : Bool :=
  decide (0 ≤ cLh) && decide (0 ≤ cJh) &&
  fin3b (stepHi (xh * jh) (xh * cJh + cLh) d0 (stepHi (xh * jh) (xh * cJh + cLh) d0
      (xh * xh + (xh + 1) * cLh / d0)))
    (stepHi (xh * jh) (xh * cJh + cLh) d0 (stepHi (xh * jh) (xh * cJh + cLh) d0
      (stepHi (xh * jh) (xh * cJh + cLh) d0 (stepHi (xh * jh) (xh * cJh + cLh) d0 1))))
    (dnQ qh) (kcQ qh) clo bon nhi nlo

def mainCheck3 (K qh ul uh tl th wl wh zl zh yl yh vl vh : ℚ) : Bool :=
  decide (0 ≤ ul) && decide (uh < 1) && decide (1 ≤ tl) && decide (wh < 1) && decide (0 < zl) &&
  decide (0 ≤ wl) &&
  (decide (zl * tl > (2 + th - wl - 3 * ul) * (2 + th - wl - 3 * ul)) ||
   (decide (0 ≤ yl - 3 * uh) &&
    decide (0 ≤ (yl - 3 * uh) * vl * zl + 2 * (vl * vl) - uh * (vh - 1 + wh)) &&
    icptOK ul uh wh yh && icptOK ul uh wh vh &&
    (decide (1 < ((yl - 3 * uh) * vl * zl + 2 * (vl * vl) - uh * (vh - 1 + wh)) /
        ((2 + th - wl - 3 * ul) * (2 + th - wl - 3 * ul))) ||
     fin0'' (slopeHi ul wl yl) (slopeHi ul wl vl) (icptHi ul wh yh vh) (icptHi ul wh vh yh)
      (yl * zl) (((yl - 3 * uh) * vl * zl + 2 * (vl * vl) - uh * (vh - 1 + wh)) /
        ((2 + th - wl - 3 * ul) * (2 + th - wl - 3 * ul))) (1 - 1 / zh) qh
      (yh * zh / (K * (1 - wh))) (yl * zl / (K * (1 - wl))))))

def checkC3 (K : ℚ) (side : Bool) (ul uh tl th wl wh zl zh : ℚ) : Bool :=
  decide (wh < wl) || decide (zh < zl) ||
  (if side then
    mainCheck3 K (1 - mQ tl / (2 + th - wl - 3 * ul)) ul uh tl th wl wh zl zh tl th 1 1
   else mainCheck3 K (1 - mQ tl / (2 + th - wl - 3 * ul)) ul uh tl th wl wh zl zh 1 1 tl th)

def checkBox3 (K : ℚ) (side : Bool) (b : Box) : Bool :=
  checkC3 K side b.ul b.uh b.tl b.th b.wl (if b.wh ≤ 1 - 4 * b.ul then b.wh else 1 - 4 * b.ul)
    (if 2 - b.uh ≤ b.zl then b.zl else 2 - b.uh) b.zh

def cover3 (K : ℚ) (side : Bool) : ℕ → Box → Bool
  | 0, b => checkBox3 K side b
  | n + 1, b => checkBox3 K side b || (cover3 K side n (splitL b) && cover3 K side n (splitR b))

/-! ## Soundness -/

/-- the conclusion, for abstract values (with the `(1 - τ)` bonus). -/
def Concl3 (eW eH n q c τ : ℝ) : Prop :=
  ∃ W H : ℝ, eW ≤ W ∧ eH ≤ H ∧ 0 < W ∧ W < H ∧
    H * (n + (1 - n) / cheb4 q ^ 2) <
      1 + (max 0 (innerMass3 q c τ * H - W)) ^ 2 / (W * (H - W))

theorem fin3b_sound {W H den K clo bon nhi nlo : ℚ} (h : fin3b W H den K clo bon nhi nlo = true)
    {eW eH n c q τ : ℝ} (heW : eW ≤ W) (heH : eH ≤ H) (hn1 : (nlo : ℝ) ≤ n) (hn2 : n ≤ nhi)
    (hc1 : (clo : ℝ) ≤ c) (hc2 : c ≤ 1) (hden : (den : ℝ) ≤ q ^ 4 * cheb4 q)
    (hK : (K : ℝ) ≤ cheb4 q) (hτ0 : 0 ≤ 1 - τ) (hτ : 1 - τ ≤ bon) :
    Concl3 eW eH n q c τ := by
  simp only [fin3b, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨hW, hWH⟩, hden0⟩, hK0⟩, hnlo⟩, hfin⟩ := h
  have hW' : (0 : ℝ) < W := by exact_mod_cast hW
  have hWH' : (W : ℝ) < H := by exact_mod_cast hWH
  have hden0' : (0 : ℝ) < den := by exact_mod_cast hden0
  have hK0' : (0 : ℝ) < K := by exact_mod_cast hK0
  have hnlo' : (nlo : ℝ) ≤ 1 := by exact_mod_cast hnlo
  have hfin' := (Rat.cast_lt (K := ℝ)).2 hfin
  push_cast [pos0_cast] at hfin'
  have hH : (0 : ℝ) < H := hW'.trans hWH'
  refine ⟨W, H, heW, heH, hW', hWH', ?_⟩
  have hKc : 0 < cheb4 q := lt_of_lt_of_le hK0' hK
  have hrhs : n + (1 - n) / cheb4 q ^ 2 ≤ nhi + (1 - nlo) / ((K : ℝ) * K) := by
    have : (1 - n) / cheb4 q ^ 2 ≤ (1 - nlo) / ((K : ℝ) * K) :=
      div_mono (by linarith) (by linarith) (by positivity) (by nlinarith)
    linarith
  have hv : 1 - 8 * ((bon : ℝ) * ((1 - (clo : ℝ)) * (1 - clo))) / den ≤ innerMass3 q c τ := by
    unfold innerMass3
    have hsq := mul_self_le_mul_self (sub_nonneg.2 hc2) (by linarith : 1 - c ≤ 1 - (clo : ℝ))
    have : 8 / (q ^ 4 * cheb4 q) * ((1 - τ) * (1 - c) ^ 2) ≤ 8 * ((bon : ℝ) * ((1 - (clo : ℝ)) * (1 - clo))) / den := by
      rw [div_mul_eq_mul_div]
      exact div_mono (by nlinarith) (by nlinarith) hden0' hden
    linarith
  have hm : max 0 ((1 - 8 * ((bon : ℝ) * ((1 - (clo : ℝ)) * (1 - clo))) / den) * H - W) ≤
      max 0 (innerMass3 q c τ * H - W) :=
    max_le_max le_rfl (sub_le_sub_right (mul_le_mul_of_nonneg_right hv hH.le) _)
  have hm0 : 0 ≤ max 0 ((1 - 8 * ((bon : ℝ) * ((1 - (clo : ℝ)) * (1 - clo))) / den) * H - W) := le_max_left _ _
  have hsq : max 0 ((1 - 8 * ((bon : ℝ) * ((1 - (clo : ℝ)) * (1 - clo))) / den) * H - W) *
      max 0 ((1 - 8 * ((bon : ℝ) * ((1 - (clo : ℝ)) * (1 - clo))) / den) * H - W) ≤
      (max 0 (innerMass3 q c τ * H - W)) ^ 2 := by
    rw [sq]; exact mul_self_le_mul_self hm0 hm
  have hpos : 0 < (W : ℝ) * (H - W) := mul_pos hW' (by linarith)
  have h1 := div_le_div_of_nonneg_right hsq hpos.le
  have h2 := mul_le_mul_of_nonneg_left hrhs hH.le
  linarith

theorem fin0''_sound {xh jh cLh cJh d0 clo bon qh nhi nlo : ℚ}
    (h : fin0'' xh jh cLh cJh d0 clo bon qh nhi nlo = true)
    {x j cL cJ D0 c q n τ : ℝ} (hx1 : 1 ≤ x) (hx : x ≤ xh) (hj1 : 1 ≤ j) (hj : j ≤ jh)
    (hcL : cL ≤ cLh) (hcJ : cJ ≤ cJh) (hd0 : (0 : ℝ) < d0) (hD : (d0 : ℝ) ≤ D0)
    (hn1 : (nlo : ℝ) ≤ n) (hn2 : n ≤ nhi)
    (hc1 : (clo : ℝ) ≤ c) (hc2 : c ≤ 1) (hq0 : 0 < q) (hq : q ≤ qh) (hq1 : (qh : ℝ) ≤ 1)
    (hτ0 : 0 ≤ 1 - τ) (hτ : 1 - τ ≤ bon) :
    Concl3 (stp (x * j) (x * cJ + cL) D0 (stp (x * j) (x * cJ + cL) D0
        (x ^ 2 + (x + 1) * cL / D0)))
      (stp (x * j) (x * cJ + cL) D0 (stp (x * j) (x * cJ + cL) D0
        (stp (x * j) (x * cJ + cL) D0 (stp (x * j) (x * cJ + cL) D0 1))))
      n q c τ := by
  simp only [fin0'', Bool.and_eq_true, decide_eq_true_eq] at h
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
  refine fin3b_sound h ?_ ?_ hn1 hn2 hc1 hc2 ?_ ?_ hτ0 hτ
  · simp only [stepHi_cast]; exact s2.1
  · simp only [stepHi_cast]; push_cast; exact t4.1
  · unfold dnQ; push_cast; exact dn_le hq0 hq hq1
  · unfold kcQ; push_cast; exact kc_le hq0 hq hq1

/-- `Refutes` with `(y, v)`, `K₀`, `q` explicit. -/
def RefG3 (K q u t w z y v : ℝ) : Prop :=
  Concl3 (stp (slope u w y * slope u w v) (slope u w y * icpt u w v y + icpt u w y v) (y * z)
      (stp (slope u w y * slope u w v) (slope u w y * icpt u w v y + icpt u w y v) (y * z)
        (slope u w y ^ 2 + (slope u w y + 1) * icpt u w y v / (y * z))))
    (stp (slope u w y * slope u w v) (slope u w y * icpt u w v y + icpt u w y v) (y * z)
      (stp (slope u w y * slope u w v) (slope u w y * icpt u w v y + icpt u w y v) (y * z)
        (stp (slope u w y * slope u w v) (slope u w y * icpt u w v y + icpt u w y v) (y * z)
          (stp (slope u w y * slope u w v) (slope u w y * icpt u w v y + icpt u w y v) (y * z)
            1))))
    (y * z / (K * (1 - w))) q
    (((y - 3 * u) * v * z + 2 * v ^ 2 - u * (v - 1 + w)) / sig u t w ^ 2) (1 / z)

theorem main_sound3 {K qh ul uh tl th wl wh zl zh yl yh vl vh : ℚ}
    (h : mainCheck3 K qh ul uh tl th wl wh zl zh yl yh vl vh = true) (hK : (0 : ℝ) < K)
    {u t w z y v : ℝ}
    (hD : Dom u t w z)
    (hu1 : (ul : ℝ) ≤ u) (hu2 : u ≤ uh) (ht1 : (tl : ℝ) ≤ t) (ht2 : t ≤ th)
    (hw1 : (wl : ℝ) ≤ w) (hw2 : w ≤ wh) (hz1 : (zl : ℝ) ≤ z) (hz2 : z ≤ zh)
    (hy1 : (yl : ℝ) ≤ y) (hy2 : y ≤ yh) (hv1 : (vl : ℝ) ≤ v) (hv2 : v ≤ vh)
    (hyl : (1 : ℝ) ≤ yl) (hvl : (1 : ℝ) ≤ vl)
    (hc : ((y - 3 * u) * v * z + 2 * v ^ 2 - u * (v - 1 + w)) / sig u t w ^ 2 ≤ 1)
    {q : ℝ} (hq : ((2 + th - wl - 3 * ul : ℚ) : ℝ) ≥ sig u t w →
      0 < q ∧ q ≤ qh ∧ (qh : ℝ) ≤ 1) :
    RefG3 K q u t w z y v := by
  simp only [mainCheck3, icptOK, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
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
  have hτ0 : 0 ≤ 1 - 1 / z := by
    have : 1 / z ≤ 1 := by rw [div_le_one hz0]; linarith
    linarith
  have hτ : 1 - 1 / z ≤ ((1 - 1 / zh : ℚ) : ℝ) := by
    push_cast
    have : 1 / (zh : ℝ) ≤ 1 / z := div_le_div_of_nonneg_left (by norm_num) hz0 hz2
    linarith
  exact fin0''_sound h (one_le_slope hyu hρ) hxx (one_le_slope hvu hρ) hjj hcL hcJ hd0 hDD
    hn1 hn2 hclo hc hq0 hqh hq1 hτ0 hτ

theorem refutes3_true {K q u t w z : ℝ} (h : RefG3 K q u t w z t 1) :
    Refutes3 K q true u t w z := h

theorem refutes3_false {K q u t w z : ℝ} (h : RefG3 K q u t w z 1 t) :
    Refutes3 K q false u t w z := h

theorem checkBox3_sound {K : ℚ} (hK : (0 : ℝ) < K) {side : Bool} {b : Box}
    (h : checkBox3 K side b = true) {u t w z : ℝ}
    (hb : InBox b u t w z) (hD : Dom u t w z) (hc : cLow side u t w z ≤ 1) :
    Refutes3 K (qFull u t w) side u t w z := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := hb
  have hw : w ≤ ((if b.wh ≤ 1 - 4 * b.ul then b.wh else 1 - 4 * b.ul : ℚ) : ℝ) := by
    split_ifs
    · exact h6
    · push_cast; linarith [hD.w_u]
  have hz : ((if 2 - b.uh ≤ b.zl then b.zl else 2 - b.uh : ℚ) : ℝ) ≤ z := by
    split_ifs
    · exact h7
    · push_cast; linarith [hD.z_ge]
  unfold checkBox3 at h
  generalize (if b.wh ≤ 1 - 4 * b.ul then b.wh else 1 - 4 * b.ul : ℚ) = wh at h hw
  generalize (if 2 - b.uh ≤ b.zl then b.zl else 2 - b.uh : ℚ) = zl at h hz
  simp only [checkC3, Bool.or_eq_true, decide_eq_true_eq] at h
  rcases h with (h | h) | h
  · exfalso
    have : (wh : ℝ) < b.wl := by exact_mod_cast h
    linarith
  · exfalso
    have : (b.zh : ℝ) < zl := by exact_mod_cast h
    linarith
  have htl : (1 : ℝ) ≤ b.tl := by
    cases side <;>
    · simp only [mainCheck3, Bool.and_eq_true, decide_eq_true_eq, ite_true, Bool.false_eq_true,
        ite_false] at h
      exact_mod_cast h.1.1.1.1.2
  have hq : ((2 + b.th - b.wl - 3 * b.ul : ℚ) : ℝ) ≥ sig u t w →
      0 < qFull u t w ∧ qFull u t w ≤ ((1 - mQ b.tl / (2 + b.th - b.wl - 3 * b.ul) : ℚ) : ℝ) ∧
        ((1 - mQ b.tl / (2 + b.th - b.wl - 3 * b.ul) : ℚ) : ℝ) ≤ 1 :=
    fun hσ => qFull_bounds hD htl h3 hσ
  cases side
  · simp only [Bool.false_eq_true, ite_false] at h
    exact refutes3_false <| main_sound3 (y := 1) (v := t) h hK hD h1 h2 h3 h4 h5 hw hz h8 (by simp) (by simp) h3 h4 (by simp) htl hc hq
  · simp only [ite_true] at h
    exact refutes3_true <| main_sound3 (y := t) (v := 1) h hK hD h1 h2 h3 h4 h5 hw hz h8 h3 h4 (by simp) (by simp) htl (by simp) hc hq

theorem cover3_sound {K : ℚ} (hK : (0 : ℝ) < K) {side : Bool} :
    ∀ (n : ℕ) (b : Box), cover3 K side n b = true →
    ∀ {u t w z : ℝ}, InBox b u t w z → Dom u t w z → cLow side u t w z ≤ 1 →
      Refutes3 K (qFull u t w) side u t w z
  | 0, b, h, u, t, w, z, hb, hD, hc => checkBox3_sound hK h hb hD hc
  | n + 1, b, h, u, t, w, z, hb, hD, hc => by
    simp only [cover3, Bool.or_eq_true, Bool.and_eq_true] at h
    rcases h with h | ⟨hl, hr⟩
    · exact checkBox3_sound hK h hb hD hc
    · rcases split_cover hb with h' | h'
      · exact cover3_sound hK n _ hl h' hD hc
      · exact cover3_sound hK n _ hr h' hD hc

/-- soundness of the whole computation for a rational constant `K`. -/
theorem certFor3_of_cover {K : ℚ} (hK : 0 < K) (n : ℕ)
    (h : cover3 K true n root = true ∧ cover3 K false n root = true) :
    CertFor3 (K : ℝ) qFull := by
  have hK' : (0 : ℝ) < K := by exact_mod_cast hK
  intro side u t w z hD hc
  cases side
  · exact cover3_sound hK' n root h.2 (root_mem hD) hD hc
  · exact cover3_sound hK' n root h.1 (root_mem hD) hD hc

theorem cover3_step {K : ℚ} {side : Bool} {n : ℕ} {b : Box}
    (hl : cover3 K side n (splitL b) = true) (hr : cover3 K side n (splitR b) = true) :
    cover3 K side (n + 1) b = true := by
  simp only [cover3, hl, hr, Bool.and_self, Bool.or_true]


/-! ## The computations

To keep the kernel's memory bounded, each computation is cut along the bisection tree into
sub-boxes carrying at most 24 terminal boxes each (498 pieces in all); every piece is evaluated
by the kernel (`decide +kernel`) in its own theorem and the pieces are glued by `cover3_step`
(machine-generated block; fuel 50 at the root).  Terminal boxes: K₀ = 600: 1697 + 756;
K₀ = 570: 2557 + 1154. -/

theorem cov600_t_LLLLLLLLLLLLL : cover3 600 true 37 (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL root))))))))))))) = true := by decide +kernel
theorem cov600_t_LLLLLLLLLLLLR : cover3 600 true 37 (splitR (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL root))))))))))))) = true := by decide +kernel
theorem cov600_t_LLLLLLLLLLLL : cover3 600 true 38 (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL root)))))))))))) = true :=
  cover3_step cov600_t_LLLLLLLLLLLLL cov600_t_LLLLLLLLLLLLR
theorem cov600_t_LLLLLLLLLLLR : cover3 600 true 38 (splitR (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL root)))))))))))) = true := by decide +kernel
theorem cov600_t_LLLLLLLLLLL : cover3 600 true 39 (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL root))))))))))) = true :=
  cover3_step cov600_t_LLLLLLLLLLLL cov600_t_LLLLLLLLLLLR
theorem cov600_t_LLLLLLLLLLR : cover3 600 true 39 (splitR (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL root))))))))))) = true := by decide +kernel
theorem cov600_t_LLLLLLLLLL : cover3 600 true 40 (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL root)))))))))) = true :=
  cover3_step cov600_t_LLLLLLLLLLL cov600_t_LLLLLLLLLLR
theorem cov600_t_LLLLLLLLLRLLLL : cover3 600 true 36 (splitL (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL root)))))))))))))) = true := by decide +kernel
theorem cov600_t_LLLLLLLLLRLLLR : cover3 600 true 36 (splitR (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL root)))))))))))))) = true := by decide +kernel
theorem cov600_t_LLLLLLLLLRLLL : cover3 600 true 37 (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL root))))))))))))) = true :=
  cover3_step cov600_t_LLLLLLLLLRLLLL cov600_t_LLLLLLLLLRLLLR
theorem cov600_t_LLLLLLLLLRLLRL : cover3 600 true 36 (splitL (splitR (splitL (splitL (splitR (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL root)))))))))))))) = true := by decide +kernel
theorem cov600_t_LLLLLLLLLRLLRR : cover3 600 true 36 (splitR (splitR (splitL (splitL (splitR (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL root)))))))))))))) = true := by decide +kernel
theorem cov600_t_LLLLLLLLLRLLR : cover3 600 true 37 (splitR (splitL (splitL (splitR (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL root))))))))))))) = true :=
  cover3_step cov600_t_LLLLLLLLLRLLRL cov600_t_LLLLLLLLLRLLRR
theorem cov600_t_LLLLLLLLLRLL : cover3 600 true 38 (splitL (splitL (splitR (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL root)))))))))))) = true :=
  cover3_step cov600_t_LLLLLLLLLRLLL cov600_t_LLLLLLLLLRLLR
theorem cov600_t_LLLLLLLLLRLR : cover3 600 true 38 (splitR (splitL (splitR (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL root)))))))))))) = true := by decide +kernel
theorem cov600_t_LLLLLLLLLRL : cover3 600 true 39 (splitL (splitR (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL root))))))))))) = true :=
  cover3_step cov600_t_LLLLLLLLLRLL cov600_t_LLLLLLLLLRLR
theorem cov600_t_LLLLLLLLLRR : cover3 600 true 39 (splitR (splitR (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL root))))))))))) = true := by decide +kernel
theorem cov600_t_LLLLLLLLLR : cover3 600 true 40 (splitR (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL root)))))))))) = true :=
  cover3_step cov600_t_LLLLLLLLLRL cov600_t_LLLLLLLLLRR
theorem cov600_t_LLLLLLLLL : cover3 600 true 41 (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL root))))))))) = true :=
  cover3_step cov600_t_LLLLLLLLLL cov600_t_LLLLLLLLLR
theorem cov600_t_LLLLLLLLRLLL : cover3 600 true 38 (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL root)))))))))))) = true := by decide +kernel
theorem cov600_t_LLLLLLLLRLLR : cover3 600 true 38 (splitR (splitL (splitL (splitR (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL root)))))))))))) = true := by decide +kernel
theorem cov600_t_LLLLLLLLRLL : cover3 600 true 39 (splitL (splitL (splitR (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL root))))))))))) = true :=
  cover3_step cov600_t_LLLLLLLLRLLL cov600_t_LLLLLLLLRLLR
theorem cov600_t_LLLLLLLLRLR : cover3 600 true 39 (splitR (splitL (splitR (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL root))))))))))) = true := by decide +kernel
theorem cov600_t_LLLLLLLLRL : cover3 600 true 40 (splitL (splitR (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL root)))))))))) = true :=
  cover3_step cov600_t_LLLLLLLLRLL cov600_t_LLLLLLLLRLR
theorem cov600_t_LLLLLLLLRRLLL : cover3 600 true 37 (splitL (splitL (splitL (splitR (splitR (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL root))))))))))))) = true := by decide +kernel
theorem cov600_t_LLLLLLLLRRLLR : cover3 600 true 37 (splitR (splitL (splitL (splitR (splitR (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL root))))))))))))) = true := by decide +kernel
theorem cov600_t_LLLLLLLLRRLL : cover3 600 true 38 (splitL (splitL (splitR (splitR (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL root)))))))))))) = true :=
  cover3_step cov600_t_LLLLLLLLRRLLL cov600_t_LLLLLLLLRRLLR
theorem cov600_t_LLLLLLLLRRLR : cover3 600 true 38 (splitR (splitL (splitR (splitR (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL root)))))))))))) = true := by decide +kernel
theorem cov600_t_LLLLLLLLRRL : cover3 600 true 39 (splitL (splitR (splitR (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL root))))))))))) = true :=
  cover3_step cov600_t_LLLLLLLLRRLL cov600_t_LLLLLLLLRRLR
theorem cov600_t_LLLLLLLLRRR : cover3 600 true 39 (splitR (splitR (splitR (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL root))))))))))) = true := by decide +kernel
theorem cov600_t_LLLLLLLLRR : cover3 600 true 40 (splitR (splitR (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL root)))))))))) = true :=
  cover3_step cov600_t_LLLLLLLLRRL cov600_t_LLLLLLLLRRR
theorem cov600_t_LLLLLLLLR : cover3 600 true 41 (splitR (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL root))))))))) = true :=
  cover3_step cov600_t_LLLLLLLLRL cov600_t_LLLLLLLLRR
theorem cov600_t_LLLLLLLL : cover3 600 true 42 (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL root)))))))) = true :=
  cover3_step cov600_t_LLLLLLLLL cov600_t_LLLLLLLLR
theorem cov600_t_LLLLLLLR : cover3 600 true 42 (splitR (splitL (splitL (splitL (splitL (splitL (splitL (splitL root)))))))) = true := by decide +kernel
theorem cov600_t_LLLLLLL : cover3 600 true 43 (splitL (splitL (splitL (splitL (splitL (splitL (splitL root))))))) = true :=
  cover3_step cov600_t_LLLLLLLL cov600_t_LLLLLLLR
theorem cov600_t_LLLLLLRLL : cover3 600 true 41 (splitL (splitL (splitR (splitL (splitL (splitL (splitL (splitL (splitL root))))))))) = true := by decide +kernel
theorem cov600_t_LLLLLLRLR : cover3 600 true 41 (splitR (splitL (splitR (splitL (splitL (splitL (splitL (splitL (splitL root))))))))) = true := by decide +kernel
theorem cov600_t_LLLLLLRL : cover3 600 true 42 (splitL (splitR (splitL (splitL (splitL (splitL (splitL (splitL root)))))))) = true :=
  cover3_step cov600_t_LLLLLLRLL cov600_t_LLLLLLRLR
theorem cov600_t_LLLLLLRR : cover3 600 true 42 (splitR (splitR (splitL (splitL (splitL (splitL (splitL (splitL root)))))))) = true := by decide +kernel
theorem cov600_t_LLLLLLR : cover3 600 true 43 (splitR (splitL (splitL (splitL (splitL (splitL (splitL root))))))) = true :=
  cover3_step cov600_t_LLLLLLRL cov600_t_LLLLLLRR
theorem cov600_t_LLLLLL : cover3 600 true 44 (splitL (splitL (splitL (splitL (splitL (splitL root)))))) = true :=
  cover3_step cov600_t_LLLLLLL cov600_t_LLLLLLR
theorem cov600_t_LLLLLRLLLLLLLL : cover3 600 true 36 (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitL (splitL root)))))))))))))) = true := by decide +kernel
theorem cov600_t_LLLLLRLLLLLLLR : cover3 600 true 36 (splitR (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitL (splitL root)))))))))))))) = true := by decide +kernel
theorem cov600_t_LLLLLRLLLLLLL : cover3 600 true 37 (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitL (splitL root))))))))))))) = true :=
  cover3_step cov600_t_LLLLLRLLLLLLLL cov600_t_LLLLLRLLLLLLLR
theorem cov600_t_LLLLLRLLLLLLR : cover3 600 true 37 (splitR (splitL (splitL (splitL (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitL (splitL root))))))))))))) = true := by decide +kernel
theorem cov600_t_LLLLLRLLLLLL : cover3 600 true 38 (splitL (splitL (splitL (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitL (splitL root)))))))))))) = true :=
  cover3_step cov600_t_LLLLLRLLLLLLL cov600_t_LLLLLRLLLLLLR
theorem cov600_t_LLLLLRLLLLLR : cover3 600 true 38 (splitR (splitL (splitL (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitL (splitL root)))))))))))) = true := by decide +kernel
theorem cov600_t_LLLLLRLLLLL : cover3 600 true 39 (splitL (splitL (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitL (splitL root))))))))))) = true :=
  cover3_step cov600_t_LLLLLRLLLLLL cov600_t_LLLLLRLLLLLR
theorem cov600_t_LLLLLRLLLLR : cover3 600 true 39 (splitR (splitL (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitL (splitL root))))))))))) = true := by decide +kernel
theorem cov600_t_LLLLLRLLLL : cover3 600 true 40 (splitL (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitL (splitL root)))))))))) = true :=
  cover3_step cov600_t_LLLLLRLLLLL cov600_t_LLLLLRLLLLR
theorem cov600_t_LLLLLRLLLRLLL : cover3 600 true 37 (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitL (splitL root))))))))))))) = true := by decide +kernel
theorem cov600_t_LLLLLRLLLRLLR : cover3 600 true 37 (splitR (splitL (splitL (splitR (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitL (splitL root))))))))))))) = true := by decide +kernel
theorem cov600_t_LLLLLRLLLRLL : cover3 600 true 38 (splitL (splitL (splitR (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitL (splitL root)))))))))))) = true :=
  cover3_step cov600_t_LLLLLRLLLRLLL cov600_t_LLLLLRLLLRLLR
theorem cov600_t_LLLLLRLLLRLR : cover3 600 true 38 (splitR (splitL (splitR (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitL (splitL root)))))))))))) = true := by decide +kernel
theorem cov600_t_LLLLLRLLLRL : cover3 600 true 39 (splitL (splitR (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitL (splitL root))))))))))) = true :=
  cover3_step cov600_t_LLLLLRLLLRLL cov600_t_LLLLLRLLLRLR
theorem cov600_t_LLLLLRLLLRR : cover3 600 true 39 (splitR (splitR (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitL (splitL root))))))))))) = true := by decide +kernel
theorem cov600_t_LLLLLRLLLR : cover3 600 true 40 (splitR (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitL (splitL root)))))))))) = true :=
  cover3_step cov600_t_LLLLLRLLLRL cov600_t_LLLLLRLLLRR
theorem cov600_t_LLLLLRLLL : cover3 600 true 41 (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitL (splitL root))))))))) = true :=
  cover3_step cov600_t_LLLLLRLLLL cov600_t_LLLLLRLLLR
theorem cov600_t_LLLLLRLLRLLL : cover3 600 true 38 (splitL (splitL (splitL (splitR (splitL (splitL (splitR (splitL (splitL (splitL (splitL (splitL root)))))))))))) = true := by decide +kernel
theorem cov600_t_LLLLLRLLRLLR : cover3 600 true 38 (splitR (splitL (splitL (splitR (splitL (splitL (splitR (splitL (splitL (splitL (splitL (splitL root)))))))))))) = true := by decide +kernel
theorem cov600_t_LLLLLRLLRLL : cover3 600 true 39 (splitL (splitL (splitR (splitL (splitL (splitR (splitL (splitL (splitL (splitL (splitL root))))))))))) = true :=
  cover3_step cov600_t_LLLLLRLLRLLL cov600_t_LLLLLRLLRLLR
theorem cov600_t_LLLLLRLLRLR : cover3 600 true 39 (splitR (splitL (splitR (splitL (splitL (splitR (splitL (splitL (splitL (splitL (splitL root))))))))))) = true := by decide +kernel
theorem cov600_t_LLLLLRLLRL : cover3 600 true 40 (splitL (splitR (splitL (splitL (splitR (splitL (splitL (splitL (splitL (splitL root)))))))))) = true :=
  cover3_step cov600_t_LLLLLRLLRLL cov600_t_LLLLLRLLRLR
theorem cov600_t_LLLLLRLLRR : cover3 600 true 40 (splitR (splitR (splitL (splitL (splitR (splitL (splitL (splitL (splitL (splitL root)))))))))) = true := by decide +kernel
theorem cov600_t_LLLLLRLLR : cover3 600 true 41 (splitR (splitL (splitL (splitR (splitL (splitL (splitL (splitL (splitL root))))))))) = true :=
  cover3_step cov600_t_LLLLLRLLRL cov600_t_LLLLLRLLRR
theorem cov600_t_LLLLLRLL : cover3 600 true 42 (splitL (splitL (splitR (splitL (splitL (splitL (splitL (splitL root)))))))) = true :=
  cover3_step cov600_t_LLLLLRLLL cov600_t_LLLLLRLLR
theorem cov600_t_LLLLLRLR : cover3 600 true 42 (splitR (splitL (splitR (splitL (splitL (splitL (splitL (splitL root)))))))) = true := by decide +kernel
theorem cov600_t_LLLLLRL : cover3 600 true 43 (splitL (splitR (splitL (splitL (splitL (splitL (splitL root))))))) = true :=
  cover3_step cov600_t_LLLLLRLL cov600_t_LLLLLRLR
theorem cov600_t_LLLLLRRLL : cover3 600 true 41 (splitL (splitL (splitR (splitR (splitL (splitL (splitL (splitL (splitL root))))))))) = true := by decide +kernel
theorem cov600_t_LLLLLRRLR : cover3 600 true 41 (splitR (splitL (splitR (splitR (splitL (splitL (splitL (splitL (splitL root))))))))) = true := by decide +kernel
theorem cov600_t_LLLLLRRL : cover3 600 true 42 (splitL (splitR (splitR (splitL (splitL (splitL (splitL (splitL root)))))))) = true :=
  cover3_step cov600_t_LLLLLRRLL cov600_t_LLLLLRRLR
theorem cov600_t_LLLLLRRR : cover3 600 true 42 (splitR (splitR (splitR (splitL (splitL (splitL (splitL (splitL root)))))))) = true := by decide +kernel
theorem cov600_t_LLLLLRR : cover3 600 true 43 (splitR (splitR (splitL (splitL (splitL (splitL (splitL root))))))) = true :=
  cover3_step cov600_t_LLLLLRRL cov600_t_LLLLLRRR
theorem cov600_t_LLLLLR : cover3 600 true 44 (splitR (splitL (splitL (splitL (splitL (splitL root)))))) = true :=
  cover3_step cov600_t_LLLLLRL cov600_t_LLLLLRR
theorem cov600_t_LLLLL : cover3 600 true 45 (splitL (splitL (splitL (splitL (splitL root))))) = true :=
  cover3_step cov600_t_LLLLLL cov600_t_LLLLLR
theorem cov600_t_LLLLRLLLLLLL : cover3 600 true 38 (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitL root)))))))))))) = true := by decide +kernel
theorem cov600_t_LLLLRLLLLLLR : cover3 600 true 38 (splitR (splitL (splitL (splitL (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitL root)))))))))))) = true := by decide +kernel
theorem cov600_t_LLLLRLLLLLL : cover3 600 true 39 (splitL (splitL (splitL (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitL root))))))))))) = true :=
  cover3_step cov600_t_LLLLRLLLLLLL cov600_t_LLLLRLLLLLLR
theorem cov600_t_LLLLRLLLLLR : cover3 600 true 39 (splitR (splitL (splitL (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitL root))))))))))) = true := by decide +kernel
theorem cov600_t_LLLLRLLLLL : cover3 600 true 40 (splitL (splitL (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitL root)))))))))) = true :=
  cover3_step cov600_t_LLLLRLLLLLL cov600_t_LLLLRLLLLLR
theorem cov600_t_LLLLRLLLLRLLL : cover3 600 true 37 (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitL root))))))))))))) = true := by decide +kernel
theorem cov600_t_LLLLRLLLLRLLR : cover3 600 true 37 (splitR (splitL (splitL (splitR (splitL (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitL root))))))))))))) = true := by decide +kernel
theorem cov600_t_LLLLRLLLLRLL : cover3 600 true 38 (splitL (splitL (splitR (splitL (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitL root)))))))))))) = true :=
  cover3_step cov600_t_LLLLRLLLLRLLL cov600_t_LLLLRLLLLRLLR
theorem cov600_t_LLLLRLLLLRLR : cover3 600 true 38 (splitR (splitL (splitR (splitL (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitL root)))))))))))) = true := by decide +kernel
theorem cov600_t_LLLLRLLLLRL : cover3 600 true 39 (splitL (splitR (splitL (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitL root))))))))))) = true :=
  cover3_step cov600_t_LLLLRLLLLRLL cov600_t_LLLLRLLLLRLR
theorem cov600_t_LLLLRLLLLRR : cover3 600 true 39 (splitR (splitR (splitL (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitL root))))))))))) = true := by decide +kernel
theorem cov600_t_LLLLRLLLLR : cover3 600 true 40 (splitR (splitL (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitL root)))))))))) = true :=
  cover3_step cov600_t_LLLLRLLLLRL cov600_t_LLLLRLLLLRR
theorem cov600_t_LLLLRLLLL : cover3 600 true 41 (splitL (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitL root))))))))) = true :=
  cover3_step cov600_t_LLLLRLLLLL cov600_t_LLLLRLLLLR
theorem cov600_t_LLLLRLLLRLLL : cover3 600 true 38 (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitL root)))))))))))) = true := by decide +kernel
theorem cov600_t_LLLLRLLLRLLR : cover3 600 true 38 (splitR (splitL (splitL (splitR (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitL root)))))))))))) = true := by decide +kernel
theorem cov600_t_LLLLRLLLRLL : cover3 600 true 39 (splitL (splitL (splitR (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitL root))))))))))) = true :=
  cover3_step cov600_t_LLLLRLLLRLLL cov600_t_LLLLRLLLRLLR
theorem cov600_t_LLLLRLLLRLR : cover3 600 true 39 (splitR (splitL (splitR (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitL root))))))))))) = true := by decide +kernel
theorem cov600_t_LLLLRLLLRL : cover3 600 true 40 (splitL (splitR (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitL root)))))))))) = true :=
  cover3_step cov600_t_LLLLRLLLRLL cov600_t_LLLLRLLLRLR
theorem cov600_t_LLLLRLLLRRLLL : cover3 600 true 37 (splitL (splitL (splitL (splitR (splitR (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitL root))))))))))))) = true := by decide +kernel
theorem cov600_t_LLLLRLLLRRLLR : cover3 600 true 37 (splitR (splitL (splitL (splitR (splitR (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitL root))))))))))))) = true := by decide +kernel
theorem cov600_t_LLLLRLLLRRLL : cover3 600 true 38 (splitL (splitL (splitR (splitR (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitL root)))))))))))) = true :=
  cover3_step cov600_t_LLLLRLLLRRLLL cov600_t_LLLLRLLLRRLLR
theorem cov600_t_LLLLRLLLRRLR : cover3 600 true 38 (splitR (splitL (splitR (splitR (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitL root)))))))))))) = true := by decide +kernel
theorem cov600_t_LLLLRLLLRRL : cover3 600 true 39 (splitL (splitR (splitR (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitL root))))))))))) = true :=
  cover3_step cov600_t_LLLLRLLLRRLL cov600_t_LLLLRLLLRRLR
theorem cov600_t_LLLLRLLLRRR : cover3 600 true 39 (splitR (splitR (splitR (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitL root))))))))))) = true := by decide +kernel
theorem cov600_t_LLLLRLLLRR : cover3 600 true 40 (splitR (splitR (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitL root)))))))))) = true :=
  cover3_step cov600_t_LLLLRLLLRRL cov600_t_LLLLRLLLRRR
theorem cov600_t_LLLLRLLLR : cover3 600 true 41 (splitR (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitL root))))))))) = true :=
  cover3_step cov600_t_LLLLRLLLRL cov600_t_LLLLRLLLRR
theorem cov600_t_LLLLRLLL : cover3 600 true 42 (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitL root)))))))) = true :=
  cover3_step cov600_t_LLLLRLLLL cov600_t_LLLLRLLLR
theorem cov600_t_LLLLRLLR : cover3 600 true 42 (splitR (splitL (splitL (splitR (splitL (splitL (splitL (splitL root)))))))) = true := by decide +kernel
theorem cov600_t_LLLLRLL : cover3 600 true 43 (splitL (splitL (splitR (splitL (splitL (splitL (splitL root))))))) = true :=
  cover3_step cov600_t_LLLLRLLL cov600_t_LLLLRLLR
theorem cov600_t_LLLLRLR : cover3 600 true 43 (splitR (splitL (splitR (splitL (splitL (splitL (splitL root))))))) = true := by decide +kernel
theorem cov600_t_LLLLRL : cover3 600 true 44 (splitL (splitR (splitL (splitL (splitL (splitL root)))))) = true :=
  cover3_step cov600_t_LLLLRLL cov600_t_LLLLRLR
theorem cov600_t_LLLLRRLLLL : cover3 600 true 40 (splitL (splitL (splitL (splitL (splitR (splitR (splitL (splitL (splitL (splitL root)))))))))) = true := by decide +kernel
theorem cov600_t_LLLLRRLLLR : cover3 600 true 40 (splitR (splitL (splitL (splitL (splitR (splitR (splitL (splitL (splitL (splitL root)))))))))) = true := by decide +kernel
theorem cov600_t_LLLLRRLLL : cover3 600 true 41 (splitL (splitL (splitL (splitR (splitR (splitL (splitL (splitL (splitL root))))))))) = true :=
  cover3_step cov600_t_LLLLRRLLLL cov600_t_LLLLRRLLLR
theorem cov600_t_LLLLRRLLR : cover3 600 true 41 (splitR (splitL (splitL (splitR (splitR (splitL (splitL (splitL (splitL root))))))))) = true := by decide +kernel
theorem cov600_t_LLLLRRLL : cover3 600 true 42 (splitL (splitL (splitR (splitR (splitL (splitL (splitL (splitL root)))))))) = true :=
  cover3_step cov600_t_LLLLRRLLL cov600_t_LLLLRRLLR
theorem cov600_t_LLLLRRLR : cover3 600 true 42 (splitR (splitL (splitR (splitR (splitL (splitL (splitL (splitL root)))))))) = true := by decide +kernel
theorem cov600_t_LLLLRRL : cover3 600 true 43 (splitL (splitR (splitR (splitL (splitL (splitL (splitL root))))))) = true :=
  cover3_step cov600_t_LLLLRRLL cov600_t_LLLLRRLR
theorem cov600_t_LLLLRRR : cover3 600 true 43 (splitR (splitR (splitR (splitL (splitL (splitL (splitL root))))))) = true := by decide +kernel
theorem cov600_t_LLLLRR : cover3 600 true 44 (splitR (splitR (splitL (splitL (splitL (splitL root)))))) = true :=
  cover3_step cov600_t_LLLLRRL cov600_t_LLLLRRR
theorem cov600_t_LLLLR : cover3 600 true 45 (splitR (splitL (splitL (splitL (splitL root))))) = true :=
  cover3_step cov600_t_LLLLRL cov600_t_LLLLRR
theorem cov600_t_LLLL : cover3 600 true 46 (splitL (splitL (splitL (splitL root)))) = true :=
  cover3_step cov600_t_LLLLL cov600_t_LLLLR
theorem cov600_t_LLLR : cover3 600 true 46 (splitR (splitL (splitL (splitL root)))) = true := by decide +kernel
theorem cov600_t_LLL : cover3 600 true 47 (splitL (splitL (splitL root))) = true :=
  cover3_step cov600_t_LLLL cov600_t_LLLR
theorem cov600_t_LLRLLL : cover3 600 true 44 (splitL (splitL (splitL (splitR (splitL (splitL root)))))) = true := by decide +kernel
theorem cov600_t_LLRLLR : cover3 600 true 44 (splitR (splitL (splitL (splitR (splitL (splitL root)))))) = true := by decide +kernel
theorem cov600_t_LLRLL : cover3 600 true 45 (splitL (splitL (splitR (splitL (splitL root))))) = true :=
  cover3_step cov600_t_LLRLLL cov600_t_LLRLLR
theorem cov600_t_LLRLR : cover3 600 true 45 (splitR (splitL (splitR (splitL (splitL root))))) = true := by decide +kernel
theorem cov600_t_LLRL : cover3 600 true 46 (splitL (splitR (splitL (splitL root)))) = true :=
  cover3_step cov600_t_LLRLL cov600_t_LLRLR
theorem cov600_t_LLRR : cover3 600 true 46 (splitR (splitR (splitL (splitL root)))) = true := by decide +kernel
theorem cov600_t_LLR : cover3 600 true 47 (splitR (splitL (splitL root))) = true :=
  cover3_step cov600_t_LLRL cov600_t_LLRR
theorem cov600_t_LL : cover3 600 true 48 (splitL (splitL root)) = true :=
  cover3_step cov600_t_LLL cov600_t_LLR
theorem cov600_t_LRLLLLLLLLLLL : cover3 600 true 37 (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitR (splitL root))))))))))))) = true := by decide +kernel
theorem cov600_t_LRLLLLLLLLLLR : cover3 600 true 37 (splitR (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitR (splitL root))))))))))))) = true := by decide +kernel
theorem cov600_t_LRLLLLLLLLLL : cover3 600 true 38 (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitR (splitL root)))))))))))) = true :=
  cover3_step cov600_t_LRLLLLLLLLLLL cov600_t_LRLLLLLLLLLLR
theorem cov600_t_LRLLLLLLLLLR : cover3 600 true 38 (splitR (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitR (splitL root)))))))))))) = true := by decide +kernel
theorem cov600_t_LRLLLLLLLLL : cover3 600 true 39 (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitR (splitL root))))))))))) = true :=
  cover3_step cov600_t_LRLLLLLLLLLL cov600_t_LRLLLLLLLLLR
theorem cov600_t_LRLLLLLLLLR : cover3 600 true 39 (splitR (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitR (splitL root))))))))))) = true := by decide +kernel
theorem cov600_t_LRLLLLLLLL : cover3 600 true 40 (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitR (splitL root)))))))))) = true :=
  cover3_step cov600_t_LRLLLLLLLLL cov600_t_LRLLLLLLLLR
theorem cov600_t_LRLLLLLLLRLLLL : cover3 600 true 36 (splitL (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitR (splitL root)))))))))))))) = true := by decide +kernel
theorem cov600_t_LRLLLLLLLRLLLR : cover3 600 true 36 (splitR (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitR (splitL root)))))))))))))) = true := by decide +kernel
theorem cov600_t_LRLLLLLLLRLLL : cover3 600 true 37 (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitR (splitL root))))))))))))) = true :=
  cover3_step cov600_t_LRLLLLLLLRLLLL cov600_t_LRLLLLLLLRLLLR
theorem cov600_t_LRLLLLLLLRLLR : cover3 600 true 37 (splitR (splitL (splitL (splitR (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitR (splitL root))))))))))))) = true := by decide +kernel
theorem cov600_t_LRLLLLLLLRLL : cover3 600 true 38 (splitL (splitL (splitR (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitR (splitL root)))))))))))) = true :=
  cover3_step cov600_t_LRLLLLLLLRLLL cov600_t_LRLLLLLLLRLLR
theorem cov600_t_LRLLLLLLLRLR : cover3 600 true 38 (splitR (splitL (splitR (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitR (splitL root)))))))))))) = true := by decide +kernel
theorem cov600_t_LRLLLLLLLRL : cover3 600 true 39 (splitL (splitR (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitR (splitL root))))))))))) = true :=
  cover3_step cov600_t_LRLLLLLLLRLL cov600_t_LRLLLLLLLRLR
theorem cov600_t_LRLLLLLLLRR : cover3 600 true 39 (splitR (splitR (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitR (splitL root))))))))))) = true := by decide +kernel
theorem cov600_t_LRLLLLLLLR : cover3 600 true 40 (splitR (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitR (splitL root)))))))))) = true :=
  cover3_step cov600_t_LRLLLLLLLRL cov600_t_LRLLLLLLLRR
theorem cov600_t_LRLLLLLLL : cover3 600 true 41 (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitR (splitL root))))))))) = true :=
  cover3_step cov600_t_LRLLLLLLLL cov600_t_LRLLLLLLLR
theorem cov600_t_LRLLLLLLRL : cover3 600 true 40 (splitL (splitR (splitL (splitL (splitL (splitL (splitL (splitL (splitR (splitL root)))))))))) = true := by decide +kernel
theorem cov600_t_LRLLLLLLRR : cover3 600 true 40 (splitR (splitR (splitL (splitL (splitL (splitL (splitL (splitL (splitR (splitL root)))))))))) = true := by decide +kernel
theorem cov600_t_LRLLLLLLR : cover3 600 true 41 (splitR (splitL (splitL (splitL (splitL (splitL (splitL (splitR (splitL root))))))))) = true :=
  cover3_step cov600_t_LRLLLLLLRL cov600_t_LRLLLLLLRR
theorem cov600_t_LRLLLLLL : cover3 600 true 42 (splitL (splitL (splitL (splitL (splitL (splitL (splitR (splitL root)))))))) = true :=
  cover3_step cov600_t_LRLLLLLLL cov600_t_LRLLLLLLR
theorem cov600_t_LRLLLLLR : cover3 600 true 42 (splitR (splitL (splitL (splitL (splitL (splitL (splitR (splitL root)))))))) = true := by decide +kernel
theorem cov600_t_LRLLLLL : cover3 600 true 43 (splitL (splitL (splitL (splitL (splitL (splitR (splitL root))))))) = true :=
  cover3_step cov600_t_LRLLLLLL cov600_t_LRLLLLLR
theorem cov600_t_LRLLLLR : cover3 600 true 43 (splitR (splitL (splitL (splitL (splitL (splitR (splitL root))))))) = true := by decide +kernel
theorem cov600_t_LRLLLL : cover3 600 true 44 (splitL (splitL (splitL (splitL (splitR (splitL root)))))) = true :=
  cover3_step cov600_t_LRLLLLL cov600_t_LRLLLLR
theorem cov600_t_LRLLLRLLLLLLLLLL : cover3 600 true 34 (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitR (splitL root)))))))))))))))) = true := by decide +kernel
theorem cov600_t_LRLLLRLLLLLLLLLR : cover3 600 true 34 (splitR (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitR (splitL root)))))))))))))))) = true := by decide +kernel
theorem cov600_t_LRLLLRLLLLLLLLL : cover3 600 true 35 (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitR (splitL root))))))))))))))) = true :=
  cover3_step cov600_t_LRLLLRLLLLLLLLLL cov600_t_LRLLLRLLLLLLLLLR
theorem cov600_t_LRLLLRLLLLLLLLR : cover3 600 true 35 (splitR (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitR (splitL root))))))))))))))) = true := by decide +kernel
theorem cov600_t_LRLLLRLLLLLLLL : cover3 600 true 36 (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitR (splitL root)))))))))))))) = true :=
  cover3_step cov600_t_LRLLLRLLLLLLLLL cov600_t_LRLLLRLLLLLLLLR
theorem cov600_t_LRLLLRLLLLLLLR : cover3 600 true 36 (splitR (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitR (splitL root)))))))))))))) = true := by decide +kernel
theorem cov600_t_LRLLLRLLLLLLL : cover3 600 true 37 (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitR (splitL root))))))))))))) = true :=
  cover3_step cov600_t_LRLLLRLLLLLLLL cov600_t_LRLLLRLLLLLLLR
theorem cov600_t_LRLLLRLLLLLLR : cover3 600 true 37 (splitR (splitL (splitL (splitL (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitR (splitL root))))))))))))) = true := by decide +kernel
theorem cov600_t_LRLLLRLLLLLL : cover3 600 true 38 (splitL (splitL (splitL (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitR (splitL root)))))))))))) = true :=
  cover3_step cov600_t_LRLLLRLLLLLLL cov600_t_LRLLLRLLLLLLR
theorem cov600_t_LRLLLRLLLLLR : cover3 600 true 38 (splitR (splitL (splitL (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitR (splitL root)))))))))))) = true := by decide +kernel
theorem cov600_t_LRLLLRLLLLL : cover3 600 true 39 (splitL (splitL (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitR (splitL root))))))))))) = true :=
  cover3_step cov600_t_LRLLLRLLLLLL cov600_t_LRLLLRLLLLLR
theorem cov600_t_LRLLLRLLLLR : cover3 600 true 39 (splitR (splitL (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitR (splitL root))))))))))) = true := by decide +kernel
theorem cov600_t_LRLLLRLLLL : cover3 600 true 40 (splitL (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitR (splitL root)))))))))) = true :=
  cover3_step cov600_t_LRLLLRLLLLL cov600_t_LRLLLRLLLLR
theorem cov600_t_LRLLLRLLLR : cover3 600 true 40 (splitR (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitR (splitL root)))))))))) = true := by decide +kernel
theorem cov600_t_LRLLLRLLL : cover3 600 true 41 (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitR (splitL root))))))))) = true :=
  cover3_step cov600_t_LRLLLRLLLL cov600_t_LRLLLRLLLR
theorem cov600_t_LRLLLRLLR : cover3 600 true 41 (splitR (splitL (splitL (splitR (splitL (splitL (splitL (splitR (splitL root))))))))) = true := by decide +kernel
theorem cov600_t_LRLLLRLL : cover3 600 true 42 (splitL (splitL (splitR (splitL (splitL (splitL (splitR (splitL root)))))))) = true :=
  cover3_step cov600_t_LRLLLRLLL cov600_t_LRLLLRLLR
theorem cov600_t_LRLLLRLR : cover3 600 true 42 (splitR (splitL (splitR (splitL (splitL (splitL (splitR (splitL root)))))))) = true := by decide +kernel
theorem cov600_t_LRLLLRL : cover3 600 true 43 (splitL (splitR (splitL (splitL (splitL (splitR (splitL root))))))) = true :=
  cover3_step cov600_t_LRLLLRLL cov600_t_LRLLLRLR
theorem cov600_t_LRLLLRRL : cover3 600 true 42 (splitL (splitR (splitR (splitL (splitL (splitL (splitR (splitL root)))))))) = true := by decide +kernel
theorem cov600_t_LRLLLRRR : cover3 600 true 42 (splitR (splitR (splitR (splitL (splitL (splitL (splitR (splitL root)))))))) = true := by decide +kernel
theorem cov600_t_LRLLLRR : cover3 600 true 43 (splitR (splitR (splitL (splitL (splitL (splitR (splitL root))))))) = true :=
  cover3_step cov600_t_LRLLLRRL cov600_t_LRLLLRRR
theorem cov600_t_LRLLLR : cover3 600 true 44 (splitR (splitL (splitL (splitL (splitR (splitL root)))))) = true :=
  cover3_step cov600_t_LRLLLRL cov600_t_LRLLLRR
theorem cov600_t_LRLLL : cover3 600 true 45 (splitL (splitL (splitL (splitR (splitL root))))) = true :=
  cover3_step cov600_t_LRLLLL cov600_t_LRLLLR
theorem cov600_t_LRLLRLLL : cover3 600 true 42 (splitL (splitL (splitL (splitR (splitL (splitL (splitR (splitL root)))))))) = true := by decide +kernel
theorem cov600_t_LRLLRLLR : cover3 600 true 42 (splitR (splitL (splitL (splitR (splitL (splitL (splitR (splitL root)))))))) = true := by decide +kernel
theorem cov600_t_LRLLRLL : cover3 600 true 43 (splitL (splitL (splitR (splitL (splitL (splitR (splitL root))))))) = true :=
  cover3_step cov600_t_LRLLRLLL cov600_t_LRLLRLLR
theorem cov600_t_LRLLRLR : cover3 600 true 43 (splitR (splitL (splitR (splitL (splitL (splitR (splitL root))))))) = true := by decide +kernel
theorem cov600_t_LRLLRL : cover3 600 true 44 (splitL (splitR (splitL (splitL (splitR (splitL root)))))) = true :=
  cover3_step cov600_t_LRLLRLL cov600_t_LRLLRLR
theorem cov600_t_LRLLRRLL : cover3 600 true 42 (splitL (splitL (splitR (splitR (splitL (splitL (splitR (splitL root)))))))) = true := by decide +kernel
theorem cov600_t_LRLLRRLR : cover3 600 true 42 (splitR (splitL (splitR (splitR (splitL (splitL (splitR (splitL root)))))))) = true := by decide +kernel
theorem cov600_t_LRLLRRL : cover3 600 true 43 (splitL (splitR (splitR (splitL (splitL (splitR (splitL root))))))) = true :=
  cover3_step cov600_t_LRLLRRLL cov600_t_LRLLRRLR
theorem cov600_t_LRLLRRR : cover3 600 true 43 (splitR (splitR (splitR (splitL (splitL (splitR (splitL root))))))) = true := by decide +kernel
theorem cov600_t_LRLLRR : cover3 600 true 44 (splitR (splitR (splitL (splitL (splitR (splitL root)))))) = true :=
  cover3_step cov600_t_LRLLRRL cov600_t_LRLLRRR
theorem cov600_t_LRLLR : cover3 600 true 45 (splitR (splitL (splitL (splitR (splitL root))))) = true :=
  cover3_step cov600_t_LRLLRL cov600_t_LRLLRR
theorem cov600_t_LRLL : cover3 600 true 46 (splitL (splitL (splitR (splitL root)))) = true :=
  cover3_step cov600_t_LRLLL cov600_t_LRLLR
theorem cov600_t_LRLR : cover3 600 true 46 (splitR (splitL (splitR (splitL root)))) = true := by decide +kernel
theorem cov600_t_LRL : cover3 600 true 47 (splitL (splitR (splitL root))) = true :=
  cover3_step cov600_t_LRLL cov600_t_LRLR
theorem cov600_t_LRRLLL : cover3 600 true 44 (splitL (splitL (splitL (splitR (splitR (splitL root)))))) = true := by decide +kernel
theorem cov600_t_LRRLLR : cover3 600 true 44 (splitR (splitL (splitL (splitR (splitR (splitL root)))))) = true := by decide +kernel
theorem cov600_t_LRRLL : cover3 600 true 45 (splitL (splitL (splitR (splitR (splitL root))))) = true :=
  cover3_step cov600_t_LRRLLL cov600_t_LRRLLR
theorem cov600_t_LRRLR : cover3 600 true 45 (splitR (splitL (splitR (splitR (splitL root))))) = true := by decide +kernel
theorem cov600_t_LRRL : cover3 600 true 46 (splitL (splitR (splitR (splitL root)))) = true :=
  cover3_step cov600_t_LRRLL cov600_t_LRRLR
theorem cov600_t_LRRR : cover3 600 true 46 (splitR (splitR (splitR (splitL root)))) = true := by decide +kernel
theorem cov600_t_LRR : cover3 600 true 47 (splitR (splitR (splitL root))) = true :=
  cover3_step cov600_t_LRRL cov600_t_LRRR
theorem cov600_t_LR : cover3 600 true 48 (splitR (splitL root)) = true :=
  cover3_step cov600_t_LRL cov600_t_LRR
theorem cov600_t_L : cover3 600 true 49 (splitL root) = true :=
  cover3_step cov600_t_LL cov600_t_LR
theorem cov600_t_RLLLLLLLLLL : cover3 600 true 39 (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitR root))))))))))) = true := by decide +kernel
theorem cov600_t_RLLLLLLLLLR : cover3 600 true 39 (splitR (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitR root))))))))))) = true := by decide +kernel
theorem cov600_t_RLLLLLLLLL : cover3 600 true 40 (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitR root)))))))))) = true :=
  cover3_step cov600_t_RLLLLLLLLLL cov600_t_RLLLLLLLLLR
theorem cov600_t_RLLLLLLLLRL : cover3 600 true 39 (splitL (splitR (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitR root))))))))))) = true := by decide +kernel
theorem cov600_t_RLLLLLLLLRR : cover3 600 true 39 (splitR (splitR (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitR root))))))))))) = true := by decide +kernel
theorem cov600_t_RLLLLLLLLR : cover3 600 true 40 (splitR (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitR root)))))))))) = true :=
  cover3_step cov600_t_RLLLLLLLLRL cov600_t_RLLLLLLLLRR
theorem cov600_t_RLLLLLLLL : cover3 600 true 41 (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitR root))))))))) = true :=
  cover3_step cov600_t_RLLLLLLLLL cov600_t_RLLLLLLLLR
theorem cov600_t_RLLLLLLLRLL : cover3 600 true 39 (splitL (splitL (splitR (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitR root))))))))))) = true := by decide +kernel
theorem cov600_t_RLLLLLLLRLR : cover3 600 true 39 (splitR (splitL (splitR (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitR root))))))))))) = true := by decide +kernel
theorem cov600_t_RLLLLLLLRL : cover3 600 true 40 (splitL (splitR (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitR root)))))))))) = true :=
  cover3_step cov600_t_RLLLLLLLRLL cov600_t_RLLLLLLLRLR
theorem cov600_t_RLLLLLLLRR : cover3 600 true 40 (splitR (splitR (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitR root)))))))))) = true := by decide +kernel
theorem cov600_t_RLLLLLLLR : cover3 600 true 41 (splitR (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitR root))))))))) = true :=
  cover3_step cov600_t_RLLLLLLLRL cov600_t_RLLLLLLLRR
theorem cov600_t_RLLLLLLL : cover3 600 true 42 (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitR root)))))))) = true :=
  cover3_step cov600_t_RLLLLLLLL cov600_t_RLLLLLLLR
theorem cov600_t_RLLLLLLR : cover3 600 true 42 (splitR (splitL (splitL (splitL (splitL (splitL (splitL (splitR root)))))))) = true := by decide +kernel
theorem cov600_t_RLLLLLL : cover3 600 true 43 (splitL (splitL (splitL (splitL (splitL (splitL (splitR root))))))) = true :=
  cover3_step cov600_t_RLLLLLLL cov600_t_RLLLLLLR
theorem cov600_t_RLLLLLR : cover3 600 true 43 (splitR (splitL (splitL (splitL (splitL (splitL (splitR root))))))) = true := by decide +kernel
theorem cov600_t_RLLLLL : cover3 600 true 44 (splitL (splitL (splitL (splitL (splitL (splitR root)))))) = true :=
  cover3_step cov600_t_RLLLLLL cov600_t_RLLLLLR
theorem cov600_t_RLLLLRLLL : cover3 600 true 41 (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitL (splitR root))))))))) = true := by decide +kernel
theorem cov600_t_RLLLLRLLR : cover3 600 true 41 (splitR (splitL (splitL (splitR (splitL (splitL (splitL (splitL (splitR root))))))))) = true := by decide +kernel
theorem cov600_t_RLLLLRLL : cover3 600 true 42 (splitL (splitL (splitR (splitL (splitL (splitL (splitL (splitR root)))))))) = true :=
  cover3_step cov600_t_RLLLLRLLL cov600_t_RLLLLRLLR
theorem cov600_t_RLLLLRLR : cover3 600 true 42 (splitR (splitL (splitR (splitL (splitL (splitL (splitL (splitR root)))))))) = true := by decide +kernel
theorem cov600_t_RLLLLRL : cover3 600 true 43 (splitL (splitR (splitL (splitL (splitL (splitL (splitR root))))))) = true :=
  cover3_step cov600_t_RLLLLRLL cov600_t_RLLLLRLR
theorem cov600_t_RLLLLRR : cover3 600 true 43 (splitR (splitR (splitL (splitL (splitL (splitL (splitR root))))))) = true := by decide +kernel
theorem cov600_t_RLLLLR : cover3 600 true 44 (splitR (splitL (splitL (splitL (splitL (splitR root)))))) = true :=
  cover3_step cov600_t_RLLLLRL cov600_t_RLLLLRR
theorem cov600_t_RLLLL : cover3 600 true 45 (splitL (splitL (splitL (splitL (splitR root))))) = true :=
  cover3_step cov600_t_RLLLLL cov600_t_RLLLLR
theorem cov600_t_RLLLRLLLLLL : cover3 600 true 39 (splitL (splitL (splitL (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitR root))))))))))) = true := by decide +kernel
theorem cov600_t_RLLLRLLLLLR : cover3 600 true 39 (splitR (splitL (splitL (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitR root))))))))))) = true := by decide +kernel
theorem cov600_t_RLLLRLLLLL : cover3 600 true 40 (splitL (splitL (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitR root)))))))))) = true :=
  cover3_step cov600_t_RLLLRLLLLLL cov600_t_RLLLRLLLLLR
theorem cov600_t_RLLLRLLLLR : cover3 600 true 40 (splitR (splitL (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitR root)))))))))) = true := by decide +kernel
theorem cov600_t_RLLLRLLLL : cover3 600 true 41 (splitL (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitR root))))))))) = true :=
  cover3_step cov600_t_RLLLRLLLLL cov600_t_RLLLRLLLLR
theorem cov600_t_RLLLRLLLRLL : cover3 600 true 39 (splitL (splitL (splitR (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitR root))))))))))) = true := by decide +kernel
theorem cov600_t_RLLLRLLLRLR : cover3 600 true 39 (splitR (splitL (splitR (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitR root))))))))))) = true := by decide +kernel
theorem cov600_t_RLLLRLLLRL : cover3 600 true 40 (splitL (splitR (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitR root)))))))))) = true :=
  cover3_step cov600_t_RLLLRLLLRLL cov600_t_RLLLRLLLRLR
theorem cov600_t_RLLLRLLLRR : cover3 600 true 40 (splitR (splitR (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitR root)))))))))) = true := by decide +kernel
theorem cov600_t_RLLLRLLLR : cover3 600 true 41 (splitR (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitR root))))))))) = true :=
  cover3_step cov600_t_RLLLRLLLRL cov600_t_RLLLRLLLRR
theorem cov600_t_RLLLRLLL : cover3 600 true 42 (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitR root)))))))) = true :=
  cover3_step cov600_t_RLLLRLLLL cov600_t_RLLLRLLLR
theorem cov600_t_RLLLRLLR : cover3 600 true 42 (splitR (splitL (splitL (splitR (splitL (splitL (splitL (splitR root)))))))) = true := by decide +kernel
theorem cov600_t_RLLLRLL : cover3 600 true 43 (splitL (splitL (splitR (splitL (splitL (splitL (splitR root))))))) = true :=
  cover3_step cov600_t_RLLLRLLL cov600_t_RLLLRLLR
theorem cov600_t_RLLLRLR : cover3 600 true 43 (splitR (splitL (splitR (splitL (splitL (splitL (splitR root))))))) = true := by decide +kernel
theorem cov600_t_RLLLRL : cover3 600 true 44 (splitL (splitR (splitL (splitL (splitL (splitR root)))))) = true :=
  cover3_step cov600_t_RLLLRLL cov600_t_RLLLRLR
theorem cov600_t_RLLLRRLL : cover3 600 true 42 (splitL (splitL (splitR (splitR (splitL (splitL (splitL (splitR root)))))))) = true := by decide +kernel
theorem cov600_t_RLLLRRLR : cover3 600 true 42 (splitR (splitL (splitR (splitR (splitL (splitL (splitL (splitR root)))))))) = true := by decide +kernel
theorem cov600_t_RLLLRRL : cover3 600 true 43 (splitL (splitR (splitR (splitL (splitL (splitL (splitR root))))))) = true :=
  cover3_step cov600_t_RLLLRRLL cov600_t_RLLLRRLR
theorem cov600_t_RLLLRRR : cover3 600 true 43 (splitR (splitR (splitR (splitL (splitL (splitL (splitR root))))))) = true := by decide +kernel
theorem cov600_t_RLLLRR : cover3 600 true 44 (splitR (splitR (splitL (splitL (splitL (splitR root)))))) = true :=
  cover3_step cov600_t_RLLLRRL cov600_t_RLLLRRR
theorem cov600_t_RLLLR : cover3 600 true 45 (splitR (splitL (splitL (splitL (splitR root))))) = true :=
  cover3_step cov600_t_RLLLRL cov600_t_RLLLRR
theorem cov600_t_RLLL : cover3 600 true 46 (splitL (splitL (splitL (splitR root)))) = true :=
  cover3_step cov600_t_RLLLL cov600_t_RLLLR
theorem cov600_t_RLLR : cover3 600 true 46 (splitR (splitL (splitL (splitR root)))) = true := by decide +kernel
theorem cov600_t_RLL : cover3 600 true 47 (splitL (splitL (splitR root))) = true :=
  cover3_step cov600_t_RLLL cov600_t_RLLR
theorem cov600_t_RLRLL : cover3 600 true 45 (splitL (splitL (splitR (splitL (splitR root))))) = true := by decide +kernel
theorem cov600_t_RLRLR : cover3 600 true 45 (splitR (splitL (splitR (splitL (splitR root))))) = true := by decide +kernel
theorem cov600_t_RLRL : cover3 600 true 46 (splitL (splitR (splitL (splitR root)))) = true :=
  cover3_step cov600_t_RLRLL cov600_t_RLRLR
theorem cov600_t_RLRR : cover3 600 true 46 (splitR (splitR (splitL (splitR root)))) = true := by decide +kernel
theorem cov600_t_RLR : cover3 600 true 47 (splitR (splitL (splitR root))) = true :=
  cover3_step cov600_t_RLRL cov600_t_RLRR
theorem cov600_t_RL : cover3 600 true 48 (splitL (splitR root)) = true :=
  cover3_step cov600_t_RLL cov600_t_RLR
theorem cov600_t_RRLLLL : cover3 600 true 44 (splitL (splitL (splitL (splitL (splitR (splitR root)))))) = true := by decide +kernel
theorem cov600_t_RRLLLR : cover3 600 true 44 (splitR (splitL (splitL (splitL (splitR (splitR root)))))) = true := by decide +kernel
theorem cov600_t_RRLLL : cover3 600 true 45 (splitL (splitL (splitL (splitR (splitR root))))) = true :=
  cover3_step cov600_t_RRLLLL cov600_t_RRLLLR
theorem cov600_t_RRLLR : cover3 600 true 45 (splitR (splitL (splitL (splitR (splitR root))))) = true := by decide +kernel
theorem cov600_t_RRLL : cover3 600 true 46 (splitL (splitL (splitR (splitR root)))) = true :=
  cover3_step cov600_t_RRLLL cov600_t_RRLLR
theorem cov600_t_RRLR : cover3 600 true 46 (splitR (splitL (splitR (splitR root)))) = true := by decide +kernel
theorem cov600_t_RRL : cover3 600 true 47 (splitL (splitR (splitR root))) = true :=
  cover3_step cov600_t_RRLL cov600_t_RRLR
theorem cov600_t_RRR : cover3 600 true 47 (splitR (splitR (splitR root))) = true := by decide +kernel
theorem cov600_t_RR : cover3 600 true 48 (splitR (splitR root)) = true :=
  cover3_step cov600_t_RRL cov600_t_RRR
theorem cov600_t_R : cover3 600 true 49 (splitR root) = true :=
  cover3_step cov600_t_RL cov600_t_RR
theorem cov600_t_root : cover3 600 true 50 root = true :=
  cover3_step cov600_t_L cov600_t_R
theorem cov600_f_LLLLLLLLLLLLL : cover3 600 false 37 (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL root))))))))))))) = true := by decide +kernel
theorem cov600_f_LLLLLLLLLLLLR : cover3 600 false 37 (splitR (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL root))))))))))))) = true := by decide +kernel
theorem cov600_f_LLLLLLLLLLLL : cover3 600 false 38 (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL root)))))))))))) = true :=
  cover3_step cov600_f_LLLLLLLLLLLLL cov600_f_LLLLLLLLLLLLR
theorem cov600_f_LLLLLLLLLLLR : cover3 600 false 38 (splitR (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL root)))))))))))) = true := by decide +kernel
theorem cov600_f_LLLLLLLLLLL : cover3 600 false 39 (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL root))))))))))) = true :=
  cover3_step cov600_f_LLLLLLLLLLLL cov600_f_LLLLLLLLLLLR
theorem cov600_f_LLLLLLLLLLR : cover3 600 false 39 (splitR (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL root))))))))))) = true := by decide +kernel
theorem cov600_f_LLLLLLLLLL : cover3 600 false 40 (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL root)))))))))) = true :=
  cover3_step cov600_f_LLLLLLLLLLL cov600_f_LLLLLLLLLLR
theorem cov600_f_LLLLLLLLLRLLLL : cover3 600 false 36 (splitL (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL root)))))))))))))) = true := by decide +kernel
theorem cov600_f_LLLLLLLLLRLLLR : cover3 600 false 36 (splitR (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL root)))))))))))))) = true := by decide +kernel
theorem cov600_f_LLLLLLLLLRLLL : cover3 600 false 37 (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL root))))))))))))) = true :=
  cover3_step cov600_f_LLLLLLLLLRLLLL cov600_f_LLLLLLLLLRLLLR
theorem cov600_f_LLLLLLLLLRLLR : cover3 600 false 37 (splitR (splitL (splitL (splitR (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL root))))))))))))) = true := by decide +kernel
theorem cov600_f_LLLLLLLLLRLL : cover3 600 false 38 (splitL (splitL (splitR (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL root)))))))))))) = true :=
  cover3_step cov600_f_LLLLLLLLLRLLL cov600_f_LLLLLLLLLRLLR
theorem cov600_f_LLLLLLLLLRLR : cover3 600 false 38 (splitR (splitL (splitR (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL root)))))))))))) = true := by decide +kernel
theorem cov600_f_LLLLLLLLLRL : cover3 600 false 39 (splitL (splitR (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL root))))))))))) = true :=
  cover3_step cov600_f_LLLLLLLLLRLL cov600_f_LLLLLLLLLRLR
theorem cov600_f_LLLLLLLLLRR : cover3 600 false 39 (splitR (splitR (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL root))))))))))) = true := by decide +kernel
theorem cov600_f_LLLLLLLLLR : cover3 600 false 40 (splitR (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL root)))))))))) = true :=
  cover3_step cov600_f_LLLLLLLLLRL cov600_f_LLLLLLLLLRR
theorem cov600_f_LLLLLLLLL : cover3 600 false 41 (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL root))))))))) = true :=
  cover3_step cov600_f_LLLLLLLLLL cov600_f_LLLLLLLLLR
theorem cov600_f_LLLLLLLLRL : cover3 600 false 40 (splitL (splitR (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL root)))))))))) = true := by decide +kernel
theorem cov600_f_LLLLLLLLRR : cover3 600 false 40 (splitR (splitR (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL root)))))))))) = true := by decide +kernel
theorem cov600_f_LLLLLLLLR : cover3 600 false 41 (splitR (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL root))))))))) = true :=
  cover3_step cov600_f_LLLLLLLLRL cov600_f_LLLLLLLLRR
theorem cov600_f_LLLLLLLL : cover3 600 false 42 (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL root)))))))) = true :=
  cover3_step cov600_f_LLLLLLLLL cov600_f_LLLLLLLLR
theorem cov600_f_LLLLLLLR : cover3 600 false 42 (splitR (splitL (splitL (splitL (splitL (splitL (splitL (splitL root)))))))) = true := by decide +kernel
theorem cov600_f_LLLLLLL : cover3 600 false 43 (splitL (splitL (splitL (splitL (splitL (splitL (splitL root))))))) = true :=
  cover3_step cov600_f_LLLLLLLL cov600_f_LLLLLLLR
theorem cov600_f_LLLLLLR : cover3 600 false 43 (splitR (splitL (splitL (splitL (splitL (splitL (splitL root))))))) = true := by decide +kernel
theorem cov600_f_LLLLLL : cover3 600 false 44 (splitL (splitL (splitL (splitL (splitL (splitL root)))))) = true :=
  cover3_step cov600_f_LLLLLLL cov600_f_LLLLLLR
theorem cov600_f_LLLLLRLLLLLLL : cover3 600 false 37 (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitL (splitL root))))))))))))) = true := by decide +kernel
theorem cov600_f_LLLLLRLLLLLLR : cover3 600 false 37 (splitR (splitL (splitL (splitL (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitL (splitL root))))))))))))) = true := by decide +kernel
theorem cov600_f_LLLLLRLLLLLL : cover3 600 false 38 (splitL (splitL (splitL (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitL (splitL root)))))))))))) = true :=
  cover3_step cov600_f_LLLLLRLLLLLLL cov600_f_LLLLLRLLLLLLR
theorem cov600_f_LLLLLRLLLLLR : cover3 600 false 38 (splitR (splitL (splitL (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitL (splitL root)))))))))))) = true := by decide +kernel
theorem cov600_f_LLLLLRLLLLL : cover3 600 false 39 (splitL (splitL (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitL (splitL root))))))))))) = true :=
  cover3_step cov600_f_LLLLLRLLLLLL cov600_f_LLLLLRLLLLLR
theorem cov600_f_LLLLLRLLLLR : cover3 600 false 39 (splitR (splitL (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitL (splitL root))))))))))) = true := by decide +kernel
theorem cov600_f_LLLLLRLLLL : cover3 600 false 40 (splitL (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitL (splitL root)))))))))) = true :=
  cover3_step cov600_f_LLLLLRLLLLL cov600_f_LLLLLRLLLLR
theorem cov600_f_LLLLLRLLLRL : cover3 600 false 39 (splitL (splitR (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitL (splitL root))))))))))) = true := by decide +kernel
theorem cov600_f_LLLLLRLLLRR : cover3 600 false 39 (splitR (splitR (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitL (splitL root))))))))))) = true := by decide +kernel
theorem cov600_f_LLLLLRLLLR : cover3 600 false 40 (splitR (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitL (splitL root)))))))))) = true :=
  cover3_step cov600_f_LLLLLRLLLRL cov600_f_LLLLLRLLLRR
theorem cov600_f_LLLLLRLLL : cover3 600 false 41 (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitL (splitL root))))))))) = true :=
  cover3_step cov600_f_LLLLLRLLLL cov600_f_LLLLLRLLLR
theorem cov600_f_LLLLLRLLR : cover3 600 false 41 (splitR (splitL (splitL (splitR (splitL (splitL (splitL (splitL (splitL root))))))))) = true := by decide +kernel
theorem cov600_f_LLLLLRLL : cover3 600 false 42 (splitL (splitL (splitR (splitL (splitL (splitL (splitL (splitL root)))))))) = true :=
  cover3_step cov600_f_LLLLLRLLL cov600_f_LLLLLRLLR
theorem cov600_f_LLLLLRLR : cover3 600 false 42 (splitR (splitL (splitR (splitL (splitL (splitL (splitL (splitL root)))))))) = true := by decide +kernel
theorem cov600_f_LLLLLRL : cover3 600 false 43 (splitL (splitR (splitL (splitL (splitL (splitL (splitL root))))))) = true :=
  cover3_step cov600_f_LLLLLRLL cov600_f_LLLLLRLR
theorem cov600_f_LLLLLRR : cover3 600 false 43 (splitR (splitR (splitL (splitL (splitL (splitL (splitL root))))))) = true := by decide +kernel
theorem cov600_f_LLLLLR : cover3 600 false 44 (splitR (splitL (splitL (splitL (splitL (splitL root)))))) = true :=
  cover3_step cov600_f_LLLLLRL cov600_f_LLLLLRR
theorem cov600_f_LLLLL : cover3 600 false 45 (splitL (splitL (splitL (splitL (splitL root))))) = true :=
  cover3_step cov600_f_LLLLLL cov600_f_LLLLLR
theorem cov600_f_LLLLRLLLL : cover3 600 false 41 (splitL (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitL root))))))))) = true := by decide +kernel
theorem cov600_f_LLLLRLLLR : cover3 600 false 41 (splitR (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitL root))))))))) = true := by decide +kernel
theorem cov600_f_LLLLRLLL : cover3 600 false 42 (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitL root)))))))) = true :=
  cover3_step cov600_f_LLLLRLLLL cov600_f_LLLLRLLLR
theorem cov600_f_LLLLRLLR : cover3 600 false 42 (splitR (splitL (splitL (splitR (splitL (splitL (splitL (splitL root)))))))) = true := by decide +kernel
theorem cov600_f_LLLLRLL : cover3 600 false 43 (splitL (splitL (splitR (splitL (splitL (splitL (splitL root))))))) = true :=
  cover3_step cov600_f_LLLLRLLL cov600_f_LLLLRLLR
theorem cov600_f_LLLLRLR : cover3 600 false 43 (splitR (splitL (splitR (splitL (splitL (splitL (splitL root))))))) = true := by decide +kernel
theorem cov600_f_LLLLRL : cover3 600 false 44 (splitL (splitR (splitL (splitL (splitL (splitL root)))))) = true :=
  cover3_step cov600_f_LLLLRLL cov600_f_LLLLRLR
theorem cov600_f_LLLLRRL : cover3 600 false 43 (splitL (splitR (splitR (splitL (splitL (splitL (splitL root))))))) = true := by decide +kernel
theorem cov600_f_LLLLRRR : cover3 600 false 43 (splitR (splitR (splitR (splitL (splitL (splitL (splitL root))))))) = true := by decide +kernel
theorem cov600_f_LLLLRR : cover3 600 false 44 (splitR (splitR (splitL (splitL (splitL (splitL root)))))) = true :=
  cover3_step cov600_f_LLLLRRL cov600_f_LLLLRRR
theorem cov600_f_LLLLR : cover3 600 false 45 (splitR (splitL (splitL (splitL (splitL root))))) = true :=
  cover3_step cov600_f_LLLLRL cov600_f_LLLLRR
theorem cov600_f_LLLL : cover3 600 false 46 (splitL (splitL (splitL (splitL root)))) = true :=
  cover3_step cov600_f_LLLLL cov600_f_LLLLR
theorem cov600_f_LLLR : cover3 600 false 46 (splitR (splitL (splitL (splitL root)))) = true := by decide +kernel
theorem cov600_f_LLL : cover3 600 false 47 (splitL (splitL (splitL root))) = true :=
  cover3_step cov600_f_LLLL cov600_f_LLLR
theorem cov600_f_LLRLL : cover3 600 false 45 (splitL (splitL (splitR (splitL (splitL root))))) = true := by decide +kernel
theorem cov600_f_LLRLR : cover3 600 false 45 (splitR (splitL (splitR (splitL (splitL root))))) = true := by decide +kernel
theorem cov600_f_LLRL : cover3 600 false 46 (splitL (splitR (splitL (splitL root)))) = true :=
  cover3_step cov600_f_LLRLL cov600_f_LLRLR
theorem cov600_f_LLRR : cover3 600 false 46 (splitR (splitR (splitL (splitL root)))) = true := by decide +kernel
theorem cov600_f_LLR : cover3 600 false 47 (splitR (splitL (splitL root))) = true :=
  cover3_step cov600_f_LLRL cov600_f_LLRR
theorem cov600_f_LL : cover3 600 false 48 (splitL (splitL root)) = true :=
  cover3_step cov600_f_LLL cov600_f_LLR
theorem cov600_f_LRLLLLLLLLL : cover3 600 false 39 (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitR (splitL root))))))))))) = true := by decide +kernel
theorem cov600_f_LRLLLLLLLLR : cover3 600 false 39 (splitR (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitR (splitL root))))))))))) = true := by decide +kernel
theorem cov600_f_LRLLLLLLLL : cover3 600 false 40 (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitR (splitL root)))))))))) = true :=
  cover3_step cov600_f_LRLLLLLLLLL cov600_f_LRLLLLLLLLR
theorem cov600_f_LRLLLLLLLRLLL : cover3 600 false 37 (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitR (splitL root))))))))))))) = true := by decide +kernel
theorem cov600_f_LRLLLLLLLRLLR : cover3 600 false 37 (splitR (splitL (splitL (splitR (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitR (splitL root))))))))))))) = true := by decide +kernel
theorem cov600_f_LRLLLLLLLRLL : cover3 600 false 38 (splitL (splitL (splitR (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitR (splitL root)))))))))))) = true :=
  cover3_step cov600_f_LRLLLLLLLRLLL cov600_f_LRLLLLLLLRLLR
theorem cov600_f_LRLLLLLLLRLR : cover3 600 false 38 (splitR (splitL (splitR (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitR (splitL root)))))))))))) = true := by decide +kernel
theorem cov600_f_LRLLLLLLLRL : cover3 600 false 39 (splitL (splitR (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitR (splitL root))))))))))) = true :=
  cover3_step cov600_f_LRLLLLLLLRLL cov600_f_LRLLLLLLLRLR
theorem cov600_f_LRLLLLLLLRR : cover3 600 false 39 (splitR (splitR (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitR (splitL root))))))))))) = true := by decide +kernel
theorem cov600_f_LRLLLLLLLR : cover3 600 false 40 (splitR (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitR (splitL root)))))))))) = true :=
  cover3_step cov600_f_LRLLLLLLLRL cov600_f_LRLLLLLLLRR
theorem cov600_f_LRLLLLLLL : cover3 600 false 41 (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitR (splitL root))))))))) = true :=
  cover3_step cov600_f_LRLLLLLLLL cov600_f_LRLLLLLLLR
theorem cov600_f_LRLLLLLLR : cover3 600 false 41 (splitR (splitL (splitL (splitL (splitL (splitL (splitL (splitR (splitL root))))))))) = true := by decide +kernel
theorem cov600_f_LRLLLLLL : cover3 600 false 42 (splitL (splitL (splitL (splitL (splitL (splitL (splitR (splitL root)))))))) = true :=
  cover3_step cov600_f_LRLLLLLLL cov600_f_LRLLLLLLR
theorem cov600_f_LRLLLLLR : cover3 600 false 42 (splitR (splitL (splitL (splitL (splitL (splitL (splitR (splitL root)))))))) = true := by decide +kernel
theorem cov600_f_LRLLLLL : cover3 600 false 43 (splitL (splitL (splitL (splitL (splitL (splitR (splitL root))))))) = true :=
  cover3_step cov600_f_LRLLLLLL cov600_f_LRLLLLLR
theorem cov600_f_LRLLLLR : cover3 600 false 43 (splitR (splitL (splitL (splitL (splitL (splitR (splitL root))))))) = true := by decide +kernel
theorem cov600_f_LRLLLL : cover3 600 false 44 (splitL (splitL (splitL (splitL (splitR (splitL root)))))) = true :=
  cover3_step cov600_f_LRLLLLL cov600_f_LRLLLLR
theorem cov600_f_LRLLLRLLLLLLLL : cover3 600 false 36 (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitR (splitL root)))))))))))))) = true := by decide +kernel
theorem cov600_f_LRLLLRLLLLLLLR : cover3 600 false 36 (splitR (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitR (splitL root)))))))))))))) = true := by decide +kernel
theorem cov600_f_LRLLLRLLLLLLL : cover3 600 false 37 (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitR (splitL root))))))))))))) = true :=
  cover3_step cov600_f_LRLLLRLLLLLLLL cov600_f_LRLLLRLLLLLLLR
theorem cov600_f_LRLLLRLLLLLLR : cover3 600 false 37 (splitR (splitL (splitL (splitL (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitR (splitL root))))))))))))) = true := by decide +kernel
theorem cov600_f_LRLLLRLLLLLL : cover3 600 false 38 (splitL (splitL (splitL (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitR (splitL root)))))))))))) = true :=
  cover3_step cov600_f_LRLLLRLLLLLLL cov600_f_LRLLLRLLLLLLR
theorem cov600_f_LRLLLRLLLLLR : cover3 600 false 38 (splitR (splitL (splitL (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitR (splitL root)))))))))))) = true := by decide +kernel
theorem cov600_f_LRLLLRLLLLL : cover3 600 false 39 (splitL (splitL (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitR (splitL root))))))))))) = true :=
  cover3_step cov600_f_LRLLLRLLLLLL cov600_f_LRLLLRLLLLLR
theorem cov600_f_LRLLLRLLLLR : cover3 600 false 39 (splitR (splitL (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitR (splitL root))))))))))) = true := by decide +kernel
theorem cov600_f_LRLLLRLLLL : cover3 600 false 40 (splitL (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitR (splitL root)))))))))) = true :=
  cover3_step cov600_f_LRLLLRLLLLL cov600_f_LRLLLRLLLLR
theorem cov600_f_LRLLLRLLLR : cover3 600 false 40 (splitR (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitR (splitL root)))))))))) = true := by decide +kernel
theorem cov600_f_LRLLLRLLL : cover3 600 false 41 (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitR (splitL root))))))))) = true :=
  cover3_step cov600_f_LRLLLRLLLL cov600_f_LRLLLRLLLR
theorem cov600_f_LRLLLRLLR : cover3 600 false 41 (splitR (splitL (splitL (splitR (splitL (splitL (splitL (splitR (splitL root))))))))) = true := by decide +kernel
theorem cov600_f_LRLLLRLL : cover3 600 false 42 (splitL (splitL (splitR (splitL (splitL (splitL (splitR (splitL root)))))))) = true :=
  cover3_step cov600_f_LRLLLRLLL cov600_f_LRLLLRLLR
theorem cov600_f_LRLLLRLR : cover3 600 false 42 (splitR (splitL (splitR (splitL (splitL (splitL (splitR (splitL root)))))))) = true := by decide +kernel
theorem cov600_f_LRLLLRL : cover3 600 false 43 (splitL (splitR (splitL (splitL (splitL (splitR (splitL root))))))) = true :=
  cover3_step cov600_f_LRLLLRLL cov600_f_LRLLLRLR
theorem cov600_f_LRLLLRR : cover3 600 false 43 (splitR (splitR (splitL (splitL (splitL (splitR (splitL root))))))) = true := by decide +kernel
theorem cov600_f_LRLLLR : cover3 600 false 44 (splitR (splitL (splitL (splitL (splitR (splitL root)))))) = true :=
  cover3_step cov600_f_LRLLLRL cov600_f_LRLLLRR
theorem cov600_f_LRLLL : cover3 600 false 45 (splitL (splitL (splitL (splitR (splitL root))))) = true :=
  cover3_step cov600_f_LRLLLL cov600_f_LRLLLR
theorem cov600_f_LRLLRL : cover3 600 false 44 (splitL (splitR (splitL (splitL (splitR (splitL root)))))) = true := by decide +kernel
theorem cov600_f_LRLLRR : cover3 600 false 44 (splitR (splitR (splitL (splitL (splitR (splitL root)))))) = true := by decide +kernel
theorem cov600_f_LRLLR : cover3 600 false 45 (splitR (splitL (splitL (splitR (splitL root))))) = true :=
  cover3_step cov600_f_LRLLRL cov600_f_LRLLRR
theorem cov600_f_LRLL : cover3 600 false 46 (splitL (splitL (splitR (splitL root)))) = true :=
  cover3_step cov600_f_LRLLL cov600_f_LRLLR
theorem cov600_f_LRLR : cover3 600 false 46 (splitR (splitL (splitR (splitL root)))) = true := by decide +kernel
theorem cov600_f_LRL : cover3 600 false 47 (splitL (splitR (splitL root))) = true :=
  cover3_step cov600_f_LRLL cov600_f_LRLR
theorem cov600_f_LRRLL : cover3 600 false 45 (splitL (splitL (splitR (splitR (splitL root))))) = true := by decide +kernel
theorem cov600_f_LRRLR : cover3 600 false 45 (splitR (splitL (splitR (splitR (splitL root))))) = true := by decide +kernel
theorem cov600_f_LRRL : cover3 600 false 46 (splitL (splitR (splitR (splitL root)))) = true :=
  cover3_step cov600_f_LRRLL cov600_f_LRRLR
theorem cov600_f_LRRR : cover3 600 false 46 (splitR (splitR (splitR (splitL root)))) = true := by decide +kernel
theorem cov600_f_LRR : cover3 600 false 47 (splitR (splitR (splitL root))) = true :=
  cover3_step cov600_f_LRRL cov600_f_LRRR
theorem cov600_f_LR : cover3 600 false 48 (splitR (splitL root)) = true :=
  cover3_step cov600_f_LRL cov600_f_LRR
theorem cov600_f_L : cover3 600 false 49 (splitL root) = true :=
  cover3_step cov600_f_LL cov600_f_LR
theorem cov600_f_RLLLLL : cover3 600 false 44 (splitL (splitL (splitL (splitL (splitL (splitR root)))))) = true := by decide +kernel
theorem cov600_f_RLLLLR : cover3 600 false 44 (splitR (splitL (splitL (splitL (splitL (splitR root)))))) = true := by decide +kernel
theorem cov600_f_RLLLL : cover3 600 false 45 (splitL (splitL (splitL (splitL (splitR root))))) = true :=
  cover3_step cov600_f_RLLLLL cov600_f_RLLLLR
theorem cov600_f_RLLLR : cover3 600 false 45 (splitR (splitL (splitL (splitL (splitR root))))) = true := by decide +kernel
theorem cov600_f_RLLL : cover3 600 false 46 (splitL (splitL (splitL (splitR root)))) = true :=
  cover3_step cov600_f_RLLLL cov600_f_RLLLR
theorem cov600_f_RLLR : cover3 600 false 46 (splitR (splitL (splitL (splitR root)))) = true := by decide +kernel
theorem cov600_f_RLL : cover3 600 false 47 (splitL (splitL (splitR root))) = true :=
  cover3_step cov600_f_RLLL cov600_f_RLLR
theorem cov600_f_RLR : cover3 600 false 47 (splitR (splitL (splitR root))) = true := by decide +kernel
theorem cov600_f_RL : cover3 600 false 48 (splitL (splitR root)) = true :=
  cover3_step cov600_f_RLL cov600_f_RLR
theorem cov600_f_RRLL : cover3 600 false 46 (splitL (splitL (splitR (splitR root)))) = true := by decide +kernel
theorem cov600_f_RRLR : cover3 600 false 46 (splitR (splitL (splitR (splitR root)))) = true := by decide +kernel
theorem cov600_f_RRL : cover3 600 false 47 (splitL (splitR (splitR root))) = true :=
  cover3_step cov600_f_RRLL cov600_f_RRLR
theorem cov600_f_RRR : cover3 600 false 47 (splitR (splitR (splitR root))) = true := by decide +kernel
theorem cov600_f_RR : cover3 600 false 48 (splitR (splitR root)) = true :=
  cover3_step cov600_f_RRL cov600_f_RRR
theorem cov600_f_R : cover3 600 false 49 (splitR root) = true :=
  cover3_step cov600_f_RL cov600_f_RR
theorem cov600_f_root : cover3 600 false 50 root = true :=
  cover3_step cov600_f_L cov600_f_R

theorem cover3_root_600 : cover3 600 true 50 root = true ∧ cover3 600 false 50 root = true :=
  ⟨cov600_t_root, cov600_f_root⟩

theorem cov570_t_LLLLLLLLLLLLLL : cover3 570 true 36 (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL root)))))))))))))) = true := by decide +kernel
theorem cov570_t_LLLLLLLLLLLLLRLL : cover3 570 true 34 (splitL (splitL (splitR (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL root)))))))))))))))) = true := by decide +kernel
theorem cov570_t_LLLLLLLLLLLLLRLR : cover3 570 true 34 (splitR (splitL (splitR (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL root)))))))))))))))) = true := by decide +kernel
theorem cov570_t_LLLLLLLLLLLLLRL : cover3 570 true 35 (splitL (splitR (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL root))))))))))))))) = true :=
  cover3_step cov570_t_LLLLLLLLLLLLLRLL cov570_t_LLLLLLLLLLLLLRLR
theorem cov570_t_LLLLLLLLLLLLLRR : cover3 570 true 35 (splitR (splitR (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL root))))))))))))))) = true := by decide +kernel
theorem cov570_t_LLLLLLLLLLLLLR : cover3 570 true 36 (splitR (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL root)))))))))))))) = true :=
  cover3_step cov570_t_LLLLLLLLLLLLLRL cov570_t_LLLLLLLLLLLLLRR
theorem cov570_t_LLLLLLLLLLLLL : cover3 570 true 37 (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL root))))))))))))) = true :=
  cover3_step cov570_t_LLLLLLLLLLLLLL cov570_t_LLLLLLLLLLLLLR
theorem cov570_t_LLLLLLLLLLLLRL : cover3 570 true 36 (splitL (splitR (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL root)))))))))))))) = true := by decide +kernel
theorem cov570_t_LLLLLLLLLLLLRR : cover3 570 true 36 (splitR (splitR (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL root)))))))))))))) = true := by decide +kernel
theorem cov570_t_LLLLLLLLLLLLR : cover3 570 true 37 (splitR (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL root))))))))))))) = true :=
  cover3_step cov570_t_LLLLLLLLLLLLRL cov570_t_LLLLLLLLLLLLRR
theorem cov570_t_LLLLLLLLLLLL : cover3 570 true 38 (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL root)))))))))))) = true :=
  cover3_step cov570_t_LLLLLLLLLLLLL cov570_t_LLLLLLLLLLLLR
theorem cov570_t_LLLLLLLLLLLR : cover3 570 true 38 (splitR (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL root)))))))))))) = true := by decide +kernel
theorem cov570_t_LLLLLLLLLLL : cover3 570 true 39 (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL root))))))))))) = true :=
  cover3_step cov570_t_LLLLLLLLLLLL cov570_t_LLLLLLLLLLLR
theorem cov570_t_LLLLLLLLLLR : cover3 570 true 39 (splitR (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL root))))))))))) = true := by decide +kernel
theorem cov570_t_LLLLLLLLLL : cover3 570 true 40 (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL root)))))))))) = true :=
  cover3_step cov570_t_LLLLLLLLLLL cov570_t_LLLLLLLLLLR
theorem cov570_t_LLLLLLLLLRLLLLLLL : cover3 570 true 33 (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL root))))))))))))))))) = true := by decide +kernel
theorem cov570_t_LLLLLLLLLRLLLLLLR : cover3 570 true 33 (splitR (splitL (splitL (splitL (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL root))))))))))))))))) = true := by decide +kernel
theorem cov570_t_LLLLLLLLLRLLLLLL : cover3 570 true 34 (splitL (splitL (splitL (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL root)))))))))))))))) = true :=
  cover3_step cov570_t_LLLLLLLLLRLLLLLLL cov570_t_LLLLLLLLLRLLLLLLR
theorem cov570_t_LLLLLLLLLRLLLLLR : cover3 570 true 34 (splitR (splitL (splitL (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL root)))))))))))))))) = true := by decide +kernel
theorem cov570_t_LLLLLLLLLRLLLLL : cover3 570 true 35 (splitL (splitL (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL root))))))))))))))) = true :=
  cover3_step cov570_t_LLLLLLLLLRLLLLLL cov570_t_LLLLLLLLLRLLLLLR
theorem cov570_t_LLLLLLLLLRLLLLR : cover3 570 true 35 (splitR (splitL (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL root))))))))))))))) = true := by decide +kernel
theorem cov570_t_LLLLLLLLLRLLLL : cover3 570 true 36 (splitL (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL root)))))))))))))) = true :=
  cover3_step cov570_t_LLLLLLLLLRLLLLL cov570_t_LLLLLLLLLRLLLLR
theorem cov570_t_LLLLLLLLLRLLLRLLL : cover3 570 true 33 (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL root))))))))))))))))) = true := by decide +kernel
theorem cov570_t_LLLLLLLLLRLLLRLLR : cover3 570 true 33 (splitR (splitL (splitL (splitR (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL root))))))))))))))))) = true := by decide +kernel
theorem cov570_t_LLLLLLLLLRLLLRLL : cover3 570 true 34 (splitL (splitL (splitR (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL root)))))))))))))))) = true :=
  cover3_step cov570_t_LLLLLLLLLRLLLRLLL cov570_t_LLLLLLLLLRLLLRLLR
theorem cov570_t_LLLLLLLLLRLLLRLR : cover3 570 true 34 (splitR (splitL (splitR (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL root)))))))))))))))) = true := by decide +kernel
theorem cov570_t_LLLLLLLLLRLLLRL : cover3 570 true 35 (splitL (splitR (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL root))))))))))))))) = true :=
  cover3_step cov570_t_LLLLLLLLLRLLLRLL cov570_t_LLLLLLLLLRLLLRLR
theorem cov570_t_LLLLLLLLLRLLLRR : cover3 570 true 35 (splitR (splitR (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL root))))))))))))))) = true := by decide +kernel
theorem cov570_t_LLLLLLLLLRLLLR : cover3 570 true 36 (splitR (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL root)))))))))))))) = true :=
  cover3_step cov570_t_LLLLLLLLLRLLLRL cov570_t_LLLLLLLLLRLLLRR
theorem cov570_t_LLLLLLLLLRLLL : cover3 570 true 37 (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL root))))))))))))) = true :=
  cover3_step cov570_t_LLLLLLLLLRLLLL cov570_t_LLLLLLLLLRLLLR
theorem cov570_t_LLLLLLLLLRLLRLL : cover3 570 true 35 (splitL (splitL (splitR (splitL (splitL (splitR (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL root))))))))))))))) = true := by decide +kernel
theorem cov570_t_LLLLLLLLLRLLRLR : cover3 570 true 35 (splitR (splitL (splitR (splitL (splitL (splitR (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL root))))))))))))))) = true := by decide +kernel
theorem cov570_t_LLLLLLLLLRLLRL : cover3 570 true 36 (splitL (splitR (splitL (splitL (splitR (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL root)))))))))))))) = true :=
  cover3_step cov570_t_LLLLLLLLLRLLRLL cov570_t_LLLLLLLLLRLLRLR
theorem cov570_t_LLLLLLLLLRLLRR : cover3 570 true 36 (splitR (splitR (splitL (splitL (splitR (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL root)))))))))))))) = true := by decide +kernel
theorem cov570_t_LLLLLLLLLRLLR : cover3 570 true 37 (splitR (splitL (splitL (splitR (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL root))))))))))))) = true :=
  cover3_step cov570_t_LLLLLLLLLRLLRL cov570_t_LLLLLLLLLRLLRR
theorem cov570_t_LLLLLLLLLRLL : cover3 570 true 38 (splitL (splitL (splitR (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL root)))))))))))) = true :=
  cover3_step cov570_t_LLLLLLLLLRLLL cov570_t_LLLLLLLLLRLLR
theorem cov570_t_LLLLLLLLLRLR : cover3 570 true 38 (splitR (splitL (splitR (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL root)))))))))))) = true := by decide +kernel
theorem cov570_t_LLLLLLLLLRL : cover3 570 true 39 (splitL (splitR (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL root))))))))))) = true :=
  cover3_step cov570_t_LLLLLLLLLRLL cov570_t_LLLLLLLLLRLR
theorem cov570_t_LLLLLLLLLRRL : cover3 570 true 38 (splitL (splitR (splitR (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL root)))))))))))) = true := by decide +kernel
theorem cov570_t_LLLLLLLLLRRR : cover3 570 true 38 (splitR (splitR (splitR (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL root)))))))))))) = true := by decide +kernel
theorem cov570_t_LLLLLLLLLRR : cover3 570 true 39 (splitR (splitR (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL root))))))))))) = true :=
  cover3_step cov570_t_LLLLLLLLLRRL cov570_t_LLLLLLLLLRRR
theorem cov570_t_LLLLLLLLLR : cover3 570 true 40 (splitR (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL root)))))))))) = true :=
  cover3_step cov570_t_LLLLLLLLLRL cov570_t_LLLLLLLLLRR
theorem cov570_t_LLLLLLLLL : cover3 570 true 41 (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL root))))))))) = true :=
  cover3_step cov570_t_LLLLLLLLLL cov570_t_LLLLLLLLLR
theorem cov570_t_LLLLLLLLRLLLL : cover3 570 true 37 (splitL (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL root))))))))))))) = true := by decide +kernel
theorem cov570_t_LLLLLLLLRLLLR : cover3 570 true 37 (splitR (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL root))))))))))))) = true := by decide +kernel
theorem cov570_t_LLLLLLLLRLLL : cover3 570 true 38 (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL root)))))))))))) = true :=
  cover3_step cov570_t_LLLLLLLLRLLLL cov570_t_LLLLLLLLRLLLR
theorem cov570_t_LLLLLLLLRLLR : cover3 570 true 38 (splitR (splitL (splitL (splitR (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL root)))))))))))) = true := by decide +kernel
theorem cov570_t_LLLLLLLLRLL : cover3 570 true 39 (splitL (splitL (splitR (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL root))))))))))) = true :=
  cover3_step cov570_t_LLLLLLLLRLLL cov570_t_LLLLLLLLRLLR
theorem cov570_t_LLLLLLLLRLR : cover3 570 true 39 (splitR (splitL (splitR (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL root))))))))))) = true := by decide +kernel
theorem cov570_t_LLLLLLLLRL : cover3 570 true 40 (splitL (splitR (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL root)))))))))) = true :=
  cover3_step cov570_t_LLLLLLLLRLL cov570_t_LLLLLLLLRLR
theorem cov570_t_LLLLLLLLRRLLLL : cover3 570 true 36 (splitL (splitL (splitL (splitL (splitR (splitR (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL root)))))))))))))) = true := by decide +kernel
theorem cov570_t_LLLLLLLLRRLLLR : cover3 570 true 36 (splitR (splitL (splitL (splitL (splitR (splitR (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL root)))))))))))))) = true := by decide +kernel
theorem cov570_t_LLLLLLLLRRLLL : cover3 570 true 37 (splitL (splitL (splitL (splitR (splitR (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL root))))))))))))) = true :=
  cover3_step cov570_t_LLLLLLLLRRLLLL cov570_t_LLLLLLLLRRLLLR
theorem cov570_t_LLLLLLLLRRLLR : cover3 570 true 37 (splitR (splitL (splitL (splitR (splitR (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL root))))))))))))) = true := by decide +kernel
theorem cov570_t_LLLLLLLLRRLL : cover3 570 true 38 (splitL (splitL (splitR (splitR (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL root)))))))))))) = true :=
  cover3_step cov570_t_LLLLLLLLRRLLL cov570_t_LLLLLLLLRRLLR
theorem cov570_t_LLLLLLLLRRLR : cover3 570 true 38 (splitR (splitL (splitR (splitR (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL root)))))))))))) = true := by decide +kernel
theorem cov570_t_LLLLLLLLRRL : cover3 570 true 39 (splitL (splitR (splitR (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL root))))))))))) = true :=
  cover3_step cov570_t_LLLLLLLLRRLL cov570_t_LLLLLLLLRRLR
theorem cov570_t_LLLLLLLLRRR : cover3 570 true 39 (splitR (splitR (splitR (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL root))))))))))) = true := by decide +kernel
theorem cov570_t_LLLLLLLLRR : cover3 570 true 40 (splitR (splitR (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL root)))))))))) = true :=
  cover3_step cov570_t_LLLLLLLLRRL cov570_t_LLLLLLLLRRR
theorem cov570_t_LLLLLLLLR : cover3 570 true 41 (splitR (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL root))))))))) = true :=
  cover3_step cov570_t_LLLLLLLLRL cov570_t_LLLLLLLLRR
theorem cov570_t_LLLLLLLL : cover3 570 true 42 (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL root)))))))) = true :=
  cover3_step cov570_t_LLLLLLLLL cov570_t_LLLLLLLLR
theorem cov570_t_LLLLLLLR : cover3 570 true 42 (splitR (splitL (splitL (splitL (splitL (splitL (splitL (splitL root)))))))) = true := by decide +kernel
theorem cov570_t_LLLLLLL : cover3 570 true 43 (splitL (splitL (splitL (splitL (splitL (splitL (splitL root))))))) = true :=
  cover3_step cov570_t_LLLLLLLL cov570_t_LLLLLLLR
theorem cov570_t_LLLLLLRLL : cover3 570 true 41 (splitL (splitL (splitR (splitL (splitL (splitL (splitL (splitL (splitL root))))))))) = true := by decide +kernel
theorem cov570_t_LLLLLLRLR : cover3 570 true 41 (splitR (splitL (splitR (splitL (splitL (splitL (splitL (splitL (splitL root))))))))) = true := by decide +kernel
theorem cov570_t_LLLLLLRL : cover3 570 true 42 (splitL (splitR (splitL (splitL (splitL (splitL (splitL (splitL root)))))))) = true :=
  cover3_step cov570_t_LLLLLLRLL cov570_t_LLLLLLRLR
theorem cov570_t_LLLLLLRR : cover3 570 true 42 (splitR (splitR (splitL (splitL (splitL (splitL (splitL (splitL root)))))))) = true := by decide +kernel
theorem cov570_t_LLLLLLR : cover3 570 true 43 (splitR (splitL (splitL (splitL (splitL (splitL (splitL root))))))) = true :=
  cover3_step cov570_t_LLLLLLRL cov570_t_LLLLLLRR
theorem cov570_t_LLLLLL : cover3 570 true 44 (splitL (splitL (splitL (splitL (splitL (splitL root)))))) = true :=
  cover3_step cov570_t_LLLLLLL cov570_t_LLLLLLR
theorem cov570_t_LLLLLRLLLLLLLLLL : cover3 570 true 34 (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitL (splitL root)))))))))))))))) = true := by decide +kernel
theorem cov570_t_LLLLLRLLLLLLLLLR : cover3 570 true 34 (splitR (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitL (splitL root)))))))))))))))) = true := by decide +kernel
theorem cov570_t_LLLLLRLLLLLLLLL : cover3 570 true 35 (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitL (splitL root))))))))))))))) = true :=
  cover3_step cov570_t_LLLLLRLLLLLLLLLL cov570_t_LLLLLRLLLLLLLLLR
theorem cov570_t_LLLLLRLLLLLLLLR : cover3 570 true 35 (splitR (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitL (splitL root))))))))))))))) = true := by decide +kernel
theorem cov570_t_LLLLLRLLLLLLLL : cover3 570 true 36 (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitL (splitL root)))))))))))))) = true :=
  cover3_step cov570_t_LLLLLRLLLLLLLLL cov570_t_LLLLLRLLLLLLLLR
theorem cov570_t_LLLLLRLLLLLLLRL : cover3 570 true 35 (splitL (splitR (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitL (splitL root))))))))))))))) = true := by decide +kernel
theorem cov570_t_LLLLLRLLLLLLLRR : cover3 570 true 35 (splitR (splitR (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitL (splitL root))))))))))))))) = true := by decide +kernel
theorem cov570_t_LLLLLRLLLLLLLR : cover3 570 true 36 (splitR (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitL (splitL root)))))))))))))) = true :=
  cover3_step cov570_t_LLLLLRLLLLLLLRL cov570_t_LLLLLRLLLLLLLRR
theorem cov570_t_LLLLLRLLLLLLL : cover3 570 true 37 (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitL (splitL root))))))))))))) = true :=
  cover3_step cov570_t_LLLLLRLLLLLLLL cov570_t_LLLLLRLLLLLLLR
theorem cov570_t_LLLLLRLLLLLLRL : cover3 570 true 36 (splitL (splitR (splitL (splitL (splitL (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitL (splitL root)))))))))))))) = true := by decide +kernel
theorem cov570_t_LLLLLRLLLLLLRR : cover3 570 true 36 (splitR (splitR (splitL (splitL (splitL (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitL (splitL root)))))))))))))) = true := by decide +kernel
theorem cov570_t_LLLLLRLLLLLLR : cover3 570 true 37 (splitR (splitL (splitL (splitL (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitL (splitL root))))))))))))) = true :=
  cover3_step cov570_t_LLLLLRLLLLLLRL cov570_t_LLLLLRLLLLLLRR
theorem cov570_t_LLLLLRLLLLLL : cover3 570 true 38 (splitL (splitL (splitL (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitL (splitL root)))))))))))) = true :=
  cover3_step cov570_t_LLLLLRLLLLLLL cov570_t_LLLLLRLLLLLLR
theorem cov570_t_LLLLLRLLLLLR : cover3 570 true 38 (splitR (splitL (splitL (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitL (splitL root)))))))))))) = true := by decide +kernel
theorem cov570_t_LLLLLRLLLLL : cover3 570 true 39 (splitL (splitL (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitL (splitL root))))))))))) = true :=
  cover3_step cov570_t_LLLLLRLLLLLL cov570_t_LLLLLRLLLLLR
theorem cov570_t_LLLLLRLLLLR : cover3 570 true 39 (splitR (splitL (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitL (splitL root))))))))))) = true := by decide +kernel
theorem cov570_t_LLLLLRLLLL : cover3 570 true 40 (splitL (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitL (splitL root)))))))))) = true :=
  cover3_step cov570_t_LLLLLRLLLLL cov570_t_LLLLLRLLLLR
theorem cov570_t_LLLLLRLLLRLLLL : cover3 570 true 36 (splitL (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitL (splitL root)))))))))))))) = true := by decide +kernel
theorem cov570_t_LLLLLRLLLRLLLR : cover3 570 true 36 (splitR (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitL (splitL root)))))))))))))) = true := by decide +kernel
theorem cov570_t_LLLLLRLLLRLLL : cover3 570 true 37 (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitL (splitL root))))))))))))) = true :=
  cover3_step cov570_t_LLLLLRLLLRLLLL cov570_t_LLLLLRLLLRLLLR
theorem cov570_t_LLLLLRLLLRLLR : cover3 570 true 37 (splitR (splitL (splitL (splitR (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitL (splitL root))))))))))))) = true := by decide +kernel
theorem cov570_t_LLLLLRLLLRLL : cover3 570 true 38 (splitL (splitL (splitR (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitL (splitL root)))))))))))) = true :=
  cover3_step cov570_t_LLLLLRLLLRLLL cov570_t_LLLLLRLLLRLLR
theorem cov570_t_LLLLLRLLLRLR : cover3 570 true 38 (splitR (splitL (splitR (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitL (splitL root)))))))))))) = true := by decide +kernel
theorem cov570_t_LLLLLRLLLRL : cover3 570 true 39 (splitL (splitR (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitL (splitL root))))))))))) = true :=
  cover3_step cov570_t_LLLLLRLLLRLL cov570_t_LLLLLRLLLRLR
theorem cov570_t_LLLLLRLLLRR : cover3 570 true 39 (splitR (splitR (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitL (splitL root))))))))))) = true := by decide +kernel
theorem cov570_t_LLLLLRLLLR : cover3 570 true 40 (splitR (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitL (splitL root)))))))))) = true :=
  cover3_step cov570_t_LLLLLRLLLRL cov570_t_LLLLLRLLLRR
theorem cov570_t_LLLLLRLLL : cover3 570 true 41 (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitL (splitL root))))))))) = true :=
  cover3_step cov570_t_LLLLLRLLLL cov570_t_LLLLLRLLLR
theorem cov570_t_LLLLLRLLRLLLL : cover3 570 true 37 (splitL (splitL (splitL (splitL (splitR (splitL (splitL (splitR (splitL (splitL (splitL (splitL (splitL root))))))))))))) = true := by decide +kernel
theorem cov570_t_LLLLLRLLRLLLR : cover3 570 true 37 (splitR (splitL (splitL (splitL (splitR (splitL (splitL (splitR (splitL (splitL (splitL (splitL (splitL root))))))))))))) = true := by decide +kernel
theorem cov570_t_LLLLLRLLRLLL : cover3 570 true 38 (splitL (splitL (splitL (splitR (splitL (splitL (splitR (splitL (splitL (splitL (splitL (splitL root)))))))))))) = true :=
  cover3_step cov570_t_LLLLLRLLRLLLL cov570_t_LLLLLRLLRLLLR
theorem cov570_t_LLLLLRLLRLLR : cover3 570 true 38 (splitR (splitL (splitL (splitR (splitL (splitL (splitR (splitL (splitL (splitL (splitL (splitL root)))))))))))) = true := by decide +kernel
theorem cov570_t_LLLLLRLLRLL : cover3 570 true 39 (splitL (splitL (splitR (splitL (splitL (splitR (splitL (splitL (splitL (splitL (splitL root))))))))))) = true :=
  cover3_step cov570_t_LLLLLRLLRLLL cov570_t_LLLLLRLLRLLR
theorem cov570_t_LLLLLRLLRLR : cover3 570 true 39 (splitR (splitL (splitR (splitL (splitL (splitR (splitL (splitL (splitL (splitL (splitL root))))))))))) = true := by decide +kernel
theorem cov570_t_LLLLLRLLRL : cover3 570 true 40 (splitL (splitR (splitL (splitL (splitR (splitL (splitL (splitL (splitL (splitL root)))))))))) = true :=
  cover3_step cov570_t_LLLLLRLLRLL cov570_t_LLLLLRLLRLR
theorem cov570_t_LLLLLRLLRRL : cover3 570 true 39 (splitL (splitR (splitR (splitL (splitL (splitR (splitL (splitL (splitL (splitL (splitL root))))))))))) = true := by decide +kernel
theorem cov570_t_LLLLLRLLRRR : cover3 570 true 39 (splitR (splitR (splitR (splitL (splitL (splitR (splitL (splitL (splitL (splitL (splitL root))))))))))) = true := by decide +kernel
theorem cov570_t_LLLLLRLLRR : cover3 570 true 40 (splitR (splitR (splitL (splitL (splitR (splitL (splitL (splitL (splitL (splitL root)))))))))) = true :=
  cover3_step cov570_t_LLLLLRLLRRL cov570_t_LLLLLRLLRRR
theorem cov570_t_LLLLLRLLR : cover3 570 true 41 (splitR (splitL (splitL (splitR (splitL (splitL (splitL (splitL (splitL root))))))))) = true :=
  cover3_step cov570_t_LLLLLRLLRL cov570_t_LLLLLRLLRR
theorem cov570_t_LLLLLRLL : cover3 570 true 42 (splitL (splitL (splitR (splitL (splitL (splitL (splitL (splitL root)))))))) = true :=
  cover3_step cov570_t_LLLLLRLLL cov570_t_LLLLLRLLR
theorem cov570_t_LLLLLRLR : cover3 570 true 42 (splitR (splitL (splitR (splitL (splitL (splitL (splitL (splitL root)))))))) = true := by decide +kernel
theorem cov570_t_LLLLLRL : cover3 570 true 43 (splitL (splitR (splitL (splitL (splitL (splitL (splitL root))))))) = true :=
  cover3_step cov570_t_LLLLLRLL cov570_t_LLLLLRLR
theorem cov570_t_LLLLLRRLL : cover3 570 true 41 (splitL (splitL (splitR (splitR (splitL (splitL (splitL (splitL (splitL root))))))))) = true := by decide +kernel
theorem cov570_t_LLLLLRRLR : cover3 570 true 41 (splitR (splitL (splitR (splitR (splitL (splitL (splitL (splitL (splitL root))))))))) = true := by decide +kernel
theorem cov570_t_LLLLLRRL : cover3 570 true 42 (splitL (splitR (splitR (splitL (splitL (splitL (splitL (splitL root)))))))) = true :=
  cover3_step cov570_t_LLLLLRRLL cov570_t_LLLLLRRLR
theorem cov570_t_LLLLLRRR : cover3 570 true 42 (splitR (splitR (splitR (splitL (splitL (splitL (splitL (splitL root)))))))) = true := by decide +kernel
theorem cov570_t_LLLLLRR : cover3 570 true 43 (splitR (splitR (splitL (splitL (splitL (splitL (splitL root))))))) = true :=
  cover3_step cov570_t_LLLLLRRL cov570_t_LLLLLRRR
theorem cov570_t_LLLLLR : cover3 570 true 44 (splitR (splitL (splitL (splitL (splitL (splitL root)))))) = true :=
  cover3_step cov570_t_LLLLLRL cov570_t_LLLLLRR
theorem cov570_t_LLLLL : cover3 570 true 45 (splitL (splitL (splitL (splitL (splitL root))))) = true :=
  cover3_step cov570_t_LLLLLL cov570_t_LLLLLR
theorem cov570_t_LLLLRLLLLLLLL : cover3 570 true 37 (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitL root))))))))))))) = true := by decide +kernel
theorem cov570_t_LLLLRLLLLLLLR : cover3 570 true 37 (splitR (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitL root))))))))))))) = true := by decide +kernel
theorem cov570_t_LLLLRLLLLLLL : cover3 570 true 38 (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitL root)))))))))))) = true :=
  cover3_step cov570_t_LLLLRLLLLLLLL cov570_t_LLLLRLLLLLLLR
theorem cov570_t_LLLLRLLLLLLR : cover3 570 true 38 (splitR (splitL (splitL (splitL (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitL root)))))))))))) = true := by decide +kernel
theorem cov570_t_LLLLRLLLLLL : cover3 570 true 39 (splitL (splitL (splitL (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitL root))))))))))) = true :=
  cover3_step cov570_t_LLLLRLLLLLLL cov570_t_LLLLRLLLLLLR
theorem cov570_t_LLLLRLLLLLR : cover3 570 true 39 (splitR (splitL (splitL (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitL root))))))))))) = true := by decide +kernel
theorem cov570_t_LLLLRLLLLL : cover3 570 true 40 (splitL (splitL (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitL root)))))))))) = true :=
  cover3_step cov570_t_LLLLRLLLLLL cov570_t_LLLLRLLLLLR
theorem cov570_t_LLLLRLLLLRLLL : cover3 570 true 37 (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitL root))))))))))))) = true := by decide +kernel
theorem cov570_t_LLLLRLLLLRLLR : cover3 570 true 37 (splitR (splitL (splitL (splitR (splitL (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitL root))))))))))))) = true := by decide +kernel
theorem cov570_t_LLLLRLLLLRLL : cover3 570 true 38 (splitL (splitL (splitR (splitL (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitL root)))))))))))) = true :=
  cover3_step cov570_t_LLLLRLLLLRLLL cov570_t_LLLLRLLLLRLLR
theorem cov570_t_LLLLRLLLLRLR : cover3 570 true 38 (splitR (splitL (splitR (splitL (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitL root)))))))))))) = true := by decide +kernel
theorem cov570_t_LLLLRLLLLRL : cover3 570 true 39 (splitL (splitR (splitL (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitL root))))))))))) = true :=
  cover3_step cov570_t_LLLLRLLLLRLL cov570_t_LLLLRLLLLRLR
theorem cov570_t_LLLLRLLLLRR : cover3 570 true 39 (splitR (splitR (splitL (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitL root))))))))))) = true := by decide +kernel
theorem cov570_t_LLLLRLLLLR : cover3 570 true 40 (splitR (splitL (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitL root)))))))))) = true :=
  cover3_step cov570_t_LLLLRLLLLRL cov570_t_LLLLRLLLLRR
theorem cov570_t_LLLLRLLLL : cover3 570 true 41 (splitL (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitL root))))))))) = true :=
  cover3_step cov570_t_LLLLRLLLLL cov570_t_LLLLRLLLLR
theorem cov570_t_LLLLRLLLRLLLL : cover3 570 true 37 (splitL (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitL root))))))))))))) = true := by decide +kernel
theorem cov570_t_LLLLRLLLRLLLR : cover3 570 true 37 (splitR (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitL root))))))))))))) = true := by decide +kernel
theorem cov570_t_LLLLRLLLRLLL : cover3 570 true 38 (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitL root)))))))))))) = true :=
  cover3_step cov570_t_LLLLRLLLRLLLL cov570_t_LLLLRLLLRLLLR
theorem cov570_t_LLLLRLLLRLLR : cover3 570 true 38 (splitR (splitL (splitL (splitR (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitL root)))))))))))) = true := by decide +kernel
theorem cov570_t_LLLLRLLLRLL : cover3 570 true 39 (splitL (splitL (splitR (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitL root))))))))))) = true :=
  cover3_step cov570_t_LLLLRLLLRLLL cov570_t_LLLLRLLLRLLR
theorem cov570_t_LLLLRLLLRLR : cover3 570 true 39 (splitR (splitL (splitR (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitL root))))))))))) = true := by decide +kernel
theorem cov570_t_LLLLRLLLRL : cover3 570 true 40 (splitL (splitR (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitL root)))))))))) = true :=
  cover3_step cov570_t_LLLLRLLLRLL cov570_t_LLLLRLLLRLR
theorem cov570_t_LLLLRLLLRRLLL : cover3 570 true 37 (splitL (splitL (splitL (splitR (splitR (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitL root))))))))))))) = true := by decide +kernel
theorem cov570_t_LLLLRLLLRRLLR : cover3 570 true 37 (splitR (splitL (splitL (splitR (splitR (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitL root))))))))))))) = true := by decide +kernel
theorem cov570_t_LLLLRLLLRRLL : cover3 570 true 38 (splitL (splitL (splitR (splitR (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitL root)))))))))))) = true :=
  cover3_step cov570_t_LLLLRLLLRRLLL cov570_t_LLLLRLLLRRLLR
theorem cov570_t_LLLLRLLLRRLR : cover3 570 true 38 (splitR (splitL (splitR (splitR (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitL root)))))))))))) = true := by decide +kernel
theorem cov570_t_LLLLRLLLRRL : cover3 570 true 39 (splitL (splitR (splitR (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitL root))))))))))) = true :=
  cover3_step cov570_t_LLLLRLLLRRLL cov570_t_LLLLRLLLRRLR
theorem cov570_t_LLLLRLLLRRR : cover3 570 true 39 (splitR (splitR (splitR (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitL root))))))))))) = true := by decide +kernel
theorem cov570_t_LLLLRLLLRR : cover3 570 true 40 (splitR (splitR (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitL root)))))))))) = true :=
  cover3_step cov570_t_LLLLRLLLRRL cov570_t_LLLLRLLLRRR
theorem cov570_t_LLLLRLLLR : cover3 570 true 41 (splitR (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitL root))))))))) = true :=
  cover3_step cov570_t_LLLLRLLLRL cov570_t_LLLLRLLLRR
theorem cov570_t_LLLLRLLL : cover3 570 true 42 (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitL root)))))))) = true :=
  cover3_step cov570_t_LLLLRLLLL cov570_t_LLLLRLLLR
theorem cov570_t_LLLLRLLR : cover3 570 true 42 (splitR (splitL (splitL (splitR (splitL (splitL (splitL (splitL root)))))))) = true := by decide +kernel
theorem cov570_t_LLLLRLL : cover3 570 true 43 (splitL (splitL (splitR (splitL (splitL (splitL (splitL root))))))) = true :=
  cover3_step cov570_t_LLLLRLLL cov570_t_LLLLRLLR
theorem cov570_t_LLLLRLRL : cover3 570 true 42 (splitL (splitR (splitL (splitR (splitL (splitL (splitL (splitL root)))))))) = true := by decide +kernel
theorem cov570_t_LLLLRLRR : cover3 570 true 42 (splitR (splitR (splitL (splitR (splitL (splitL (splitL (splitL root)))))))) = true := by decide +kernel
theorem cov570_t_LLLLRLR : cover3 570 true 43 (splitR (splitL (splitR (splitL (splitL (splitL (splitL root))))))) = true :=
  cover3_step cov570_t_LLLLRLRL cov570_t_LLLLRLRR
theorem cov570_t_LLLLRL : cover3 570 true 44 (splitL (splitR (splitL (splitL (splitL (splitL root)))))) = true :=
  cover3_step cov570_t_LLLLRLL cov570_t_LLLLRLR
theorem cov570_t_LLLLRRLLLLL : cover3 570 true 39 (splitL (splitL (splitL (splitL (splitL (splitR (splitR (splitL (splitL (splitL (splitL root))))))))))) = true := by decide +kernel
theorem cov570_t_LLLLRRLLLLR : cover3 570 true 39 (splitR (splitL (splitL (splitL (splitL (splitR (splitR (splitL (splitL (splitL (splitL root))))))))))) = true := by decide +kernel
theorem cov570_t_LLLLRRLLLL : cover3 570 true 40 (splitL (splitL (splitL (splitL (splitR (splitR (splitL (splitL (splitL (splitL root)))))))))) = true :=
  cover3_step cov570_t_LLLLRRLLLLL cov570_t_LLLLRRLLLLR
theorem cov570_t_LLLLRRLLLR : cover3 570 true 40 (splitR (splitL (splitL (splitL (splitR (splitR (splitL (splitL (splitL (splitL root)))))))))) = true := by decide +kernel
theorem cov570_t_LLLLRRLLL : cover3 570 true 41 (splitL (splitL (splitL (splitR (splitR (splitL (splitL (splitL (splitL root))))))))) = true :=
  cover3_step cov570_t_LLLLRRLLLL cov570_t_LLLLRRLLLR
theorem cov570_t_LLLLRRLLRL : cover3 570 true 40 (splitL (splitR (splitL (splitL (splitR (splitR (splitL (splitL (splitL (splitL root)))))))))) = true := by decide +kernel
theorem cov570_t_LLLLRRLLRR : cover3 570 true 40 (splitR (splitR (splitL (splitL (splitR (splitR (splitL (splitL (splitL (splitL root)))))))))) = true := by decide +kernel
theorem cov570_t_LLLLRRLLR : cover3 570 true 41 (splitR (splitL (splitL (splitR (splitR (splitL (splitL (splitL (splitL root))))))))) = true :=
  cover3_step cov570_t_LLLLRRLLRL cov570_t_LLLLRRLLRR
theorem cov570_t_LLLLRRLL : cover3 570 true 42 (splitL (splitL (splitR (splitR (splitL (splitL (splitL (splitL root)))))))) = true :=
  cover3_step cov570_t_LLLLRRLLL cov570_t_LLLLRRLLR
theorem cov570_t_LLLLRRLR : cover3 570 true 42 (splitR (splitL (splitR (splitR (splitL (splitL (splitL (splitL root)))))))) = true := by decide +kernel
theorem cov570_t_LLLLRRL : cover3 570 true 43 (splitL (splitR (splitR (splitL (splitL (splitL (splitL root))))))) = true :=
  cover3_step cov570_t_LLLLRRLL cov570_t_LLLLRRLR
theorem cov570_t_LLLLRRR : cover3 570 true 43 (splitR (splitR (splitR (splitL (splitL (splitL (splitL root))))))) = true := by decide +kernel
theorem cov570_t_LLLLRR : cover3 570 true 44 (splitR (splitR (splitL (splitL (splitL (splitL root)))))) = true :=
  cover3_step cov570_t_LLLLRRL cov570_t_LLLLRRR
theorem cov570_t_LLLLR : cover3 570 true 45 (splitR (splitL (splitL (splitL (splitL root))))) = true :=
  cover3_step cov570_t_LLLLRL cov570_t_LLLLRR
theorem cov570_t_LLLL : cover3 570 true 46 (splitL (splitL (splitL (splitL root)))) = true :=
  cover3_step cov570_t_LLLLL cov570_t_LLLLR
theorem cov570_t_LLLRL : cover3 570 true 45 (splitL (splitR (splitL (splitL (splitL root))))) = true := by decide +kernel
theorem cov570_t_LLLRR : cover3 570 true 45 (splitR (splitR (splitL (splitL (splitL root))))) = true := by decide +kernel
theorem cov570_t_LLLR : cover3 570 true 46 (splitR (splitL (splitL (splitL root)))) = true :=
  cover3_step cov570_t_LLLRL cov570_t_LLLRR
theorem cov570_t_LLL : cover3 570 true 47 (splitL (splitL (splitL root))) = true :=
  cover3_step cov570_t_LLLL cov570_t_LLLR
theorem cov570_t_LLRLLL : cover3 570 true 44 (splitL (splitL (splitL (splitR (splitL (splitL root)))))) = true := by decide +kernel
theorem cov570_t_LLRLLR : cover3 570 true 44 (splitR (splitL (splitL (splitR (splitL (splitL root)))))) = true := by decide +kernel
theorem cov570_t_LLRLL : cover3 570 true 45 (splitL (splitL (splitR (splitL (splitL root))))) = true :=
  cover3_step cov570_t_LLRLLL cov570_t_LLRLLR
theorem cov570_t_LLRLR : cover3 570 true 45 (splitR (splitL (splitR (splitL (splitL root))))) = true := by decide +kernel
theorem cov570_t_LLRL : cover3 570 true 46 (splitL (splitR (splitL (splitL root)))) = true :=
  cover3_step cov570_t_LLRLL cov570_t_LLRLR
theorem cov570_t_LLRR : cover3 570 true 46 (splitR (splitR (splitL (splitL root)))) = true := by decide +kernel
theorem cov570_t_LLR : cover3 570 true 47 (splitR (splitL (splitL root))) = true :=
  cover3_step cov570_t_LLRL cov570_t_LLRR
theorem cov570_t_LL : cover3 570 true 48 (splitL (splitL root)) = true :=
  cover3_step cov570_t_LLL cov570_t_LLR
theorem cov570_t_LRLLLLLLLLLLLL : cover3 570 true 36 (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitR (splitL root)))))))))))))) = true := by decide +kernel
theorem cov570_t_LRLLLLLLLLLLLR : cover3 570 true 36 (splitR (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitR (splitL root)))))))))))))) = true := by decide +kernel
theorem cov570_t_LRLLLLLLLLLLL : cover3 570 true 37 (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitR (splitL root))))))))))))) = true :=
  cover3_step cov570_t_LRLLLLLLLLLLLL cov570_t_LRLLLLLLLLLLLR
theorem cov570_t_LRLLLLLLLLLLR : cover3 570 true 37 (splitR (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitR (splitL root))))))))))))) = true := by decide +kernel
theorem cov570_t_LRLLLLLLLLLL : cover3 570 true 38 (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitR (splitL root)))))))))))) = true :=
  cover3_step cov570_t_LRLLLLLLLLLLL cov570_t_LRLLLLLLLLLLR
theorem cov570_t_LRLLLLLLLLLR : cover3 570 true 38 (splitR (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitR (splitL root)))))))))))) = true := by decide +kernel
theorem cov570_t_LRLLLLLLLLL : cover3 570 true 39 (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitR (splitL root))))))))))) = true :=
  cover3_step cov570_t_LRLLLLLLLLLL cov570_t_LRLLLLLLLLLR
theorem cov570_t_LRLLLLLLLLR : cover3 570 true 39 (splitR (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitR (splitL root))))))))))) = true := by decide +kernel
theorem cov570_t_LRLLLLLLLL : cover3 570 true 40 (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitR (splitL root)))))))))) = true :=
  cover3_step cov570_t_LRLLLLLLLLL cov570_t_LRLLLLLLLLR
theorem cov570_t_LRLLLLLLLRLLLLLLL : cover3 570 true 33 (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitR (splitL root))))))))))))))))) = true := by decide +kernel
theorem cov570_t_LRLLLLLLLRLLLLLLR : cover3 570 true 33 (splitR (splitL (splitL (splitL (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitR (splitL root))))))))))))))))) = true := by decide +kernel
theorem cov570_t_LRLLLLLLLRLLLLLL : cover3 570 true 34 (splitL (splitL (splitL (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitR (splitL root)))))))))))))))) = true :=
  cover3_step cov570_t_LRLLLLLLLRLLLLLLL cov570_t_LRLLLLLLLRLLLLLLR
theorem cov570_t_LRLLLLLLLRLLLLLR : cover3 570 true 34 (splitR (splitL (splitL (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitR (splitL root)))))))))))))))) = true := by decide +kernel
theorem cov570_t_LRLLLLLLLRLLLLL : cover3 570 true 35 (splitL (splitL (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitR (splitL root))))))))))))))) = true :=
  cover3_step cov570_t_LRLLLLLLLRLLLLLL cov570_t_LRLLLLLLLRLLLLLR
theorem cov570_t_LRLLLLLLLRLLLLR : cover3 570 true 35 (splitR (splitL (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitR (splitL root))))))))))))))) = true := by decide +kernel
theorem cov570_t_LRLLLLLLLRLLLL : cover3 570 true 36 (splitL (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitR (splitL root)))))))))))))) = true :=
  cover3_step cov570_t_LRLLLLLLLRLLLLL cov570_t_LRLLLLLLLRLLLLR
theorem cov570_t_LRLLLLLLLRLLLRLLLLLLL : cover3 570 true 29 (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitR (splitL root))))))))))))))))))))) = true := by decide +kernel
theorem cov570_t_LRLLLLLLLRLLLRLLLLLLR : cover3 570 true 29 (splitR (splitL (splitL (splitL (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitR (splitL root))))))))))))))))))))) = true := by decide +kernel
theorem cov570_t_LRLLLLLLLRLLLRLLLLLL : cover3 570 true 30 (splitL (splitL (splitL (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitR (splitL root)))))))))))))))))))) = true :=
  cover3_step cov570_t_LRLLLLLLLRLLLRLLLLLLL cov570_t_LRLLLLLLLRLLLRLLLLLLR
theorem cov570_t_LRLLLLLLLRLLLRLLLLLR : cover3 570 true 30 (splitR (splitL (splitL (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitR (splitL root)))))))))))))))))))) = true := by decide +kernel
theorem cov570_t_LRLLLLLLLRLLLRLLLLL : cover3 570 true 31 (splitL (splitL (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitR (splitL root))))))))))))))))))) = true :=
  cover3_step cov570_t_LRLLLLLLLRLLLRLLLLLL cov570_t_LRLLLLLLLRLLLRLLLLLR
theorem cov570_t_LRLLLLLLLRLLLRLLLLR : cover3 570 true 31 (splitR (splitL (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitR (splitL root))))))))))))))))))) = true := by decide +kernel
theorem cov570_t_LRLLLLLLLRLLLRLLLL : cover3 570 true 32 (splitL (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitR (splitL root)))))))))))))))))) = true :=
  cover3_step cov570_t_LRLLLLLLLRLLLRLLLLL cov570_t_LRLLLLLLLRLLLRLLLLR
theorem cov570_t_LRLLLLLLLRLLLRLLLRLLLLLLLL : cover3 570 true 24 (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitR (splitL root)))))))))))))))))))))))))) = true := by decide +kernel
theorem cov570_t_LRLLLLLLLRLLLRLLLRLLLLLLLR : cover3 570 true 24 (splitR (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitR (splitL root)))))))))))))))))))))))))) = true := by decide +kernel
theorem cov570_t_LRLLLLLLLRLLLRLLLRLLLLLLL : cover3 570 true 25 (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitR (splitL root))))))))))))))))))))))))) = true :=
  cover3_step cov570_t_LRLLLLLLLRLLLRLLLRLLLLLLLL cov570_t_LRLLLLLLLRLLLRLLLRLLLLLLLR
theorem cov570_t_LRLLLLLLLRLLLRLLLRLLLLLLR : cover3 570 true 25 (splitR (splitL (splitL (splitL (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitR (splitL root))))))))))))))))))))))))) = true := by decide +kernel
theorem cov570_t_LRLLLLLLLRLLLRLLLRLLLLLL : cover3 570 true 26 (splitL (splitL (splitL (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitR (splitL root)))))))))))))))))))))))) = true :=
  cover3_step cov570_t_LRLLLLLLLRLLLRLLLRLLLLLLL cov570_t_LRLLLLLLLRLLLRLLLRLLLLLLR
theorem cov570_t_LRLLLLLLLRLLLRLLLRLLLLLR : cover3 570 true 26 (splitR (splitL (splitL (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitR (splitL root)))))))))))))))))))))))) = true := by decide +kernel
theorem cov570_t_LRLLLLLLLRLLLRLLLRLLLLL : cover3 570 true 27 (splitL (splitL (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitR (splitL root))))))))))))))))))))))) = true :=
  cover3_step cov570_t_LRLLLLLLLRLLLRLLLRLLLLLL cov570_t_LRLLLLLLLRLLLRLLLRLLLLLR
theorem cov570_t_LRLLLLLLLRLLLRLLLRLLLLR : cover3 570 true 27 (splitR (splitL (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitR (splitL root))))))))))))))))))))))) = true := by decide +kernel
theorem cov570_t_LRLLLLLLLRLLLRLLLRLLLL : cover3 570 true 28 (splitL (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitR (splitL root)))))))))))))))))))))) = true :=
  cover3_step cov570_t_LRLLLLLLLRLLLRLLLRLLLLL cov570_t_LRLLLLLLLRLLLRLLLRLLLLR
theorem cov570_t_LRLLLLLLLRLLLRLLLRLLLRL : cover3 570 true 27 (splitL (splitR (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitR (splitL root))))))))))))))))))))))) = true := by decide +kernel
theorem cov570_t_LRLLLLLLLRLLLRLLLRLLLRR : cover3 570 true 27 (splitR (splitR (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitR (splitL root))))))))))))))))))))))) = true := by decide +kernel
theorem cov570_t_LRLLLLLLLRLLLRLLLRLLLR : cover3 570 true 28 (splitR (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitR (splitL root)))))))))))))))))))))) = true :=
  cover3_step cov570_t_LRLLLLLLLRLLLRLLLRLLLRL cov570_t_LRLLLLLLLRLLLRLLLRLLLRR
theorem cov570_t_LRLLLLLLLRLLLRLLLRLLL : cover3 570 true 29 (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitR (splitL root))))))))))))))))))))) = true :=
  cover3_step cov570_t_LRLLLLLLLRLLLRLLLRLLLL cov570_t_LRLLLLLLLRLLLRLLLRLLLR
theorem cov570_t_LRLLLLLLLRLLLRLLLRLLR : cover3 570 true 29 (splitR (splitL (splitL (splitR (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitR (splitL root))))))))))))))))))))) = true := by decide +kernel
theorem cov570_t_LRLLLLLLLRLLLRLLLRLL : cover3 570 true 30 (splitL (splitL (splitR (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitR (splitL root)))))))))))))))))))) = true :=
  cover3_step cov570_t_LRLLLLLLLRLLLRLLLRLLL cov570_t_LRLLLLLLLRLLLRLLLRLLR
theorem cov570_t_LRLLLLLLLRLLLRLLLRLR : cover3 570 true 30 (splitR (splitL (splitR (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitR (splitL root)))))))))))))))))))) = true := by decide +kernel
theorem cov570_t_LRLLLLLLLRLLLRLLLRL : cover3 570 true 31 (splitL (splitR (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitR (splitL root))))))))))))))))))) = true :=
  cover3_step cov570_t_LRLLLLLLLRLLLRLLLRLL cov570_t_LRLLLLLLLRLLLRLLLRLR
theorem cov570_t_LRLLLLLLLRLLLRLLLRR : cover3 570 true 31 (splitR (splitR (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitR (splitL root))))))))))))))))))) = true := by decide +kernel
theorem cov570_t_LRLLLLLLLRLLLRLLLR : cover3 570 true 32 (splitR (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitR (splitL root)))))))))))))))))) = true :=
  cover3_step cov570_t_LRLLLLLLLRLLLRLLLRL cov570_t_LRLLLLLLLRLLLRLLLRR
theorem cov570_t_LRLLLLLLLRLLLRLLL : cover3 570 true 33 (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitR (splitL root))))))))))))))))) = true :=
  cover3_step cov570_t_LRLLLLLLLRLLLRLLLL cov570_t_LRLLLLLLLRLLLRLLLR
theorem cov570_t_LRLLLLLLLRLLLRLLR : cover3 570 true 33 (splitR (splitL (splitL (splitR (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitR (splitL root))))))))))))))))) = true := by decide +kernel
theorem cov570_t_LRLLLLLLLRLLLRLL : cover3 570 true 34 (splitL (splitL (splitR (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitR (splitL root)))))))))))))))) = true :=
  cover3_step cov570_t_LRLLLLLLLRLLLRLLL cov570_t_LRLLLLLLLRLLLRLLR
theorem cov570_t_LRLLLLLLLRLLLRLR : cover3 570 true 34 (splitR (splitL (splitR (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitR (splitL root)))))))))))))))) = true := by decide +kernel
theorem cov570_t_LRLLLLLLLRLLLRL : cover3 570 true 35 (splitL (splitR (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitR (splitL root))))))))))))))) = true :=
  cover3_step cov570_t_LRLLLLLLLRLLLRLL cov570_t_LRLLLLLLLRLLLRLR
theorem cov570_t_LRLLLLLLLRLLLRR : cover3 570 true 35 (splitR (splitR (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitR (splitL root))))))))))))))) = true := by decide +kernel
theorem cov570_t_LRLLLLLLLRLLLR : cover3 570 true 36 (splitR (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitR (splitL root)))))))))))))) = true :=
  cover3_step cov570_t_LRLLLLLLLRLLLRL cov570_t_LRLLLLLLLRLLLRR
theorem cov570_t_LRLLLLLLLRLLL : cover3 570 true 37 (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitR (splitL root))))))))))))) = true :=
  cover3_step cov570_t_LRLLLLLLLRLLLL cov570_t_LRLLLLLLLRLLLR
theorem cov570_t_LRLLLLLLLRLLRL : cover3 570 true 36 (splitL (splitR (splitL (splitL (splitR (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitR (splitL root)))))))))))))) = true := by decide +kernel
theorem cov570_t_LRLLLLLLLRLLRR : cover3 570 true 36 (splitR (splitR (splitL (splitL (splitR (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitR (splitL root)))))))))))))) = true := by decide +kernel
theorem cov570_t_LRLLLLLLLRLLR : cover3 570 true 37 (splitR (splitL (splitL (splitR (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitR (splitL root))))))))))))) = true :=
  cover3_step cov570_t_LRLLLLLLLRLLRL cov570_t_LRLLLLLLLRLLRR
theorem cov570_t_LRLLLLLLLRLL : cover3 570 true 38 (splitL (splitL (splitR (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitR (splitL root)))))))))))) = true :=
  cover3_step cov570_t_LRLLLLLLLRLLL cov570_t_LRLLLLLLLRLLR
theorem cov570_t_LRLLLLLLLRLR : cover3 570 true 38 (splitR (splitL (splitR (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitR (splitL root)))))))))))) = true := by decide +kernel
theorem cov570_t_LRLLLLLLLRL : cover3 570 true 39 (splitL (splitR (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitR (splitL root))))))))))) = true :=
  cover3_step cov570_t_LRLLLLLLLRLL cov570_t_LRLLLLLLLRLR
theorem cov570_t_LRLLLLLLLRR : cover3 570 true 39 (splitR (splitR (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitR (splitL root))))))))))) = true := by decide +kernel
theorem cov570_t_LRLLLLLLLR : cover3 570 true 40 (splitR (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitR (splitL root)))))))))) = true :=
  cover3_step cov570_t_LRLLLLLLLRL cov570_t_LRLLLLLLLRR
theorem cov570_t_LRLLLLLLL : cover3 570 true 41 (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitR (splitL root))))))))) = true :=
  cover3_step cov570_t_LRLLLLLLLL cov570_t_LRLLLLLLLR
theorem cov570_t_LRLLLLLLRL : cover3 570 true 40 (splitL (splitR (splitL (splitL (splitL (splitL (splitL (splitL (splitR (splitL root)))))))))) = true := by decide +kernel
theorem cov570_t_LRLLLLLLRR : cover3 570 true 40 (splitR (splitR (splitL (splitL (splitL (splitL (splitL (splitL (splitR (splitL root)))))))))) = true := by decide +kernel
theorem cov570_t_LRLLLLLLR : cover3 570 true 41 (splitR (splitL (splitL (splitL (splitL (splitL (splitL (splitR (splitL root))))))))) = true :=
  cover3_step cov570_t_LRLLLLLLRL cov570_t_LRLLLLLLRR
theorem cov570_t_LRLLLLLL : cover3 570 true 42 (splitL (splitL (splitL (splitL (splitL (splitL (splitR (splitL root)))))))) = true :=
  cover3_step cov570_t_LRLLLLLLL cov570_t_LRLLLLLLR
theorem cov570_t_LRLLLLLR : cover3 570 true 42 (splitR (splitL (splitL (splitL (splitL (splitL (splitR (splitL root)))))))) = true := by decide +kernel
theorem cov570_t_LRLLLLL : cover3 570 true 43 (splitL (splitL (splitL (splitL (splitL (splitR (splitL root))))))) = true :=
  cover3_step cov570_t_LRLLLLLL cov570_t_LRLLLLLR
theorem cov570_t_LRLLLLRLL : cover3 570 true 41 (splitL (splitL (splitR (splitL (splitL (splitL (splitL (splitR (splitL root))))))))) = true := by decide +kernel
theorem cov570_t_LRLLLLRLR : cover3 570 true 41 (splitR (splitL (splitR (splitL (splitL (splitL (splitL (splitR (splitL root))))))))) = true := by decide +kernel
theorem cov570_t_LRLLLLRL : cover3 570 true 42 (splitL (splitR (splitL (splitL (splitL (splitL (splitR (splitL root)))))))) = true :=
  cover3_step cov570_t_LRLLLLRLL cov570_t_LRLLLLRLR
theorem cov570_t_LRLLLLRR : cover3 570 true 42 (splitR (splitR (splitL (splitL (splitL (splitL (splitR (splitL root)))))))) = true := by decide +kernel
theorem cov570_t_LRLLLLR : cover3 570 true 43 (splitR (splitL (splitL (splitL (splitL (splitR (splitL root))))))) = true :=
  cover3_step cov570_t_LRLLLLRL cov570_t_LRLLLLRR
theorem cov570_t_LRLLLL : cover3 570 true 44 (splitL (splitL (splitL (splitL (splitR (splitL root)))))) = true :=
  cover3_step cov570_t_LRLLLLL cov570_t_LRLLLLR
theorem cov570_t_LRLLLRLLLLLLLLLLLL : cover3 570 true 32 (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitR (splitL root)))))))))))))))))) = true := by decide +kernel
theorem cov570_t_LRLLLRLLLLLLLLLLLR : cover3 570 true 32 (splitR (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitR (splitL root)))))))))))))))))) = true := by decide +kernel
theorem cov570_t_LRLLLRLLLLLLLLLLL : cover3 570 true 33 (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitR (splitL root))))))))))))))))) = true :=
  cover3_step cov570_t_LRLLLRLLLLLLLLLLLL cov570_t_LRLLLRLLLLLLLLLLLR
theorem cov570_t_LRLLLRLLLLLLLLLLR : cover3 570 true 33 (splitR (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitR (splitL root))))))))))))))))) = true := by decide +kernel
theorem cov570_t_LRLLLRLLLLLLLLLL : cover3 570 true 34 (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitR (splitL root)))))))))))))))) = true :=
  cover3_step cov570_t_LRLLLRLLLLLLLLLLL cov570_t_LRLLLRLLLLLLLLLLR
theorem cov570_t_LRLLLRLLLLLLLLLR : cover3 570 true 34 (splitR (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitR (splitL root)))))))))))))))) = true := by decide +kernel
theorem cov570_t_LRLLLRLLLLLLLLL : cover3 570 true 35 (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitR (splitL root))))))))))))))) = true :=
  cover3_step cov570_t_LRLLLRLLLLLLLLLL cov570_t_LRLLLRLLLLLLLLLR
theorem cov570_t_LRLLLRLLLLLLLLRLL : cover3 570 true 33 (splitL (splitL (splitR (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitR (splitL root))))))))))))))))) = true := by decide +kernel
theorem cov570_t_LRLLLRLLLLLLLLRLR : cover3 570 true 33 (splitR (splitL (splitR (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitR (splitL root))))))))))))))))) = true := by decide +kernel
theorem cov570_t_LRLLLRLLLLLLLLRL : cover3 570 true 34 (splitL (splitR (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitR (splitL root)))))))))))))))) = true :=
  cover3_step cov570_t_LRLLLRLLLLLLLLRLL cov570_t_LRLLLRLLLLLLLLRLR
theorem cov570_t_LRLLLRLLLLLLLLRR : cover3 570 true 34 (splitR (splitR (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitR (splitL root)))))))))))))))) = true := by decide +kernel
theorem cov570_t_LRLLLRLLLLLLLLR : cover3 570 true 35 (splitR (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitR (splitL root))))))))))))))) = true :=
  cover3_step cov570_t_LRLLLRLLLLLLLLRL cov570_t_LRLLLRLLLLLLLLRR
theorem cov570_t_LRLLLRLLLLLLLL : cover3 570 true 36 (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitR (splitL root)))))))))))))) = true :=
  cover3_step cov570_t_LRLLLRLLLLLLLLL cov570_t_LRLLLRLLLLLLLLR
theorem cov570_t_LRLLLRLLLLLLLR : cover3 570 true 36 (splitR (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitR (splitL root)))))))))))))) = true := by decide +kernel
theorem cov570_t_LRLLLRLLLLLLL : cover3 570 true 37 (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitR (splitL root))))))))))))) = true :=
  cover3_step cov570_t_LRLLLRLLLLLLLL cov570_t_LRLLLRLLLLLLLR
theorem cov570_t_LRLLLRLLLLLLRLL : cover3 570 true 35 (splitL (splitL (splitR (splitL (splitL (splitL (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitR (splitL root))))))))))))))) = true := by decide +kernel
theorem cov570_t_LRLLLRLLLLLLRLR : cover3 570 true 35 (splitR (splitL (splitR (splitL (splitL (splitL (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitR (splitL root))))))))))))))) = true := by decide +kernel
theorem cov570_t_LRLLLRLLLLLLRL : cover3 570 true 36 (splitL (splitR (splitL (splitL (splitL (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitR (splitL root)))))))))))))) = true :=
  cover3_step cov570_t_LRLLLRLLLLLLRLL cov570_t_LRLLLRLLLLLLRLR
theorem cov570_t_LRLLLRLLLLLLRR : cover3 570 true 36 (splitR (splitR (splitL (splitL (splitL (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitR (splitL root)))))))))))))) = true := by decide +kernel
theorem cov570_t_LRLLLRLLLLLLR : cover3 570 true 37 (splitR (splitL (splitL (splitL (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitR (splitL root))))))))))))) = true :=
  cover3_step cov570_t_LRLLLRLLLLLLRL cov570_t_LRLLLRLLLLLLRR
theorem cov570_t_LRLLLRLLLLLL : cover3 570 true 38 (splitL (splitL (splitL (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitR (splitL root)))))))))))) = true :=
  cover3_step cov570_t_LRLLLRLLLLLLL cov570_t_LRLLLRLLLLLLR
theorem cov570_t_LRLLLRLLLLLR : cover3 570 true 38 (splitR (splitL (splitL (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitR (splitL root)))))))))))) = true := by decide +kernel
theorem cov570_t_LRLLLRLLLLL : cover3 570 true 39 (splitL (splitL (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitR (splitL root))))))))))) = true :=
  cover3_step cov570_t_LRLLLRLLLLLL cov570_t_LRLLLRLLLLLR
theorem cov570_t_LRLLLRLLLLRLL : cover3 570 true 37 (splitL (splitL (splitR (splitL (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitR (splitL root))))))))))))) = true := by decide +kernel
theorem cov570_t_LRLLLRLLLLRLR : cover3 570 true 37 (splitR (splitL (splitR (splitL (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitR (splitL root))))))))))))) = true := by decide +kernel
theorem cov570_t_LRLLLRLLLLRL : cover3 570 true 38 (splitL (splitR (splitL (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitR (splitL root)))))))))))) = true :=
  cover3_step cov570_t_LRLLLRLLLLRLL cov570_t_LRLLLRLLLLRLR
theorem cov570_t_LRLLLRLLLLRR : cover3 570 true 38 (splitR (splitR (splitL (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitR (splitL root)))))))))))) = true := by decide +kernel
theorem cov570_t_LRLLLRLLLLR : cover3 570 true 39 (splitR (splitL (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitR (splitL root))))))))))) = true :=
  cover3_step cov570_t_LRLLLRLLLLRL cov570_t_LRLLLRLLLLRR
theorem cov570_t_LRLLLRLLLL : cover3 570 true 40 (splitL (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitR (splitL root)))))))))) = true :=
  cover3_step cov570_t_LRLLLRLLLLL cov570_t_LRLLLRLLLLR
theorem cov570_t_LRLLLRLLLR : cover3 570 true 40 (splitR (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitR (splitL root)))))))))) = true := by decide +kernel
theorem cov570_t_LRLLLRLLL : cover3 570 true 41 (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitR (splitL root))))))))) = true :=
  cover3_step cov570_t_LRLLLRLLLL cov570_t_LRLLLRLLLR
theorem cov570_t_LRLLLRLLRLL : cover3 570 true 39 (splitL (splitL (splitR (splitL (splitL (splitR (splitL (splitL (splitL (splitR (splitL root))))))))))) = true := by decide +kernel
theorem cov570_t_LRLLLRLLRLR : cover3 570 true 39 (splitR (splitL (splitR (splitL (splitL (splitR (splitL (splitL (splitL (splitR (splitL root))))))))))) = true := by decide +kernel
theorem cov570_t_LRLLLRLLRL : cover3 570 true 40 (splitL (splitR (splitL (splitL (splitR (splitL (splitL (splitL (splitR (splitL root)))))))))) = true :=
  cover3_step cov570_t_LRLLLRLLRLL cov570_t_LRLLLRLLRLR
theorem cov570_t_LRLLLRLLRR : cover3 570 true 40 (splitR (splitR (splitL (splitL (splitR (splitL (splitL (splitL (splitR (splitL root)))))))))) = true := by decide +kernel
theorem cov570_t_LRLLLRLLR : cover3 570 true 41 (splitR (splitL (splitL (splitR (splitL (splitL (splitL (splitR (splitL root))))))))) = true :=
  cover3_step cov570_t_LRLLLRLLRL cov570_t_LRLLLRLLRR
theorem cov570_t_LRLLLRLL : cover3 570 true 42 (splitL (splitL (splitR (splitL (splitL (splitL (splitR (splitL root)))))))) = true :=
  cover3_step cov570_t_LRLLLRLLL cov570_t_LRLLLRLLR
theorem cov570_t_LRLLLRLR : cover3 570 true 42 (splitR (splitL (splitR (splitL (splitL (splitL (splitR (splitL root)))))))) = true := by decide +kernel
theorem cov570_t_LRLLLRL : cover3 570 true 43 (splitL (splitR (splitL (splitL (splitL (splitR (splitL root))))))) = true :=
  cover3_step cov570_t_LRLLLRLL cov570_t_LRLLLRLR
theorem cov570_t_LRLLLRRLL : cover3 570 true 41 (splitL (splitL (splitR (splitR (splitL (splitL (splitL (splitR (splitL root))))))))) = true := by decide +kernel
theorem cov570_t_LRLLLRRLR : cover3 570 true 41 (splitR (splitL (splitR (splitR (splitL (splitL (splitL (splitR (splitL root))))))))) = true := by decide +kernel
theorem cov570_t_LRLLLRRL : cover3 570 true 42 (splitL (splitR (splitR (splitL (splitL (splitL (splitR (splitL root)))))))) = true :=
  cover3_step cov570_t_LRLLLRRLL cov570_t_LRLLLRRLR
theorem cov570_t_LRLLLRRR : cover3 570 true 42 (splitR (splitR (splitR (splitL (splitL (splitL (splitR (splitL root)))))))) = true := by decide +kernel
theorem cov570_t_LRLLLRR : cover3 570 true 43 (splitR (splitR (splitL (splitL (splitL (splitR (splitL root))))))) = true :=
  cover3_step cov570_t_LRLLLRRL cov570_t_LRLLLRRR
theorem cov570_t_LRLLLR : cover3 570 true 44 (splitR (splitL (splitL (splitL (splitR (splitL root)))))) = true :=
  cover3_step cov570_t_LRLLLRL cov570_t_LRLLLRR
theorem cov570_t_LRLLL : cover3 570 true 45 (splitL (splitL (splitL (splitR (splitL root))))) = true :=
  cover3_step cov570_t_LRLLLL cov570_t_LRLLLR
theorem cov570_t_LRLLRLLLL : cover3 570 true 41 (splitL (splitL (splitL (splitL (splitR (splitL (splitL (splitR (splitL root))))))))) = true := by decide +kernel
theorem cov570_t_LRLLRLLLR : cover3 570 true 41 (splitR (splitL (splitL (splitL (splitR (splitL (splitL (splitR (splitL root))))))))) = true := by decide +kernel
theorem cov570_t_LRLLRLLL : cover3 570 true 42 (splitL (splitL (splitL (splitR (splitL (splitL (splitR (splitL root)))))))) = true :=
  cover3_step cov570_t_LRLLRLLLL cov570_t_LRLLRLLLR
theorem cov570_t_LRLLRLLR : cover3 570 true 42 (splitR (splitL (splitL (splitR (splitL (splitL (splitR (splitL root)))))))) = true := by decide +kernel
theorem cov570_t_LRLLRLL : cover3 570 true 43 (splitL (splitL (splitR (splitL (splitL (splitR (splitL root))))))) = true :=
  cover3_step cov570_t_LRLLRLLL cov570_t_LRLLRLLR
theorem cov570_t_LRLLRLR : cover3 570 true 43 (splitR (splitL (splitR (splitL (splitL (splitR (splitL root))))))) = true := by decide +kernel
theorem cov570_t_LRLLRL : cover3 570 true 44 (splitL (splitR (splitL (splitL (splitR (splitL root)))))) = true :=
  cover3_step cov570_t_LRLLRLL cov570_t_LRLLRLR
theorem cov570_t_LRLLRRLLL : cover3 570 true 41 (splitL (splitL (splitL (splitR (splitR (splitL (splitL (splitR (splitL root))))))))) = true := by decide +kernel
theorem cov570_t_LRLLRRLLR : cover3 570 true 41 (splitR (splitL (splitL (splitR (splitR (splitL (splitL (splitR (splitL root))))))))) = true := by decide +kernel
theorem cov570_t_LRLLRRLL : cover3 570 true 42 (splitL (splitL (splitR (splitR (splitL (splitL (splitR (splitL root)))))))) = true :=
  cover3_step cov570_t_LRLLRRLLL cov570_t_LRLLRRLLR
theorem cov570_t_LRLLRRLR : cover3 570 true 42 (splitR (splitL (splitR (splitR (splitL (splitL (splitR (splitL root)))))))) = true := by decide +kernel
theorem cov570_t_LRLLRRL : cover3 570 true 43 (splitL (splitR (splitR (splitL (splitL (splitR (splitL root))))))) = true :=
  cover3_step cov570_t_LRLLRRLL cov570_t_LRLLRRLR
theorem cov570_t_LRLLRRR : cover3 570 true 43 (splitR (splitR (splitR (splitL (splitL (splitR (splitL root))))))) = true := by decide +kernel
theorem cov570_t_LRLLRR : cover3 570 true 44 (splitR (splitR (splitL (splitL (splitR (splitL root)))))) = true :=
  cover3_step cov570_t_LRLLRRL cov570_t_LRLLRRR
theorem cov570_t_LRLLR : cover3 570 true 45 (splitR (splitL (splitL (splitR (splitL root))))) = true :=
  cover3_step cov570_t_LRLLRL cov570_t_LRLLRR
theorem cov570_t_LRLL : cover3 570 true 46 (splitL (splitL (splitR (splitL root)))) = true :=
  cover3_step cov570_t_LRLLL cov570_t_LRLLR
theorem cov570_t_LRLR : cover3 570 true 46 (splitR (splitL (splitR (splitL root)))) = true := by decide +kernel
theorem cov570_t_LRL : cover3 570 true 47 (splitL (splitR (splitL root))) = true :=
  cover3_step cov570_t_LRLL cov570_t_LRLR
theorem cov570_t_LRRLLL : cover3 570 true 44 (splitL (splitL (splitL (splitR (splitR (splitL root)))))) = true := by decide +kernel
theorem cov570_t_LRRLLR : cover3 570 true 44 (splitR (splitL (splitL (splitR (splitR (splitL root)))))) = true := by decide +kernel
theorem cov570_t_LRRLL : cover3 570 true 45 (splitL (splitL (splitR (splitR (splitL root))))) = true :=
  cover3_step cov570_t_LRRLLL cov570_t_LRRLLR
theorem cov570_t_LRRLR : cover3 570 true 45 (splitR (splitL (splitR (splitR (splitL root))))) = true := by decide +kernel
theorem cov570_t_LRRL : cover3 570 true 46 (splitL (splitR (splitR (splitL root)))) = true :=
  cover3_step cov570_t_LRRLL cov570_t_LRRLR
theorem cov570_t_LRRR : cover3 570 true 46 (splitR (splitR (splitR (splitL root)))) = true := by decide +kernel
theorem cov570_t_LRR : cover3 570 true 47 (splitR (splitR (splitL root))) = true :=
  cover3_step cov570_t_LRRL cov570_t_LRRR
theorem cov570_t_LR : cover3 570 true 48 (splitR (splitL root)) = true :=
  cover3_step cov570_t_LRL cov570_t_LRR
theorem cov570_t_L : cover3 570 true 49 (splitL root) = true :=
  cover3_step cov570_t_LL cov570_t_LR
theorem cov570_t_RLLLLLLLLLLL : cover3 570 true 38 (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitR root)))))))))))) = true := by decide +kernel
theorem cov570_t_RLLLLLLLLLLR : cover3 570 true 38 (splitR (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitR root)))))))))))) = true := by decide +kernel
theorem cov570_t_RLLLLLLLLLL : cover3 570 true 39 (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitR root))))))))))) = true :=
  cover3_step cov570_t_RLLLLLLLLLLL cov570_t_RLLLLLLLLLLR
theorem cov570_t_RLLLLLLLLLR : cover3 570 true 39 (splitR (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitR root))))))))))) = true := by decide +kernel
theorem cov570_t_RLLLLLLLLL : cover3 570 true 40 (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitR root)))))))))) = true :=
  cover3_step cov570_t_RLLLLLLLLLL cov570_t_RLLLLLLLLLR
theorem cov570_t_RLLLLLLLLRLLL : cover3 570 true 37 (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitR root))))))))))))) = true := by decide +kernel
theorem cov570_t_RLLLLLLLLRLLR : cover3 570 true 37 (splitR (splitL (splitL (splitR (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitR root))))))))))))) = true := by decide +kernel
theorem cov570_t_RLLLLLLLLRLL : cover3 570 true 38 (splitL (splitL (splitR (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitR root)))))))))))) = true :=
  cover3_step cov570_t_RLLLLLLLLRLLL cov570_t_RLLLLLLLLRLLR
theorem cov570_t_RLLLLLLLLRLR : cover3 570 true 38 (splitR (splitL (splitR (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitR root)))))))))))) = true := by decide +kernel
theorem cov570_t_RLLLLLLLLRL : cover3 570 true 39 (splitL (splitR (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitR root))))))))))) = true :=
  cover3_step cov570_t_RLLLLLLLLRLL cov570_t_RLLLLLLLLRLR
theorem cov570_t_RLLLLLLLLRR : cover3 570 true 39 (splitR (splitR (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitR root))))))))))) = true := by decide +kernel
theorem cov570_t_RLLLLLLLLR : cover3 570 true 40 (splitR (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitR root)))))))))) = true :=
  cover3_step cov570_t_RLLLLLLLLRL cov570_t_RLLLLLLLLRR
theorem cov570_t_RLLLLLLLL : cover3 570 true 41 (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitR root))))))))) = true :=
  cover3_step cov570_t_RLLLLLLLLL cov570_t_RLLLLLLLLR
theorem cov570_t_RLLLLLLLRLL : cover3 570 true 39 (splitL (splitL (splitR (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitR root))))))))))) = true := by decide +kernel
theorem cov570_t_RLLLLLLLRLR : cover3 570 true 39 (splitR (splitL (splitR (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitR root))))))))))) = true := by decide +kernel
theorem cov570_t_RLLLLLLLRL : cover3 570 true 40 (splitL (splitR (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitR root)))))))))) = true :=
  cover3_step cov570_t_RLLLLLLLRLL cov570_t_RLLLLLLLRLR
theorem cov570_t_RLLLLLLLRRLL : cover3 570 true 38 (splitL (splitL (splitR (splitR (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitR root)))))))))))) = true := by decide +kernel
theorem cov570_t_RLLLLLLLRRLR : cover3 570 true 38 (splitR (splitL (splitR (splitR (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitR root)))))))))))) = true := by decide +kernel
theorem cov570_t_RLLLLLLLRRL : cover3 570 true 39 (splitL (splitR (splitR (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitR root))))))))))) = true :=
  cover3_step cov570_t_RLLLLLLLRRLL cov570_t_RLLLLLLLRRLR
theorem cov570_t_RLLLLLLLRRR : cover3 570 true 39 (splitR (splitR (splitR (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitR root))))))))))) = true := by decide +kernel
theorem cov570_t_RLLLLLLLRR : cover3 570 true 40 (splitR (splitR (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitR root)))))))))) = true :=
  cover3_step cov570_t_RLLLLLLLRRL cov570_t_RLLLLLLLRRR
theorem cov570_t_RLLLLLLLR : cover3 570 true 41 (splitR (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitR root))))))))) = true :=
  cover3_step cov570_t_RLLLLLLLRL cov570_t_RLLLLLLLRR
theorem cov570_t_RLLLLLLL : cover3 570 true 42 (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitR root)))))))) = true :=
  cover3_step cov570_t_RLLLLLLLL cov570_t_RLLLLLLLR
theorem cov570_t_RLLLLLLR : cover3 570 true 42 (splitR (splitL (splitL (splitL (splitL (splitL (splitL (splitR root)))))))) = true := by decide +kernel
theorem cov570_t_RLLLLLL : cover3 570 true 43 (splitL (splitL (splitL (splitL (splitL (splitL (splitR root))))))) = true :=
  cover3_step cov570_t_RLLLLLLL cov570_t_RLLLLLLR
theorem cov570_t_RLLLLLR : cover3 570 true 43 (splitR (splitL (splitL (splitL (splitL (splitL (splitR root))))))) = true := by decide +kernel
theorem cov570_t_RLLLLL : cover3 570 true 44 (splitL (splitL (splitL (splitL (splitL (splitR root)))))) = true :=
  cover3_step cov570_t_RLLLLLL cov570_t_RLLLLLR
theorem cov570_t_RLLLLRLLL : cover3 570 true 41 (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitL (splitR root))))))))) = true := by decide +kernel
theorem cov570_t_RLLLLRLLR : cover3 570 true 41 (splitR (splitL (splitL (splitR (splitL (splitL (splitL (splitL (splitR root))))))))) = true := by decide +kernel
theorem cov570_t_RLLLLRLL : cover3 570 true 42 (splitL (splitL (splitR (splitL (splitL (splitL (splitL (splitR root)))))))) = true :=
  cover3_step cov570_t_RLLLLRLLL cov570_t_RLLLLRLLR
theorem cov570_t_RLLLLRLR : cover3 570 true 42 (splitR (splitL (splitR (splitL (splitL (splitL (splitL (splitR root)))))))) = true := by decide +kernel
theorem cov570_t_RLLLLRL : cover3 570 true 43 (splitL (splitR (splitL (splitL (splitL (splitL (splitR root))))))) = true :=
  cover3_step cov570_t_RLLLLRLL cov570_t_RLLLLRLR
theorem cov570_t_RLLLLRR : cover3 570 true 43 (splitR (splitR (splitL (splitL (splitL (splitL (splitR root))))))) = true := by decide +kernel
theorem cov570_t_RLLLLR : cover3 570 true 44 (splitR (splitL (splitL (splitL (splitL (splitR root)))))) = true :=
  cover3_step cov570_t_RLLLLRL cov570_t_RLLLLRR
theorem cov570_t_RLLLL : cover3 570 true 45 (splitL (splitL (splitL (splitL (splitR root))))) = true :=
  cover3_step cov570_t_RLLLLL cov570_t_RLLLLR
theorem cov570_t_RLLLRLLLLLL : cover3 570 true 39 (splitL (splitL (splitL (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitR root))))))))))) = true := by decide +kernel
theorem cov570_t_RLLLRLLLLLR : cover3 570 true 39 (splitR (splitL (splitL (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitR root))))))))))) = true := by decide +kernel
theorem cov570_t_RLLLRLLLLL : cover3 570 true 40 (splitL (splitL (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitR root)))))))))) = true :=
  cover3_step cov570_t_RLLLRLLLLLL cov570_t_RLLLRLLLLLR
theorem cov570_t_RLLLRLLLLRLL : cover3 570 true 38 (splitL (splitL (splitR (splitL (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitR root)))))))))))) = true := by decide +kernel
theorem cov570_t_RLLLRLLLLRLR : cover3 570 true 38 (splitR (splitL (splitR (splitL (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitR root)))))))))))) = true := by decide +kernel
theorem cov570_t_RLLLRLLLLRL : cover3 570 true 39 (splitL (splitR (splitL (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitR root))))))))))) = true :=
  cover3_step cov570_t_RLLLRLLLLRLL cov570_t_RLLLRLLLLRLR
theorem cov570_t_RLLLRLLLLRR : cover3 570 true 39 (splitR (splitR (splitL (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitR root))))))))))) = true := by decide +kernel
theorem cov570_t_RLLLRLLLLR : cover3 570 true 40 (splitR (splitL (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitR root)))))))))) = true :=
  cover3_step cov570_t_RLLLRLLLLRL cov570_t_RLLLRLLLLRR
theorem cov570_t_RLLLRLLLL : cover3 570 true 41 (splitL (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitR root))))))))) = true :=
  cover3_step cov570_t_RLLLRLLLLL cov570_t_RLLLRLLLLR
theorem cov570_t_RLLLRLLLRLL : cover3 570 true 39 (splitL (splitL (splitR (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitR root))))))))))) = true := by decide +kernel
theorem cov570_t_RLLLRLLLRLR : cover3 570 true 39 (splitR (splitL (splitR (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitR root))))))))))) = true := by decide +kernel
theorem cov570_t_RLLLRLLLRL : cover3 570 true 40 (splitL (splitR (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitR root)))))))))) = true :=
  cover3_step cov570_t_RLLLRLLLRLL cov570_t_RLLLRLLLRLR
theorem cov570_t_RLLLRLLLRRLL : cover3 570 true 38 (splitL (splitL (splitR (splitR (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitR root)))))))))))) = true := by decide +kernel
theorem cov570_t_RLLLRLLLRRLR : cover3 570 true 38 (splitR (splitL (splitR (splitR (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitR root)))))))))))) = true := by decide +kernel
theorem cov570_t_RLLLRLLLRRL : cover3 570 true 39 (splitL (splitR (splitR (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitR root))))))))))) = true :=
  cover3_step cov570_t_RLLLRLLLRRLL cov570_t_RLLLRLLLRRLR
theorem cov570_t_RLLLRLLLRRR : cover3 570 true 39 (splitR (splitR (splitR (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitR root))))))))))) = true := by decide +kernel
theorem cov570_t_RLLLRLLLRR : cover3 570 true 40 (splitR (splitR (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitR root)))))))))) = true :=
  cover3_step cov570_t_RLLLRLLLRRL cov570_t_RLLLRLLLRRR
theorem cov570_t_RLLLRLLLR : cover3 570 true 41 (splitR (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitR root))))))))) = true :=
  cover3_step cov570_t_RLLLRLLLRL cov570_t_RLLLRLLLRR
theorem cov570_t_RLLLRLLL : cover3 570 true 42 (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitR root)))))))) = true :=
  cover3_step cov570_t_RLLLRLLLL cov570_t_RLLLRLLLR
theorem cov570_t_RLLLRLLR : cover3 570 true 42 (splitR (splitL (splitL (splitR (splitL (splitL (splitL (splitR root)))))))) = true := by decide +kernel
theorem cov570_t_RLLLRLL : cover3 570 true 43 (splitL (splitL (splitR (splitL (splitL (splitL (splitR root))))))) = true :=
  cover3_step cov570_t_RLLLRLLL cov570_t_RLLLRLLR
theorem cov570_t_RLLLRLR : cover3 570 true 43 (splitR (splitL (splitR (splitL (splitL (splitL (splitR root))))))) = true := by decide +kernel
theorem cov570_t_RLLLRL : cover3 570 true 44 (splitL (splitR (splitL (splitL (splitL (splitR root)))))) = true :=
  cover3_step cov570_t_RLLLRLL cov570_t_RLLLRLR
theorem cov570_t_RLLLRRLLL : cover3 570 true 41 (splitL (splitL (splitL (splitR (splitR (splitL (splitL (splitL (splitR root))))))))) = true := by decide +kernel
theorem cov570_t_RLLLRRLLR : cover3 570 true 41 (splitR (splitL (splitL (splitR (splitR (splitL (splitL (splitL (splitR root))))))))) = true := by decide +kernel
theorem cov570_t_RLLLRRLL : cover3 570 true 42 (splitL (splitL (splitR (splitR (splitL (splitL (splitL (splitR root)))))))) = true :=
  cover3_step cov570_t_RLLLRRLLL cov570_t_RLLLRRLLR
theorem cov570_t_RLLLRRLR : cover3 570 true 42 (splitR (splitL (splitR (splitR (splitL (splitL (splitL (splitR root)))))))) = true := by decide +kernel
theorem cov570_t_RLLLRRL : cover3 570 true 43 (splitL (splitR (splitR (splitL (splitL (splitL (splitR root))))))) = true :=
  cover3_step cov570_t_RLLLRRLL cov570_t_RLLLRRLR
theorem cov570_t_RLLLRRR : cover3 570 true 43 (splitR (splitR (splitR (splitL (splitL (splitL (splitR root))))))) = true := by decide +kernel
theorem cov570_t_RLLLRR : cover3 570 true 44 (splitR (splitR (splitL (splitL (splitL (splitR root)))))) = true :=
  cover3_step cov570_t_RLLLRRL cov570_t_RLLLRRR
theorem cov570_t_RLLLR : cover3 570 true 45 (splitR (splitL (splitL (splitL (splitR root))))) = true :=
  cover3_step cov570_t_RLLLRL cov570_t_RLLLRR
theorem cov570_t_RLLL : cover3 570 true 46 (splitL (splitL (splitL (splitR root)))) = true :=
  cover3_step cov570_t_RLLLL cov570_t_RLLLR
theorem cov570_t_RLLRL : cover3 570 true 45 (splitL (splitR (splitL (splitL (splitR root))))) = true := by decide +kernel
theorem cov570_t_RLLRR : cover3 570 true 45 (splitR (splitR (splitL (splitL (splitR root))))) = true := by decide +kernel
theorem cov570_t_RLLR : cover3 570 true 46 (splitR (splitL (splitL (splitR root)))) = true :=
  cover3_step cov570_t_RLLRL cov570_t_RLLRR
theorem cov570_t_RLL : cover3 570 true 47 (splitL (splitL (splitR root))) = true :=
  cover3_step cov570_t_RLLL cov570_t_RLLR
theorem cov570_t_RLRLL : cover3 570 true 45 (splitL (splitL (splitR (splitL (splitR root))))) = true := by decide +kernel
theorem cov570_t_RLRLR : cover3 570 true 45 (splitR (splitL (splitR (splitL (splitR root))))) = true := by decide +kernel
theorem cov570_t_RLRL : cover3 570 true 46 (splitL (splitR (splitL (splitR root)))) = true :=
  cover3_step cov570_t_RLRLL cov570_t_RLRLR
theorem cov570_t_RLRR : cover3 570 true 46 (splitR (splitR (splitL (splitR root)))) = true := by decide +kernel
theorem cov570_t_RLR : cover3 570 true 47 (splitR (splitL (splitR root))) = true :=
  cover3_step cov570_t_RLRL cov570_t_RLRR
theorem cov570_t_RL : cover3 570 true 48 (splitL (splitR root)) = true :=
  cover3_step cov570_t_RLL cov570_t_RLR
theorem cov570_t_RRLLLL : cover3 570 true 44 (splitL (splitL (splitL (splitL (splitR (splitR root)))))) = true := by decide +kernel
theorem cov570_t_RRLLLR : cover3 570 true 44 (splitR (splitL (splitL (splitL (splitR (splitR root)))))) = true := by decide +kernel
theorem cov570_t_RRLLL : cover3 570 true 45 (splitL (splitL (splitL (splitR (splitR root))))) = true :=
  cover3_step cov570_t_RRLLLL cov570_t_RRLLLR
theorem cov570_t_RRLLRL : cover3 570 true 44 (splitL (splitR (splitL (splitL (splitR (splitR root)))))) = true := by decide +kernel
theorem cov570_t_RRLLRR : cover3 570 true 44 (splitR (splitR (splitL (splitL (splitR (splitR root)))))) = true := by decide +kernel
theorem cov570_t_RRLLR : cover3 570 true 45 (splitR (splitL (splitL (splitR (splitR root))))) = true :=
  cover3_step cov570_t_RRLLRL cov570_t_RRLLRR
theorem cov570_t_RRLL : cover3 570 true 46 (splitL (splitL (splitR (splitR root)))) = true :=
  cover3_step cov570_t_RRLLL cov570_t_RRLLR
theorem cov570_t_RRLR : cover3 570 true 46 (splitR (splitL (splitR (splitR root)))) = true := by decide +kernel
theorem cov570_t_RRL : cover3 570 true 47 (splitL (splitR (splitR root))) = true :=
  cover3_step cov570_t_RRLL cov570_t_RRLR
theorem cov570_t_RRR : cover3 570 true 47 (splitR (splitR (splitR root))) = true := by decide +kernel
theorem cov570_t_RR : cover3 570 true 48 (splitR (splitR root)) = true :=
  cover3_step cov570_t_RRL cov570_t_RRR
theorem cov570_t_R : cover3 570 true 49 (splitR root) = true :=
  cover3_step cov570_t_RL cov570_t_RR
theorem cov570_t_root : cover3 570 true 50 root = true :=
  cover3_step cov570_t_L cov570_t_R
theorem cov570_f_LLLLLLLLLLLLLL : cover3 570 false 36 (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL root)))))))))))))) = true := by decide +kernel
theorem cov570_f_LLLLLLLLLLLLLR : cover3 570 false 36 (splitR (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL root)))))))))))))) = true := by decide +kernel
theorem cov570_f_LLLLLLLLLLLLL : cover3 570 false 37 (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL root))))))))))))) = true :=
  cover3_step cov570_f_LLLLLLLLLLLLLL cov570_f_LLLLLLLLLLLLLR
theorem cov570_f_LLLLLLLLLLLLR : cover3 570 false 37 (splitR (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL root))))))))))))) = true := by decide +kernel
theorem cov570_f_LLLLLLLLLLLL : cover3 570 false 38 (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL root)))))))))))) = true :=
  cover3_step cov570_f_LLLLLLLLLLLLL cov570_f_LLLLLLLLLLLLR
theorem cov570_f_LLLLLLLLLLLR : cover3 570 false 38 (splitR (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL root)))))))))))) = true := by decide +kernel
theorem cov570_f_LLLLLLLLLLL : cover3 570 false 39 (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL root))))))))))) = true :=
  cover3_step cov570_f_LLLLLLLLLLLL cov570_f_LLLLLLLLLLLR
theorem cov570_f_LLLLLLLLLLR : cover3 570 false 39 (splitR (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL root))))))))))) = true := by decide +kernel
theorem cov570_f_LLLLLLLLLL : cover3 570 false 40 (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL root)))))))))) = true :=
  cover3_step cov570_f_LLLLLLLLLLL cov570_f_LLLLLLLLLLR
theorem cov570_f_LLLLLLLLLRLLLLL : cover3 570 false 35 (splitL (splitL (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL root))))))))))))))) = true := by decide +kernel
theorem cov570_f_LLLLLLLLLRLLLLR : cover3 570 false 35 (splitR (splitL (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL root))))))))))))))) = true := by decide +kernel
theorem cov570_f_LLLLLLLLLRLLLL : cover3 570 false 36 (splitL (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL root)))))))))))))) = true :=
  cover3_step cov570_f_LLLLLLLLLRLLLLL cov570_f_LLLLLLLLLRLLLLR
theorem cov570_f_LLLLLLLLLRLLLRL : cover3 570 false 35 (splitL (splitR (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL root))))))))))))))) = true := by decide +kernel
theorem cov570_f_LLLLLLLLLRLLLRR : cover3 570 false 35 (splitR (splitR (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL root))))))))))))))) = true := by decide +kernel
theorem cov570_f_LLLLLLLLLRLLLR : cover3 570 false 36 (splitR (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL root)))))))))))))) = true :=
  cover3_step cov570_f_LLLLLLLLLRLLLRL cov570_f_LLLLLLLLLRLLLRR
theorem cov570_f_LLLLLLLLLRLLL : cover3 570 false 37 (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL root))))))))))))) = true :=
  cover3_step cov570_f_LLLLLLLLLRLLLL cov570_f_LLLLLLLLLRLLLR
theorem cov570_f_LLLLLLLLLRLLR : cover3 570 false 37 (splitR (splitL (splitL (splitR (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL root))))))))))))) = true := by decide +kernel
theorem cov570_f_LLLLLLLLLRLL : cover3 570 false 38 (splitL (splitL (splitR (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL root)))))))))))) = true :=
  cover3_step cov570_f_LLLLLLLLLRLLL cov570_f_LLLLLLLLLRLLR
theorem cov570_f_LLLLLLLLLRLR : cover3 570 false 38 (splitR (splitL (splitR (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL root)))))))))))) = true := by decide +kernel
theorem cov570_f_LLLLLLLLLRL : cover3 570 false 39 (splitL (splitR (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL root))))))))))) = true :=
  cover3_step cov570_f_LLLLLLLLLRLL cov570_f_LLLLLLLLLRLR
theorem cov570_f_LLLLLLLLLRR : cover3 570 false 39 (splitR (splitR (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL root))))))))))) = true := by decide +kernel
theorem cov570_f_LLLLLLLLLR : cover3 570 false 40 (splitR (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL root)))))))))) = true :=
  cover3_step cov570_f_LLLLLLLLLRL cov570_f_LLLLLLLLLRR
theorem cov570_f_LLLLLLLLL : cover3 570 false 41 (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL root))))))))) = true :=
  cover3_step cov570_f_LLLLLLLLLL cov570_f_LLLLLLLLLR
theorem cov570_f_LLLLLLLLRL : cover3 570 false 40 (splitL (splitR (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL root)))))))))) = true := by decide +kernel
theorem cov570_f_LLLLLLLLRRL : cover3 570 false 39 (splitL (splitR (splitR (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL root))))))))))) = true := by decide +kernel
theorem cov570_f_LLLLLLLLRRR : cover3 570 false 39 (splitR (splitR (splitR (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL root))))))))))) = true := by decide +kernel
theorem cov570_f_LLLLLLLLRR : cover3 570 false 40 (splitR (splitR (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL root)))))))))) = true :=
  cover3_step cov570_f_LLLLLLLLRRL cov570_f_LLLLLLLLRRR
theorem cov570_f_LLLLLLLLR : cover3 570 false 41 (splitR (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL root))))))))) = true :=
  cover3_step cov570_f_LLLLLLLLRL cov570_f_LLLLLLLLRR
theorem cov570_f_LLLLLLLL : cover3 570 false 42 (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL root)))))))) = true :=
  cover3_step cov570_f_LLLLLLLLL cov570_f_LLLLLLLLR
theorem cov570_f_LLLLLLLR : cover3 570 false 42 (splitR (splitL (splitL (splitL (splitL (splitL (splitL (splitL root)))))))) = true := by decide +kernel
theorem cov570_f_LLLLLLL : cover3 570 false 43 (splitL (splitL (splitL (splitL (splitL (splitL (splitL root))))))) = true :=
  cover3_step cov570_f_LLLLLLLL cov570_f_LLLLLLLR
theorem cov570_f_LLLLLLRL : cover3 570 false 42 (splitL (splitR (splitL (splitL (splitL (splitL (splitL (splitL root)))))))) = true := by decide +kernel
theorem cov570_f_LLLLLLRR : cover3 570 false 42 (splitR (splitR (splitL (splitL (splitL (splitL (splitL (splitL root)))))))) = true := by decide +kernel
theorem cov570_f_LLLLLLR : cover3 570 false 43 (splitR (splitL (splitL (splitL (splitL (splitL (splitL root))))))) = true :=
  cover3_step cov570_f_LLLLLLRL cov570_f_LLLLLLRR
theorem cov570_f_LLLLLL : cover3 570 false 44 (splitL (splitL (splitL (splitL (splitL (splitL root)))))) = true :=
  cover3_step cov570_f_LLLLLLL cov570_f_LLLLLLR
theorem cov570_f_LLLLLRLLLLLLLL : cover3 570 false 36 (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitL (splitL root)))))))))))))) = true := by decide +kernel
theorem cov570_f_LLLLLRLLLLLLLR : cover3 570 false 36 (splitR (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitL (splitL root)))))))))))))) = true := by decide +kernel
theorem cov570_f_LLLLLRLLLLLLL : cover3 570 false 37 (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitL (splitL root))))))))))))) = true :=
  cover3_step cov570_f_LLLLLRLLLLLLLL cov570_f_LLLLLRLLLLLLLR
theorem cov570_f_LLLLLRLLLLLLR : cover3 570 false 37 (splitR (splitL (splitL (splitL (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitL (splitL root))))))))))))) = true := by decide +kernel
theorem cov570_f_LLLLLRLLLLLL : cover3 570 false 38 (splitL (splitL (splitL (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitL (splitL root)))))))))))) = true :=
  cover3_step cov570_f_LLLLLRLLLLLLL cov570_f_LLLLLRLLLLLLR
theorem cov570_f_LLLLLRLLLLLR : cover3 570 false 38 (splitR (splitL (splitL (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitL (splitL root)))))))))))) = true := by decide +kernel
theorem cov570_f_LLLLLRLLLLL : cover3 570 false 39 (splitL (splitL (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitL (splitL root))))))))))) = true :=
  cover3_step cov570_f_LLLLLRLLLLLL cov570_f_LLLLLRLLLLLR
theorem cov570_f_LLLLLRLLLLR : cover3 570 false 39 (splitR (splitL (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitL (splitL root))))))))))) = true := by decide +kernel
theorem cov570_f_LLLLLRLLLL : cover3 570 false 40 (splitL (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitL (splitL root)))))))))) = true :=
  cover3_step cov570_f_LLLLLRLLLLL cov570_f_LLLLLRLLLLR
theorem cov570_f_LLLLLRLLLRLLLL : cover3 570 false 36 (splitL (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitL (splitL root)))))))))))))) = true := by decide +kernel
theorem cov570_f_LLLLLRLLLRLLLR : cover3 570 false 36 (splitR (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitL (splitL root)))))))))))))) = true := by decide +kernel
theorem cov570_f_LLLLLRLLLRLLL : cover3 570 false 37 (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitL (splitL root))))))))))))) = true :=
  cover3_step cov570_f_LLLLLRLLLRLLLL cov570_f_LLLLLRLLLRLLLR
theorem cov570_f_LLLLLRLLLRLLR : cover3 570 false 37 (splitR (splitL (splitL (splitR (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitL (splitL root))))))))))))) = true := by decide +kernel
theorem cov570_f_LLLLLRLLLRLL : cover3 570 false 38 (splitL (splitL (splitR (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitL (splitL root)))))))))))) = true :=
  cover3_step cov570_f_LLLLLRLLLRLLL cov570_f_LLLLLRLLLRLLR
theorem cov570_f_LLLLLRLLLRLR : cover3 570 false 38 (splitR (splitL (splitR (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitL (splitL root)))))))))))) = true := by decide +kernel
theorem cov570_f_LLLLLRLLLRL : cover3 570 false 39 (splitL (splitR (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitL (splitL root))))))))))) = true :=
  cover3_step cov570_f_LLLLLRLLLRLL cov570_f_LLLLLRLLLRLR
theorem cov570_f_LLLLLRLLLRR : cover3 570 false 39 (splitR (splitR (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitL (splitL root))))))))))) = true := by decide +kernel
theorem cov570_f_LLLLLRLLLR : cover3 570 false 40 (splitR (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitL (splitL root)))))))))) = true :=
  cover3_step cov570_f_LLLLLRLLLRL cov570_f_LLLLLRLLLRR
theorem cov570_f_LLLLLRLLL : cover3 570 false 41 (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitL (splitL root))))))))) = true :=
  cover3_step cov570_f_LLLLLRLLLL cov570_f_LLLLLRLLLR
theorem cov570_f_LLLLLRLLRL : cover3 570 false 40 (splitL (splitR (splitL (splitL (splitR (splitL (splitL (splitL (splitL (splitL root)))))))))) = true := by decide +kernel
theorem cov570_f_LLLLLRLLRR : cover3 570 false 40 (splitR (splitR (splitL (splitL (splitR (splitL (splitL (splitL (splitL (splitL root)))))))))) = true := by decide +kernel
theorem cov570_f_LLLLLRLLR : cover3 570 false 41 (splitR (splitL (splitL (splitR (splitL (splitL (splitL (splitL (splitL root))))))))) = true :=
  cover3_step cov570_f_LLLLLRLLRL cov570_f_LLLLLRLLRR
theorem cov570_f_LLLLLRLL : cover3 570 false 42 (splitL (splitL (splitR (splitL (splitL (splitL (splitL (splitL root)))))))) = true :=
  cover3_step cov570_f_LLLLLRLLL cov570_f_LLLLLRLLR
theorem cov570_f_LLLLLRLR : cover3 570 false 42 (splitR (splitL (splitR (splitL (splitL (splitL (splitL (splitL root)))))))) = true := by decide +kernel
theorem cov570_f_LLLLLRL : cover3 570 false 43 (splitL (splitR (splitL (splitL (splitL (splitL (splitL root))))))) = true :=
  cover3_step cov570_f_LLLLLRLL cov570_f_LLLLLRLR
theorem cov570_f_LLLLLRRL : cover3 570 false 42 (splitL (splitR (splitR (splitL (splitL (splitL (splitL (splitL root)))))))) = true := by decide +kernel
theorem cov570_f_LLLLLRRR : cover3 570 false 42 (splitR (splitR (splitR (splitL (splitL (splitL (splitL (splitL root)))))))) = true := by decide +kernel
theorem cov570_f_LLLLLRR : cover3 570 false 43 (splitR (splitR (splitL (splitL (splitL (splitL (splitL root))))))) = true :=
  cover3_step cov570_f_LLLLLRRL cov570_f_LLLLLRRR
theorem cov570_f_LLLLLR : cover3 570 false 44 (splitR (splitL (splitL (splitL (splitL (splitL root)))))) = true :=
  cover3_step cov570_f_LLLLLRL cov570_f_LLLLLRR
theorem cov570_f_LLLLL : cover3 570 false 45 (splitL (splitL (splitL (splitL (splitL root))))) = true :=
  cover3_step cov570_f_LLLLLL cov570_f_LLLLLR
theorem cov570_f_LLLLRLLLL : cover3 570 false 41 (splitL (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitL root))))))))) = true := by decide +kernel
theorem cov570_f_LLLLRLLLR : cover3 570 false 41 (splitR (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitL root))))))))) = true := by decide +kernel
theorem cov570_f_LLLLRLLL : cover3 570 false 42 (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitL root)))))))) = true :=
  cover3_step cov570_f_LLLLRLLLL cov570_f_LLLLRLLLR
theorem cov570_f_LLLLRLLR : cover3 570 false 42 (splitR (splitL (splitL (splitR (splitL (splitL (splitL (splitL root)))))))) = true := by decide +kernel
theorem cov570_f_LLLLRLL : cover3 570 false 43 (splitL (splitL (splitR (splitL (splitL (splitL (splitL root))))))) = true :=
  cover3_step cov570_f_LLLLRLLL cov570_f_LLLLRLLR
theorem cov570_f_LLLLRLR : cover3 570 false 43 (splitR (splitL (splitR (splitL (splitL (splitL (splitL root))))))) = true := by decide +kernel
theorem cov570_f_LLLLRL : cover3 570 false 44 (splitL (splitR (splitL (splitL (splitL (splitL root)))))) = true :=
  cover3_step cov570_f_LLLLRLL cov570_f_LLLLRLR
theorem cov570_f_LLLLRRLL : cover3 570 false 42 (splitL (splitL (splitR (splitR (splitL (splitL (splitL (splitL root)))))))) = true := by decide +kernel
theorem cov570_f_LLLLRRLR : cover3 570 false 42 (splitR (splitL (splitR (splitR (splitL (splitL (splitL (splitL root)))))))) = true := by decide +kernel
theorem cov570_f_LLLLRRL : cover3 570 false 43 (splitL (splitR (splitR (splitL (splitL (splitL (splitL root))))))) = true :=
  cover3_step cov570_f_LLLLRRLL cov570_f_LLLLRRLR
theorem cov570_f_LLLLRRR : cover3 570 false 43 (splitR (splitR (splitR (splitL (splitL (splitL (splitL root))))))) = true := by decide +kernel
theorem cov570_f_LLLLRR : cover3 570 false 44 (splitR (splitR (splitL (splitL (splitL (splitL root)))))) = true :=
  cover3_step cov570_f_LLLLRRL cov570_f_LLLLRRR
theorem cov570_f_LLLLR : cover3 570 false 45 (splitR (splitL (splitL (splitL (splitL root))))) = true :=
  cover3_step cov570_f_LLLLRL cov570_f_LLLLRR
theorem cov570_f_LLLL : cover3 570 false 46 (splitL (splitL (splitL (splitL root)))) = true :=
  cover3_step cov570_f_LLLLL cov570_f_LLLLR
theorem cov570_f_LLLR : cover3 570 false 46 (splitR (splitL (splitL (splitL root)))) = true := by decide +kernel
theorem cov570_f_LLL : cover3 570 false 47 (splitL (splitL (splitL root))) = true :=
  cover3_step cov570_f_LLLL cov570_f_LLLR
theorem cov570_f_LLRLL : cover3 570 false 45 (splitL (splitL (splitR (splitL (splitL root))))) = true := by decide +kernel
theorem cov570_f_LLRLR : cover3 570 false 45 (splitR (splitL (splitR (splitL (splitL root))))) = true := by decide +kernel
theorem cov570_f_LLRL : cover3 570 false 46 (splitL (splitR (splitL (splitL root)))) = true :=
  cover3_step cov570_f_LLRLL cov570_f_LLRLR
theorem cov570_f_LLRR : cover3 570 false 46 (splitR (splitR (splitL (splitL root)))) = true := by decide +kernel
theorem cov570_f_LLR : cover3 570 false 47 (splitR (splitL (splitL root))) = true :=
  cover3_step cov570_f_LLRL cov570_f_LLRR
theorem cov570_f_LL : cover3 570 false 48 (splitL (splitL root)) = true :=
  cover3_step cov570_f_LLL cov570_f_LLR
theorem cov570_f_LRLLLLLLLLLLL : cover3 570 false 37 (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitR (splitL root))))))))))))) = true := by decide +kernel
theorem cov570_f_LRLLLLLLLLLLR : cover3 570 false 37 (splitR (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitR (splitL root))))))))))))) = true := by decide +kernel
theorem cov570_f_LRLLLLLLLLLL : cover3 570 false 38 (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitR (splitL root)))))))))))) = true :=
  cover3_step cov570_f_LRLLLLLLLLLLL cov570_f_LRLLLLLLLLLLR
theorem cov570_f_LRLLLLLLLLLR : cover3 570 false 38 (splitR (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitR (splitL root)))))))))))) = true := by decide +kernel
theorem cov570_f_LRLLLLLLLLL : cover3 570 false 39 (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitR (splitL root))))))))))) = true :=
  cover3_step cov570_f_LRLLLLLLLLLL cov570_f_LRLLLLLLLLLR
theorem cov570_f_LRLLLLLLLLR : cover3 570 false 39 (splitR (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitR (splitL root))))))))))) = true := by decide +kernel
theorem cov570_f_LRLLLLLLLL : cover3 570 false 40 (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitR (splitL root)))))))))) = true :=
  cover3_step cov570_f_LRLLLLLLLLL cov570_f_LRLLLLLLLLR
theorem cov570_f_LRLLLLLLLRLLLL : cover3 570 false 36 (splitL (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitR (splitL root)))))))))))))) = true := by decide +kernel
theorem cov570_f_LRLLLLLLLRLLLRLLLL : cover3 570 false 32 (splitL (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitR (splitL root)))))))))))))))))) = true := by decide +kernel
theorem cov570_f_LRLLLLLLLRLLLRLLLRLLLL : cover3 570 false 28 (splitL (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitR (splitL root)))))))))))))))))))))) = true := by decide +kernel
theorem cov570_f_LRLLLLLLLRLLLRLLLRLLLR : cover3 570 false 28 (splitR (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitR (splitL root)))))))))))))))))))))) = true := by decide +kernel
theorem cov570_f_LRLLLLLLLRLLLRLLLRLLL : cover3 570 false 29 (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitR (splitL root))))))))))))))))))))) = true :=
  cover3_step cov570_f_LRLLLLLLLRLLLRLLLRLLLL cov570_f_LRLLLLLLLRLLLRLLLRLLLR
theorem cov570_f_LRLLLLLLLRLLLRLLLRLLR : cover3 570 false 29 (splitR (splitL (splitL (splitR (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitR (splitL root))))))))))))))))))))) = true := by decide +kernel
theorem cov570_f_LRLLLLLLLRLLLRLLLRLL : cover3 570 false 30 (splitL (splitL (splitR (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitR (splitL root)))))))))))))))))))) = true :=
  cover3_step cov570_f_LRLLLLLLLRLLLRLLLRLLL cov570_f_LRLLLLLLLRLLLRLLLRLLR
theorem cov570_f_LRLLLLLLLRLLLRLLLRLR : cover3 570 false 30 (splitR (splitL (splitR (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitR (splitL root)))))))))))))))))))) = true := by decide +kernel
theorem cov570_f_LRLLLLLLLRLLLRLLLRL : cover3 570 false 31 (splitL (splitR (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitR (splitL root))))))))))))))))))) = true :=
  cover3_step cov570_f_LRLLLLLLLRLLLRLLLRLL cov570_f_LRLLLLLLLRLLLRLLLRLR
theorem cov570_f_LRLLLLLLLRLLLRLLLRR : cover3 570 false 31 (splitR (splitR (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitR (splitL root))))))))))))))))))) = true := by decide +kernel
theorem cov570_f_LRLLLLLLLRLLLRLLLR : cover3 570 false 32 (splitR (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitR (splitL root)))))))))))))))))) = true :=
  cover3_step cov570_f_LRLLLLLLLRLLLRLLLRL cov570_f_LRLLLLLLLRLLLRLLLRR
theorem cov570_f_LRLLLLLLLRLLLRLLL : cover3 570 false 33 (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitR (splitL root))))))))))))))))) = true :=
  cover3_step cov570_f_LRLLLLLLLRLLLRLLLL cov570_f_LRLLLLLLLRLLLRLLLR
theorem cov570_f_LRLLLLLLLRLLLRLLR : cover3 570 false 33 (splitR (splitL (splitL (splitR (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitR (splitL root))))))))))))))))) = true := by decide +kernel
theorem cov570_f_LRLLLLLLLRLLLRLL : cover3 570 false 34 (splitL (splitL (splitR (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitR (splitL root)))))))))))))))) = true :=
  cover3_step cov570_f_LRLLLLLLLRLLLRLLL cov570_f_LRLLLLLLLRLLLRLLR
theorem cov570_f_LRLLLLLLLRLLLRLR : cover3 570 false 34 (splitR (splitL (splitR (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitR (splitL root)))))))))))))))) = true := by decide +kernel
theorem cov570_f_LRLLLLLLLRLLLRL : cover3 570 false 35 (splitL (splitR (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitR (splitL root))))))))))))))) = true :=
  cover3_step cov570_f_LRLLLLLLLRLLLRLL cov570_f_LRLLLLLLLRLLLRLR
theorem cov570_f_LRLLLLLLLRLLLRR : cover3 570 false 35 (splitR (splitR (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitR (splitL root))))))))))))))) = true := by decide +kernel
theorem cov570_f_LRLLLLLLLRLLLR : cover3 570 false 36 (splitR (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitR (splitL root)))))))))))))) = true :=
  cover3_step cov570_f_LRLLLLLLLRLLLRL cov570_f_LRLLLLLLLRLLLRR
theorem cov570_f_LRLLLLLLLRLLL : cover3 570 false 37 (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitR (splitL root))))))))))))) = true :=
  cover3_step cov570_f_LRLLLLLLLRLLLL cov570_f_LRLLLLLLLRLLLR
theorem cov570_f_LRLLLLLLLRLLR : cover3 570 false 37 (splitR (splitL (splitL (splitR (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitR (splitL root))))))))))))) = true := by decide +kernel
theorem cov570_f_LRLLLLLLLRLL : cover3 570 false 38 (splitL (splitL (splitR (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitR (splitL root)))))))))))) = true :=
  cover3_step cov570_f_LRLLLLLLLRLLL cov570_f_LRLLLLLLLRLLR
theorem cov570_f_LRLLLLLLLRLR : cover3 570 false 38 (splitR (splitL (splitR (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitR (splitL root)))))))))))) = true := by decide +kernel
theorem cov570_f_LRLLLLLLLRL : cover3 570 false 39 (splitL (splitR (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitR (splitL root))))))))))) = true :=
  cover3_step cov570_f_LRLLLLLLLRLL cov570_f_LRLLLLLLLRLR
theorem cov570_f_LRLLLLLLLRR : cover3 570 false 39 (splitR (splitR (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitR (splitL root))))))))))) = true := by decide +kernel
theorem cov570_f_LRLLLLLLLR : cover3 570 false 40 (splitR (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitR (splitL root)))))))))) = true :=
  cover3_step cov570_f_LRLLLLLLLRL cov570_f_LRLLLLLLLRR
theorem cov570_f_LRLLLLLLL : cover3 570 false 41 (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitR (splitL root))))))))) = true :=
  cover3_step cov570_f_LRLLLLLLLL cov570_f_LRLLLLLLLR
theorem cov570_f_LRLLLLLLRL : cover3 570 false 40 (splitL (splitR (splitL (splitL (splitL (splitL (splitL (splitL (splitR (splitL root)))))))))) = true := by decide +kernel
theorem cov570_f_LRLLLLLLRR : cover3 570 false 40 (splitR (splitR (splitL (splitL (splitL (splitL (splitL (splitL (splitR (splitL root)))))))))) = true := by decide +kernel
theorem cov570_f_LRLLLLLLR : cover3 570 false 41 (splitR (splitL (splitL (splitL (splitL (splitL (splitL (splitR (splitL root))))))))) = true :=
  cover3_step cov570_f_LRLLLLLLRL cov570_f_LRLLLLLLRR
theorem cov570_f_LRLLLLLL : cover3 570 false 42 (splitL (splitL (splitL (splitL (splitL (splitL (splitR (splitL root)))))))) = true :=
  cover3_step cov570_f_LRLLLLLLL cov570_f_LRLLLLLLR
theorem cov570_f_LRLLLLLR : cover3 570 false 42 (splitR (splitL (splitL (splitL (splitL (splitL (splitR (splitL root)))))))) = true := by decide +kernel
theorem cov570_f_LRLLLLL : cover3 570 false 43 (splitL (splitL (splitL (splitL (splitL (splitR (splitL root))))))) = true :=
  cover3_step cov570_f_LRLLLLLL cov570_f_LRLLLLLR
theorem cov570_f_LRLLLLR : cover3 570 false 43 (splitR (splitL (splitL (splitL (splitL (splitR (splitL root))))))) = true := by decide +kernel
theorem cov570_f_LRLLLL : cover3 570 false 44 (splitL (splitL (splitL (splitL (splitR (splitL root)))))) = true :=
  cover3_step cov570_f_LRLLLLL cov570_f_LRLLLLR
theorem cov570_f_LRLLLRLLLLLLLLLLL : cover3 570 false 33 (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitR (splitL root))))))))))))))))) = true := by decide +kernel
theorem cov570_f_LRLLLRLLLLLLLLLLR : cover3 570 false 33 (splitR (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitR (splitL root))))))))))))))))) = true := by decide +kernel
theorem cov570_f_LRLLLRLLLLLLLLLL : cover3 570 false 34 (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitR (splitL root)))))))))))))))) = true :=
  cover3_step cov570_f_LRLLLRLLLLLLLLLLL cov570_f_LRLLLRLLLLLLLLLLR
theorem cov570_f_LRLLLRLLLLLLLLLR : cover3 570 false 34 (splitR (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitR (splitL root)))))))))))))))) = true := by decide +kernel
theorem cov570_f_LRLLLRLLLLLLLLL : cover3 570 false 35 (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitR (splitL root))))))))))))))) = true :=
  cover3_step cov570_f_LRLLLRLLLLLLLLLL cov570_f_LRLLLRLLLLLLLLLR
theorem cov570_f_LRLLLRLLLLLLLLR : cover3 570 false 35 (splitR (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitR (splitL root))))))))))))))) = true := by decide +kernel
theorem cov570_f_LRLLLRLLLLLLLL : cover3 570 false 36 (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitR (splitL root)))))))))))))) = true :=
  cover3_step cov570_f_LRLLLRLLLLLLLLL cov570_f_LRLLLRLLLLLLLLR
theorem cov570_f_LRLLLRLLLLLLLR : cover3 570 false 36 (splitR (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitR (splitL root)))))))))))))) = true := by decide +kernel
theorem cov570_f_LRLLLRLLLLLLL : cover3 570 false 37 (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitR (splitL root))))))))))))) = true :=
  cover3_step cov570_f_LRLLLRLLLLLLLL cov570_f_LRLLLRLLLLLLLR
theorem cov570_f_LRLLLRLLLLLLR : cover3 570 false 37 (splitR (splitL (splitL (splitL (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitR (splitL root))))))))))))) = true := by decide +kernel
theorem cov570_f_LRLLLRLLLLLL : cover3 570 false 38 (splitL (splitL (splitL (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitR (splitL root)))))))))))) = true :=
  cover3_step cov570_f_LRLLLRLLLLLLL cov570_f_LRLLLRLLLLLLR
theorem cov570_f_LRLLLRLLLLLR : cover3 570 false 38 (splitR (splitL (splitL (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitR (splitL root)))))))))))) = true := by decide +kernel
theorem cov570_f_LRLLLRLLLLL : cover3 570 false 39 (splitL (splitL (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitR (splitL root))))))))))) = true :=
  cover3_step cov570_f_LRLLLRLLLLLL cov570_f_LRLLLRLLLLLR
theorem cov570_f_LRLLLRLLLLR : cover3 570 false 39 (splitR (splitL (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitR (splitL root))))))))))) = true := by decide +kernel
theorem cov570_f_LRLLLRLLLL : cover3 570 false 40 (splitL (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitR (splitL root)))))))))) = true :=
  cover3_step cov570_f_LRLLLRLLLLL cov570_f_LRLLLRLLLLR
theorem cov570_f_LRLLLRLLLR : cover3 570 false 40 (splitR (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitR (splitL root)))))))))) = true := by decide +kernel
theorem cov570_f_LRLLLRLLL : cover3 570 false 41 (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitR (splitL root))))))))) = true :=
  cover3_step cov570_f_LRLLLRLLLL cov570_f_LRLLLRLLLR
theorem cov570_f_LRLLLRLLR : cover3 570 false 41 (splitR (splitL (splitL (splitR (splitL (splitL (splitL (splitR (splitL root))))))))) = true := by decide +kernel
theorem cov570_f_LRLLLRLL : cover3 570 false 42 (splitL (splitL (splitR (splitL (splitL (splitL (splitR (splitL root)))))))) = true :=
  cover3_step cov570_f_LRLLLRLLL cov570_f_LRLLLRLLR
theorem cov570_f_LRLLLRLR : cover3 570 false 42 (splitR (splitL (splitR (splitL (splitL (splitL (splitR (splitL root)))))))) = true := by decide +kernel
theorem cov570_f_LRLLLRL : cover3 570 false 43 (splitL (splitR (splitL (splitL (splitL (splitR (splitL root))))))) = true :=
  cover3_step cov570_f_LRLLLRLL cov570_f_LRLLLRLR
theorem cov570_f_LRLLLRR : cover3 570 false 43 (splitR (splitR (splitL (splitL (splitL (splitR (splitL root))))))) = true := by decide +kernel
theorem cov570_f_LRLLLR : cover3 570 false 44 (splitR (splitL (splitL (splitL (splitR (splitL root)))))) = true :=
  cover3_step cov570_f_LRLLLRL cov570_f_LRLLLRR
theorem cov570_f_LRLLL : cover3 570 false 45 (splitL (splitL (splitL (splitR (splitL root))))) = true :=
  cover3_step cov570_f_LRLLLL cov570_f_LRLLLR
theorem cov570_f_LRLLRLL : cover3 570 false 43 (splitL (splitL (splitR (splitL (splitL (splitR (splitL root))))))) = true := by decide +kernel
theorem cov570_f_LRLLRLR : cover3 570 false 43 (splitR (splitL (splitR (splitL (splitL (splitR (splitL root))))))) = true := by decide +kernel
theorem cov570_f_LRLLRL : cover3 570 false 44 (splitL (splitR (splitL (splitL (splitR (splitL root)))))) = true :=
  cover3_step cov570_f_LRLLRLL cov570_f_LRLLRLR
theorem cov570_f_LRLLRR : cover3 570 false 44 (splitR (splitR (splitL (splitL (splitR (splitL root)))))) = true := by decide +kernel
theorem cov570_f_LRLLR : cover3 570 false 45 (splitR (splitL (splitL (splitR (splitL root))))) = true :=
  cover3_step cov570_f_LRLLRL cov570_f_LRLLRR
theorem cov570_f_LRLL : cover3 570 false 46 (splitL (splitL (splitR (splitL root)))) = true :=
  cover3_step cov570_f_LRLLL cov570_f_LRLLR
theorem cov570_f_LRLR : cover3 570 false 46 (splitR (splitL (splitR (splitL root)))) = true := by decide +kernel
theorem cov570_f_LRL : cover3 570 false 47 (splitL (splitR (splitL root))) = true :=
  cover3_step cov570_f_LRLL cov570_f_LRLR
theorem cov570_f_LRRLL : cover3 570 false 45 (splitL (splitL (splitR (splitR (splitL root))))) = true := by decide +kernel
theorem cov570_f_LRRLR : cover3 570 false 45 (splitR (splitL (splitR (splitR (splitL root))))) = true := by decide +kernel
theorem cov570_f_LRRL : cover3 570 false 46 (splitL (splitR (splitR (splitL root)))) = true :=
  cover3_step cov570_f_LRRLL cov570_f_LRRLR
theorem cov570_f_LRRR : cover3 570 false 46 (splitR (splitR (splitR (splitL root)))) = true := by decide +kernel
theorem cov570_f_LRR : cover3 570 false 47 (splitR (splitR (splitL root))) = true :=
  cover3_step cov570_f_LRRL cov570_f_LRRR
theorem cov570_f_LR : cover3 570 false 48 (splitR (splitL root)) = true :=
  cover3_step cov570_f_LRL cov570_f_LRR
theorem cov570_f_L : cover3 570 false 49 (splitL root) = true :=
  cover3_step cov570_f_LL cov570_f_LR
theorem cov570_f_RLLLLL : cover3 570 false 44 (splitL (splitL (splitL (splitL (splitL (splitR root)))))) = true := by decide +kernel
theorem cov570_f_RLLLLR : cover3 570 false 44 (splitR (splitL (splitL (splitL (splitL (splitR root)))))) = true := by decide +kernel
theorem cov570_f_RLLLL : cover3 570 false 45 (splitL (splitL (splitL (splitL (splitR root))))) = true :=
  cover3_step cov570_f_RLLLLL cov570_f_RLLLLR
theorem cov570_f_RLLLR : cover3 570 false 45 (splitR (splitL (splitL (splitL (splitR root))))) = true := by decide +kernel
theorem cov570_f_RLLL : cover3 570 false 46 (splitL (splitL (splitL (splitR root)))) = true :=
  cover3_step cov570_f_RLLLL cov570_f_RLLLR
theorem cov570_f_RLLR : cover3 570 false 46 (splitR (splitL (splitL (splitR root)))) = true := by decide +kernel
theorem cov570_f_RLL : cover3 570 false 47 (splitL (splitL (splitR root))) = true :=
  cover3_step cov570_f_RLLL cov570_f_RLLR
theorem cov570_f_RLR : cover3 570 false 47 (splitR (splitL (splitR root))) = true := by decide +kernel
theorem cov570_f_RL : cover3 570 false 48 (splitL (splitR root)) = true :=
  cover3_step cov570_f_RLL cov570_f_RLR
theorem cov570_f_RRLLL : cover3 570 false 45 (splitL (splitL (splitL (splitR (splitR root))))) = true := by decide +kernel
theorem cov570_f_RRLLR : cover3 570 false 45 (splitR (splitL (splitL (splitR (splitR root))))) = true := by decide +kernel
theorem cov570_f_RRLL : cover3 570 false 46 (splitL (splitL (splitR (splitR root)))) = true :=
  cover3_step cov570_f_RRLLL cov570_f_RRLLR
theorem cov570_f_RRLR : cover3 570 false 46 (splitR (splitL (splitR (splitR root)))) = true := by decide +kernel
theorem cov570_f_RRL : cover3 570 false 47 (splitL (splitR (splitR root))) = true :=
  cover3_step cov570_f_RRLL cov570_f_RRLR
theorem cov570_f_RRR : cover3 570 false 47 (splitR (splitR (splitR root))) = true := by decide +kernel
theorem cov570_f_RR : cover3 570 false 48 (splitR (splitR root)) = true :=
  cover3_step cov570_f_RRL cov570_f_RRR
theorem cov570_f_R : cover3 570 false 49 (splitR root) = true :=
  cover3_step cov570_f_RL cov570_f_RR
theorem cov570_f_root : cover3 570 false 50 root = true :=
  cover3_step cov570_f_L cov570_f_R

theorem cover3_root_570 : cover3 570 true 50 root = true ∧ cover3 570 false 50 root = true :=
  ⟨cov570_t_root, cov570_f_root⟩

theorem certFor3_600 : CertFor3 600 qFull := by
  have h := certFor3_of_cover (K := 600) (by norm_num) 50 cover3_root_600
  have e : ((600 : ℚ) : ℝ) = 600 := by norm_num
  rw [e] at h
  exact h

theorem certFor3_570 : CertFor3 570 qFull := by
  have h := certFor3_of_cover (K := 570) (by norm_num) 50 cover3_root_570
  have e : ((570 : ℚ) : ℝ) = 570 := by norm_num
  rw [e] at h
  exact h

end LowDensityLib.Cert

#print axioms LowDensityLib.Cert.certFor3_600
#print axioms LowDensityLib.Cert.certFor3_570
