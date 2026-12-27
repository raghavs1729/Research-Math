/-
Verified interval-arithmetic certificates allowing, at each parameter point, either the
degree-4 filter (`Refutes3`) or the degree-3 filter (`RefutesDeg3`): `CertFor4 K₀ qFull`.

The per-box checker is that of `Certificate3.lean` (degree 4) followed by the degree-3 test:
`W`, `H` upper bounds of `eW3`, `eH3`, inner-mass lower bound
`1 - 4 (1 - 1/z.hi) (1 - c.lo) (1 - v.lo/σ.hi) / (4 - 3 q.hi²)`.  All computations are evaluated
IN THE KERNEL (`decide +kernel`, chunked); no `native_decide`, no extra axioms.
-/
import LowDensity.Certificate3
import LowDensity.CertStatement4

namespace LowDensityLib.Cert

/-- degree-3 final test. -/
def fin3d (W H den K clo bon nulo nhi nlo : ℚ) : Bool :=
  decide (0 < W) && decide (W < H) && decide (0 < den) && decide (0 < K) && decide (nlo ≤ 1) &&
  decide (H * (nhi + (1 - nlo) / (K * K)) <
    1 + pos0 ((1 - 4 * (bon * (1 - clo) * (1 - nulo)) / den) * H - W) *
        pos0 ((1 - 4 * (bon * (1 - clo) * (1 - nulo)) / den) * H - W) / (W * (H - W)))

def fin0d (xh jh cLh cJh d0 clo bon nulo qh nhi nlo : ℚ) : Bool :=
  decide (0 ≤ cLh) && decide (0 ≤ cJh) &&
  fin3d (stepHi (xh * jh) (xh * cJh + cLh) d0 (xh * xh + (xh + 1) * cLh / d0))
    (stepHi (xh * jh) (xh * cJh + cLh) d0 (stepHi (xh * jh) (xh * cJh + cLh) d0
      (stepHi (xh * jh) (xh * cJh + cLh) d0 1)))
    (4 - 3 * (qh * qh)) (4 / (qh * qh * qh) - 3 / qh) clo bon nulo nhi nlo

def mainCheck4 (K qh ul uh tl th wl wh zl zh yl yh vl vh : ℚ) : Bool :=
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
      (yh * zh / (K * (1 - wh))) (yl * zl / (K * (1 - wl))) ||
     fin0d (slopeHi ul wl yl) (slopeHi ul wl vl) (icptHi ul wh yh vh) (icptHi ul wh vh yh)
      (yl * zl) (((yl - 3 * uh) * vl * zl + 2 * (vl * vl) - uh * (vh - 1 + wh)) /
        ((2 + th - wl - 3 * ul) * (2 + th - wl - 3 * ul))) (1 - 1 / zh)
      (vl / (2 + th - wl - 3 * ul)) qh
      (yh * zh / (K * (1 - wh))) (yl * zl / (K * (1 - wl))))))

def checkC4 (K : ℚ) (side : Bool) (ul uh tl th wl wh zl zh : ℚ) : Bool :=
  decide (wh < wl) || decide (zh < zl) ||
  (if side then
    mainCheck4 K (1 - mQ tl / (2 + th - wl - 3 * ul)) ul uh tl th wl wh zl zh tl th 1 1
   else mainCheck4 K (1 - mQ tl / (2 + th - wl - 3 * ul)) ul uh tl th wl wh zl zh 1 1 tl th)

def checkBox4 (K : ℚ) (side : Bool) (b : Box) : Bool :=
  checkC4 K side b.ul b.uh b.tl b.th b.wl (if b.wh ≤ 1 - 4 * b.ul then b.wh else 1 - 4 * b.ul)
    (if 2 - b.uh ≤ b.zl then b.zl else 2 - b.uh) b.zh

def cover4 (K : ℚ) (side : Bool) : ℕ → Box → Bool
  | 0, b => checkBox4 K side b
  | n + 1, b => checkBox4 K side b || (cover4 K side n (splitL b) && cover4 K side n (splitR b))

/-! ## Soundness -/

theorem q3_cheb3 {q : ℝ} (hq : 0 < q) : q ^ 3 * cheb3 q = 4 - 3 * q ^ 2 := by
  unfold cheb3; field_simp

theorem den3_le {q qh : ℝ} (hq : 0 < q) (hqh : q ≤ qh) :
    4 - 3 * (qh * qh) ≤ q ^ 3 * cheb3 q := by
  rw [q3_cheb3 hq]
  nlinarith [mul_self_le_mul_self hq.le hqh]

theorem kc3_le {q qh : ℝ} (hq : 0 < q) (hqh : q ≤ qh) (h1 : qh ≤ 1) :
    4 / (qh * qh * qh) - 3 / qh ≤ cheb3 q := by
  unfold cheb3
  have hqh0 : 0 < qh := lt_of_lt_of_le hq hqh
  have hb1 : 1 ≤ 1 / qh := by rw [le_div_iff₀ hqh0]; linarith
  have hab : 1 / qh ≤ 1 / q := div_le_div_of_nonneg_left (by norm_num) hq hqh
  have e1 : 4 / (qh * qh * qh) = 4 * (1 / qh) * (1 / qh) * (1 / qh) := by field_simp
  have e2 : 3 / qh = 3 * (1 / qh) := by ring
  have e3 : 4 / q ^ 3 = 4 * (1 / q) * (1 / q) * (1 / q) := by field_simp
  have e4 : 3 / q = 3 * (1 / q) := by ring
  rw [e1, e2, e3, e4]
  have ha1 : 1 ≤ 1 / q := hb1.trans hab
  nlinarith [mul_nonneg (sub_nonneg.2 hab)
    (by nlinarith : 0 ≤ 4 * ((1 / q) * (1 / q) + (1 / q) * (1 / qh) + (1 / qh) * (1 / qh)) - 3)]

/-- the degree-3 conclusion, for abstract values. -/
def ConclD (eW eH n q c τ ν : ℝ) : Prop :=
  ∃ W H : ℝ, eW ≤ W ∧ eH ≤ H ∧ 0 < W ∧ W < H ∧
    H * (n + (1 - n) / cheb3 q ^ 2) <
      1 + (max 0 (innerMassDeg3 q c τ ν * H - W)) ^ 2 / (W * (H - W))

theorem fin3d_sound {W H den K clo bon nulo nhi nlo : ℚ} (h : fin3d W H den K clo bon nulo nhi nlo = true)
    {eW eH n c q τ ν : ℝ} (heW : eW ≤ W) (heH : eH ≤ H) (hn1 : (nlo : ℝ) ≤ n) (hn2 : n ≤ nhi)
    (hc1 : (clo : ℝ) ≤ c) (hc2 : c ≤ 1) (hden : (den : ℝ) ≤ q ^ 3 * cheb3 q)
    (hK : (K : ℝ) ≤ cheb3 q) (hτ0 : 0 ≤ 1 - τ) (hτ : 1 - τ ≤ bon)
    (hν0 : 0 ≤ 1 - ν) (hν : 1 - ν ≤ 1 - nulo) :
    ConclD eW eH n q c τ ν := by
  simp only [fin3d, Bool.and_eq_true, decide_eq_true_eq] at h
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
  have hKc : 0 < cheb3 q := lt_of_lt_of_le hK0' hK
  have hrhs : n + (1 - n) / cheb3 q ^ 2 ≤ nhi + (1 - nlo) / ((K : ℝ) * K) := by
    have : (1 - n) / cheb3 q ^ 2 ≤ (1 - nlo) / ((K : ℝ) * K) :=
      div_mono (by linarith) (by linarith) (by positivity) (by nlinarith)
    linarith
  have hv : 1 - 4 * ((bon : ℝ) * (1 - (clo : ℝ)) * (1 - nulo)) / den ≤ innerMassDeg3 q c τ ν := by
    unfold innerMassDeg3
    have h1c : 0 ≤ 1 - c := sub_nonneg.2 hc2
    have hb0 : (0 : ℝ) ≤ bon := hτ0.trans hτ
    have hp1 : (1 - τ) * (1 - c) ≤ (bon : ℝ) * (1 - clo) :=
      mul_le_mul hτ (by linarith) h1c hb0
    have hp2 : (1 - τ) * (1 - c) * (1 - ν) ≤ (bon : ℝ) * (1 - clo) * (1 - nulo) :=
      mul_le_mul hp1 hν hν0 (mul_nonneg hb0 (by linarith))
    have hp0 : 0 ≤ (1 - τ) * (1 - c) * (1 - ν) := mul_nonneg (mul_nonneg hτ0 h1c) hν0
    have : 4 / (q ^ 3 * cheb3 q) * ((1 - τ) * (1 - c) * (1 - ν)) ≤
        4 * ((bon : ℝ) * (1 - (clo : ℝ)) * (1 - nulo)) / den := by
      rw [div_mul_eq_mul_div]
      exact div_mono (by linarith) (by linarith) hden0' hden
    linarith
  have hm : max 0 ((1 - 4 * ((bon : ℝ) * (1 - (clo : ℝ)) * (1 - nulo)) / den) * H - W) ≤
      max 0 (innerMassDeg3 q c τ ν * H - W) :=
    max_le_max le_rfl (sub_le_sub_right (mul_le_mul_of_nonneg_right hv hH.le) _)
  have hm0 : 0 ≤ max 0 ((1 - 4 * ((bon : ℝ) * (1 - (clo : ℝ)) * (1 - nulo)) / den) * H - W) := le_max_left _ _
  have hsq : max 0 ((1 - 4 * ((bon : ℝ) * (1 - (clo : ℝ)) * (1 - nulo)) / den) * H - W) *
      max 0 ((1 - 4 * ((bon : ℝ) * (1 - (clo : ℝ)) * (1 - nulo)) / den) * H - W) ≤
      (max 0 (innerMassDeg3 q c τ ν * H - W)) ^ 2 := by
    rw [sq]; exact mul_self_le_mul_self hm0 hm
  have hpos : 0 < (W : ℝ) * (H - W) := mul_pos hW' (by linarith)
  have h1 := div_le_div_of_nonneg_right hsq hpos.le
  have h2 := mul_le_mul_of_nonneg_left hrhs hH.le
  linarith

theorem fin0d_sound {xh jh cLh cJh d0 clo bon nulo qh nhi nlo : ℚ}
    (h : fin0d xh jh cLh cJh d0 clo bon nulo qh nhi nlo = true)
    {x j cL cJ D0 c q n τ ν : ℝ} (hx1 : 1 ≤ x) (hx : x ≤ xh) (hj1 : 1 ≤ j) (hj : j ≤ jh)
    (hcL : cL ≤ cLh) (hcJ : cJ ≤ cJh) (hd0 : (0 : ℝ) < d0) (hD : (d0 : ℝ) ≤ D0)
    (hn1 : (nlo : ℝ) ≤ n) (hn2 : n ≤ nhi)
    (hc1 : (clo : ℝ) ≤ c) (hc2 : c ≤ 1) (hq0 : 0 < q) (hq : q ≤ qh) (hq1 : (qh : ℝ) ≤ 1)
    (hτ0 : 0 ≤ 1 - τ) (hτ : 1 - τ ≤ bon)
    (hν0 : 0 ≤ 1 - ν) (hν : 1 - ν ≤ 1 - nulo) :
    ConclD (stp (x * j) (x * cJ + cL) D0 (x ^ 2 + (x + 1) * cL / D0))
      (stp (x * j) (x * cJ + cL) D0 (stp (x * j) (x * cJ + cL) D0
        (stp (x * j) (x * cJ + cL) D0 1)))
      n q c τ ν := by
  simp only [fin0d, Bool.and_eq_true, decide_eq_true_eq] at h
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
  refine fin3d_sound h ?_ ?_ hn1 hn2 hc1 hc2 ?_ ?_ hτ0 hτ hν0 hν
  · simp only [stepHi_cast]; exact s1.1
  · simp only [stepHi_cast]; push_cast; exact t3.1
  · push_cast; exact den3_le hq0 hq
  · push_cast; exact kc3_le hq0 hq hq1

/-- `RefutesDeg3` with `(y, v)`, `K₀`, `q` explicit. -/
def RefGD (K q u t w z y v : ℝ) : Prop :=
  ConclD (stp (slope u w y * slope u w v) (slope u w y * icpt u w v y + icpt u w y v) (y * z)
        (slope u w y ^ 2 + (slope u w y + 1) * icpt u w y v / (y * z)))
    (stp (slope u w y * slope u w v) (slope u w y * icpt u w v y + icpt u w y v) (y * z)
      (stp (slope u w y * slope u w v) (slope u w y * icpt u w v y + icpt u w y v) (y * z)
        (stp (slope u w y * slope u w v) (slope u w y * icpt u w v y + icpt u w y v) (y * z)
          1)))
    (y * z / (K * (1 - w))) q
    (((y - 3 * u) * v * z + 2 * v ^ 2 - u * (v - 1 + w)) / sig u t w ^ 2) (1 / z)
    (v / sig u t w)

theorem refutesD_true {K q u t w z : ℝ} (h : RefGD K q u t w z t 1) :
    RefutesDeg3 K q true u t w z := h

theorem refutesD_false {K q u t w z : ℝ} (h : RefGD K q u t w z 1 t) :
    RefutesDeg3 K q false u t w z := h

theorem main_sound4 {K qh ul uh tl th wl wh zl zh yl yh vl vh : ℚ}
    (h : mainCheck4 K qh ul uh tl th wl wh zl zh yl yh vl vh = true) (hK : (0 : ℝ) < K)
    {u t w z y v : ℝ}
    (hD : Dom u t w z)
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

theorem checkBox4_sound {K : ℚ} (hK : (0 : ℝ) < K) {side : Bool} {b : Box}
    (h : checkBox4 K side b = true) {u t w z : ℝ}
    (hb : InBox b u t w z) (hD : Dom u t w z) (hc : cLow side u t w z ≤ 1) :
    Refutes3 K (qFull u t w) side u t w z ∨ RefutesDeg3 K (qFull u t w) side u t w z := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := hb
  have hw : w ≤ ((if b.wh ≤ 1 - 4 * b.ul then b.wh else 1 - 4 * b.ul : ℚ) : ℝ) := by
    split_ifs
    · exact h6
    · push_cast; linarith [hD.w_u]
  have hz : ((if 2 - b.uh ≤ b.zl then b.zl else 2 - b.uh : ℚ) : ℝ) ≤ z := by
    split_ifs
    · exact h7
    · push_cast; linarith [hD.z_ge]
  unfold checkBox4 at h
  generalize (if b.wh ≤ 1 - 4 * b.ul then b.wh else 1 - 4 * b.ul : ℚ) = wh at h hw
  generalize (if 2 - b.uh ≤ b.zl then b.zl else 2 - b.uh : ℚ) = zl at h hz
  simp only [checkC4, Bool.or_eq_true, decide_eq_true_eq] at h
  rcases h with (h | h) | h
  · exfalso
    have : (wh : ℝ) < b.wl := by exact_mod_cast h
    linarith
  · exfalso
    have : (b.zh : ℝ) < zl := by exact_mod_cast h
    linarith
  have htl : (1 : ℝ) ≤ b.tl := by
    cases side <;>
    · simp only [mainCheck4, Bool.and_eq_true, decide_eq_true_eq, ite_true, Bool.false_eq_true,
        ite_false] at h
      exact_mod_cast h.1.1.1.1.2
  have hq : ((2 + b.th - b.wl - 3 * b.ul : ℚ) : ℝ) ≥ sig u t w →
      0 < qFull u t w ∧ qFull u t w ≤ ((1 - mQ b.tl / (2 + b.th - b.wl - 3 * b.ul) : ℚ) : ℝ) ∧
        ((1 - mQ b.tl / (2 + b.th - b.wl - 3 * b.ul) : ℚ) : ℝ) ≤ 1 :=
    fun hσ => qFull_bounds hD htl h3 hσ
  have hσt : t < sig u t w := by unfold sig; linarith [hD.w_u, hD.u_pos]
  have hσ1 : 1 < sig u t w := by unfold sig; linarith [hD.w_u, hD.u_pos, hD.t_ge]
  cases side
  · simp only [Bool.false_eq_true, ite_false] at h
    exact (main_sound4 (y := 1) (v := t) h hK hD h1 h2 h3 h4 h5 hw hz h8 (by simp) (by simp)
      h3 h4 (by simp) htl hc hq hσt).imp refutes3_false refutesD_false
  · simp only [ite_true] at h
    exact (main_sound4 (y := t) (v := 1) h hK hD h1 h2 h3 h4 h5 hw hz h8 h3 h4 (by simp)
      (by simp) htl (by simp) hc hq hσ1).imp refutes3_true refutesD_true

theorem cover4_sound {K : ℚ} (hK : (0 : ℝ) < K) {side : Bool} :
    ∀ (n : ℕ) (b : Box), cover4 K side n b = true →
    ∀ {u t w z : ℝ}, InBox b u t w z → Dom u t w z → cLow side u t w z ≤ 1 →
      Refutes3 K (qFull u t w) side u t w z ∨ RefutesDeg3 K (qFull u t w) side u t w z
  | 0, b, h, u, t, w, z, hb, hD, hc => checkBox4_sound hK h hb hD hc
  | n + 1, b, h, u, t, w, z, hb, hD, hc => by
    simp only [cover4, Bool.or_eq_true, Bool.and_eq_true] at h
    rcases h with h | ⟨hl, hr⟩
    · exact checkBox4_sound hK h hb hD hc
    · rcases split_cover hb with h' | h'
      · exact cover4_sound hK n _ hl h' hD hc
      · exact cover4_sound hK n _ hr h' hD hc

/-- soundness of the whole computation for a rational constant `K`. -/
theorem certFor4_of_cover {K : ℚ} (hK : 0 < K) (n : ℕ)
    (h : cover4 K true n root = true ∧ cover4 K false n root = true) :
    CertFor4 (K : ℝ) qFull := by
  have hK' : (0 : ℝ) < K := by exact_mod_cast hK
  intro side u t w z hD hc
  cases side
  · exact cover4_sound hK' n root h.2 (root_mem hD) hD hc
  · exact cover4_sound hK' n root h.1 (root_mem hD) hD hc

theorem cover4_step {K : ℚ} {side : Bool} {n : ℕ} {b : Box}
    (hl : cover4 K side n (splitL b) = true) (hr : cover4 K side n (splitR b) = true) :
    cover4 K side (n + 1) b = true := by
  simp only [cover4, hl, hr, Bool.and_self, Bool.or_true]


/-! ## The computations

To keep the kernel's memory bounded, each computation is cut along the bisection tree into
sub-boxes carrying at most 24 terminal boxes each (693 pieces in all); every piece is evaluated
by the kernel (`decide +kernel`) in its own theorem and the pieces are glued by `cover4_step`
(machine-generated block; fuel 50 at the root).  Terminal boxes: K₀ = 230: 7892 + 1160. -/

theorem cov230_t_LLLLLLLLLLLLL : cover4 230 true 37 (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL root))))))))))))) = true := by decide +kernel
theorem cov230_t_LLLLLLLLLLLLR : cover4 230 true 37 (splitR (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL root))))))))))))) = true := by decide +kernel
theorem cov230_t_LLLLLLLLLLLL : cover4 230 true 38 (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL root)))))))))))) = true :=
  cover4_step cov230_t_LLLLLLLLLLLLL cov230_t_LLLLLLLLLLLLR
theorem cov230_t_LLLLLLLLLLLR : cover4 230 true 38 (splitR (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL root)))))))))))) = true := by decide +kernel
theorem cov230_t_LLLLLLLLLLL : cover4 230 true 39 (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL root))))))))))) = true :=
  cover4_step cov230_t_LLLLLLLLLLLL cov230_t_LLLLLLLLLLLR
theorem cov230_t_LLLLLLLLLLR : cover4 230 true 39 (splitR (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL root))))))))))) = true := by decide +kernel
theorem cov230_t_LLLLLLLLLL : cover4 230 true 40 (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL root)))))))))) = true :=
  cover4_step cov230_t_LLLLLLLLLLL cov230_t_LLLLLLLLLLR
theorem cov230_t_LLLLLLLLLRLLLL : cover4 230 true 36 (splitL (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL root)))))))))))))) = true := by decide +kernel
theorem cov230_t_LLLLLLLLLRLLLRLLL : cover4 230 true 33 (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL root))))))))))))))))) = true := by decide +kernel
theorem cov230_t_LLLLLLLLLRLLLRLLR : cover4 230 true 33 (splitR (splitL (splitL (splitR (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL root))))))))))))))))) = true := by decide +kernel
theorem cov230_t_LLLLLLLLLRLLLRLL : cover4 230 true 34 (splitL (splitL (splitR (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL root)))))))))))))))) = true :=
  cover4_step cov230_t_LLLLLLLLLRLLLRLLL cov230_t_LLLLLLLLLRLLLRLLR
theorem cov230_t_LLLLLLLLLRLLLRLR : cover4 230 true 34 (splitR (splitL (splitR (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL root)))))))))))))))) = true := by decide +kernel
theorem cov230_t_LLLLLLLLLRLLLRL : cover4 230 true 35 (splitL (splitR (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL root))))))))))))))) = true :=
  cover4_step cov230_t_LLLLLLLLLRLLLRLL cov230_t_LLLLLLLLLRLLLRLR
theorem cov230_t_LLLLLLLLLRLLLRR : cover4 230 true 35 (splitR (splitR (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL root))))))))))))))) = true := by decide +kernel
theorem cov230_t_LLLLLLLLLRLLLR : cover4 230 true 36 (splitR (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL root)))))))))))))) = true :=
  cover4_step cov230_t_LLLLLLLLLRLLLRL cov230_t_LLLLLLLLLRLLLRR
theorem cov230_t_LLLLLLLLLRLLL : cover4 230 true 37 (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL root))))))))))))) = true :=
  cover4_step cov230_t_LLLLLLLLLRLLLL cov230_t_LLLLLLLLLRLLLR
theorem cov230_t_LLLLLLLLLRLLRLL : cover4 230 true 35 (splitL (splitL (splitR (splitL (splitL (splitR (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL root))))))))))))))) = true := by decide +kernel
theorem cov230_t_LLLLLLLLLRLLRLR : cover4 230 true 35 (splitR (splitL (splitR (splitL (splitL (splitR (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL root))))))))))))))) = true := by decide +kernel
theorem cov230_t_LLLLLLLLLRLLRL : cover4 230 true 36 (splitL (splitR (splitL (splitL (splitR (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL root)))))))))))))) = true :=
  cover4_step cov230_t_LLLLLLLLLRLLRLL cov230_t_LLLLLLLLLRLLRLR
theorem cov230_t_LLLLLLLLLRLLRRLL : cover4 230 true 34 (splitL (splitL (splitR (splitR (splitL (splitL (splitR (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL root)))))))))))))))) = true := by decide +kernel
theorem cov230_t_LLLLLLLLLRLLRRLR : cover4 230 true 34 (splitR (splitL (splitR (splitR (splitL (splitL (splitR (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL root)))))))))))))))) = true := by decide +kernel
theorem cov230_t_LLLLLLLLLRLLRRL : cover4 230 true 35 (splitL (splitR (splitR (splitL (splitL (splitR (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL root))))))))))))))) = true :=
  cover4_step cov230_t_LLLLLLLLLRLLRRLL cov230_t_LLLLLLLLLRLLRRLR
theorem cov230_t_LLLLLLLLLRLLRRR : cover4 230 true 35 (splitR (splitR (splitR (splitL (splitL (splitR (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL root))))))))))))))) = true := by decide +kernel
theorem cov230_t_LLLLLLLLLRLLRR : cover4 230 true 36 (splitR (splitR (splitL (splitL (splitR (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL root)))))))))))))) = true :=
  cover4_step cov230_t_LLLLLLLLLRLLRRL cov230_t_LLLLLLLLLRLLRRR
theorem cov230_t_LLLLLLLLLRLLR : cover4 230 true 37 (splitR (splitL (splitL (splitR (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL root))))))))))))) = true :=
  cover4_step cov230_t_LLLLLLLLLRLLRL cov230_t_LLLLLLLLLRLLRR
theorem cov230_t_LLLLLLLLLRLL : cover4 230 true 38 (splitL (splitL (splitR (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL root)))))))))))) = true :=
  cover4_step cov230_t_LLLLLLLLLRLLL cov230_t_LLLLLLLLLRLLR
theorem cov230_t_LLLLLLLLLRLR : cover4 230 true 38 (splitR (splitL (splitR (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL root)))))))))))) = true := by decide +kernel
theorem cov230_t_LLLLLLLLLRL : cover4 230 true 39 (splitL (splitR (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL root))))))))))) = true :=
  cover4_step cov230_t_LLLLLLLLLRLL cov230_t_LLLLLLLLLRLR
theorem cov230_t_LLLLLLLLLRR : cover4 230 true 39 (splitR (splitR (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL root))))))))))) = true := by decide +kernel
theorem cov230_t_LLLLLLLLLR : cover4 230 true 40 (splitR (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL root)))))))))) = true :=
  cover4_step cov230_t_LLLLLLLLLRL cov230_t_LLLLLLLLLRR
theorem cov230_t_LLLLLLLLL : cover4 230 true 41 (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL root))))))))) = true :=
  cover4_step cov230_t_LLLLLLLLLL cov230_t_LLLLLLLLLR
theorem cov230_t_LLLLLLLLRLLLL : cover4 230 true 37 (splitL (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL root))))))))))))) = true := by decide +kernel
theorem cov230_t_LLLLLLLLRLLLR : cover4 230 true 37 (splitR (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL root))))))))))))) = true := by decide +kernel
theorem cov230_t_LLLLLLLLRLLL : cover4 230 true 38 (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL root)))))))))))) = true :=
  cover4_step cov230_t_LLLLLLLLRLLLL cov230_t_LLLLLLLLRLLLR
theorem cov230_t_LLLLLLLLRLLR : cover4 230 true 38 (splitR (splitL (splitL (splitR (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL root)))))))))))) = true := by decide +kernel
theorem cov230_t_LLLLLLLLRLL : cover4 230 true 39 (splitL (splitL (splitR (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL root))))))))))) = true :=
  cover4_step cov230_t_LLLLLLLLRLLL cov230_t_LLLLLLLLRLLR
theorem cov230_t_LLLLLLLLRLR : cover4 230 true 39 (splitR (splitL (splitR (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL root))))))))))) = true := by decide +kernel
theorem cov230_t_LLLLLLLLRL : cover4 230 true 40 (splitL (splitR (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL root)))))))))) = true :=
  cover4_step cov230_t_LLLLLLLLRLL cov230_t_LLLLLLLLRLR
theorem cov230_t_LLLLLLLLRRLLLLL : cover4 230 true 35 (splitL (splitL (splitL (splitL (splitL (splitR (splitR (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL root))))))))))))))) = true := by decide +kernel
theorem cov230_t_LLLLLLLLRRLLLLR : cover4 230 true 35 (splitR (splitL (splitL (splitL (splitL (splitR (splitR (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL root))))))))))))))) = true := by decide +kernel
theorem cov230_t_LLLLLLLLRRLLLL : cover4 230 true 36 (splitL (splitL (splitL (splitL (splitR (splitR (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL root)))))))))))))) = true :=
  cover4_step cov230_t_LLLLLLLLRRLLLLL cov230_t_LLLLLLLLRRLLLLR
theorem cov230_t_LLLLLLLLRRLLLRLLL : cover4 230 true 33 (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitR (splitR (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL root))))))))))))))))) = true := by decide +kernel
theorem cov230_t_LLLLLLLLRRLLLRLLR : cover4 230 true 33 (splitR (splitL (splitL (splitR (splitL (splitL (splitL (splitR (splitR (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL root))))))))))))))))) = true := by decide +kernel
theorem cov230_t_LLLLLLLLRRLLLRLL : cover4 230 true 34 (splitL (splitL (splitR (splitL (splitL (splitL (splitR (splitR (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL root)))))))))))))))) = true :=
  cover4_step cov230_t_LLLLLLLLRRLLLRLLL cov230_t_LLLLLLLLRRLLLRLLR
theorem cov230_t_LLLLLLLLRRLLLRLR : cover4 230 true 34 (splitR (splitL (splitR (splitL (splitL (splitL (splitR (splitR (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL root)))))))))))))))) = true := by decide +kernel
theorem cov230_t_LLLLLLLLRRLLLRL : cover4 230 true 35 (splitL (splitR (splitL (splitL (splitL (splitR (splitR (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL root))))))))))))))) = true :=
  cover4_step cov230_t_LLLLLLLLRRLLLRLL cov230_t_LLLLLLLLRRLLLRLR
theorem cov230_t_LLLLLLLLRRLLLRR : cover4 230 true 35 (splitR (splitR (splitL (splitL (splitL (splitR (splitR (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL root))))))))))))))) = true := by decide +kernel
theorem cov230_t_LLLLLLLLRRLLLR : cover4 230 true 36 (splitR (splitL (splitL (splitL (splitR (splitR (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL root)))))))))))))) = true :=
  cover4_step cov230_t_LLLLLLLLRRLLLRL cov230_t_LLLLLLLLRRLLLRR
theorem cov230_t_LLLLLLLLRRLLL : cover4 230 true 37 (splitL (splitL (splitL (splitR (splitR (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL root))))))))))))) = true :=
  cover4_step cov230_t_LLLLLLLLRRLLLL cov230_t_LLLLLLLLRRLLLR
theorem cov230_t_LLLLLLLLRRLLRLLL : cover4 230 true 34 (splitL (splitL (splitL (splitR (splitL (splitL (splitR (splitR (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL root)))))))))))))))) = true := by decide +kernel
theorem cov230_t_LLLLLLLLRRLLRLLR : cover4 230 true 34 (splitR (splitL (splitL (splitR (splitL (splitL (splitR (splitR (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL root)))))))))))))))) = true := by decide +kernel
theorem cov230_t_LLLLLLLLRRLLRLL : cover4 230 true 35 (splitL (splitL (splitR (splitL (splitL (splitR (splitR (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL root))))))))))))))) = true :=
  cover4_step cov230_t_LLLLLLLLRRLLRLLL cov230_t_LLLLLLLLRRLLRLLR
theorem cov230_t_LLLLLLLLRRLLRLR : cover4 230 true 35 (splitR (splitL (splitR (splitL (splitL (splitR (splitR (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL root))))))))))))))) = true := by decide +kernel
theorem cov230_t_LLLLLLLLRRLLRL : cover4 230 true 36 (splitL (splitR (splitL (splitL (splitR (splitR (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL root)))))))))))))) = true :=
  cover4_step cov230_t_LLLLLLLLRRLLRLL cov230_t_LLLLLLLLRRLLRLR
theorem cov230_t_LLLLLLLLRRLLRRLLL : cover4 230 true 33 (splitL (splitL (splitL (splitR (splitR (splitL (splitL (splitR (splitR (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL root))))))))))))))))) = true := by decide +kernel
theorem cov230_t_LLLLLLLLRRLLRRLLR : cover4 230 true 33 (splitR (splitL (splitL (splitR (splitR (splitL (splitL (splitR (splitR (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL root))))))))))))))))) = true := by decide +kernel
theorem cov230_t_LLLLLLLLRRLLRRLL : cover4 230 true 34 (splitL (splitL (splitR (splitR (splitL (splitL (splitR (splitR (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL root)))))))))))))))) = true :=
  cover4_step cov230_t_LLLLLLLLRRLLRRLLL cov230_t_LLLLLLLLRRLLRRLLR
theorem cov230_t_LLLLLLLLRRLLRRLR : cover4 230 true 34 (splitR (splitL (splitR (splitR (splitL (splitL (splitR (splitR (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL root)))))))))))))))) = true := by decide +kernel
theorem cov230_t_LLLLLLLLRRLLRRL : cover4 230 true 35 (splitL (splitR (splitR (splitL (splitL (splitR (splitR (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL root))))))))))))))) = true :=
  cover4_step cov230_t_LLLLLLLLRRLLRRLL cov230_t_LLLLLLLLRRLLRRLR
theorem cov230_t_LLLLLLLLRRLLRRR : cover4 230 true 35 (splitR (splitR (splitR (splitL (splitL (splitR (splitR (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL root))))))))))))))) = true := by decide +kernel
theorem cov230_t_LLLLLLLLRRLLRR : cover4 230 true 36 (splitR (splitR (splitL (splitL (splitR (splitR (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL root)))))))))))))) = true :=
  cover4_step cov230_t_LLLLLLLLRRLLRRL cov230_t_LLLLLLLLRRLLRRR
theorem cov230_t_LLLLLLLLRRLLR : cover4 230 true 37 (splitR (splitL (splitL (splitR (splitR (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL root))))))))))))) = true :=
  cover4_step cov230_t_LLLLLLLLRRLLRL cov230_t_LLLLLLLLRRLLRR
theorem cov230_t_LLLLLLLLRRLL : cover4 230 true 38 (splitL (splitL (splitR (splitR (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL root)))))))))))) = true :=
  cover4_step cov230_t_LLLLLLLLRRLLL cov230_t_LLLLLLLLRRLLR
theorem cov230_t_LLLLLLLLRRLR : cover4 230 true 38 (splitR (splitL (splitR (splitR (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL root)))))))))))) = true := by decide +kernel
theorem cov230_t_LLLLLLLLRRL : cover4 230 true 39 (splitL (splitR (splitR (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL root))))))))))) = true :=
  cover4_step cov230_t_LLLLLLLLRRLL cov230_t_LLLLLLLLRRLR
theorem cov230_t_LLLLLLLLRRR : cover4 230 true 39 (splitR (splitR (splitR (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL root))))))))))) = true := by decide +kernel
theorem cov230_t_LLLLLLLLRR : cover4 230 true 40 (splitR (splitR (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL root)))))))))) = true :=
  cover4_step cov230_t_LLLLLLLLRRL cov230_t_LLLLLLLLRRR
theorem cov230_t_LLLLLLLLR : cover4 230 true 41 (splitR (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL root))))))))) = true :=
  cover4_step cov230_t_LLLLLLLLRL cov230_t_LLLLLLLLRR
theorem cov230_t_LLLLLLLL : cover4 230 true 42 (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL root)))))))) = true :=
  cover4_step cov230_t_LLLLLLLLL cov230_t_LLLLLLLLR
theorem cov230_t_LLLLLLLR : cover4 230 true 42 (splitR (splitL (splitL (splitL (splitL (splitL (splitL (splitL root)))))))) = true := by decide +kernel
theorem cov230_t_LLLLLLL : cover4 230 true 43 (splitL (splitL (splitL (splitL (splitL (splitL (splitL root))))))) = true :=
  cover4_step cov230_t_LLLLLLLL cov230_t_LLLLLLLR
theorem cov230_t_LLLLLLRL : cover4 230 true 42 (splitL (splitR (splitL (splitL (splitL (splitL (splitL (splitL root)))))))) = true := by decide +kernel
theorem cov230_t_LLLLLLRR : cover4 230 true 42 (splitR (splitR (splitL (splitL (splitL (splitL (splitL (splitL root)))))))) = true := by decide +kernel
theorem cov230_t_LLLLLLR : cover4 230 true 43 (splitR (splitL (splitL (splitL (splitL (splitL (splitL root))))))) = true :=
  cover4_step cov230_t_LLLLLLRL cov230_t_LLLLLLRR
theorem cov230_t_LLLLLL : cover4 230 true 44 (splitL (splitL (splitL (splitL (splitL (splitL root)))))) = true :=
  cover4_step cov230_t_LLLLLLL cov230_t_LLLLLLR
theorem cov230_t_LLLLLRLLLLLLLLLLL : cover4 230 true 33 (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitL (splitL root))))))))))))))))) = true := by decide +kernel
theorem cov230_t_LLLLLRLLLLLLLLLLR : cover4 230 true 33 (splitR (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitL (splitL root))))))))))))))))) = true := by decide +kernel
theorem cov230_t_LLLLLRLLLLLLLLLL : cover4 230 true 34 (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitL (splitL root)))))))))))))))) = true :=
  cover4_step cov230_t_LLLLLRLLLLLLLLLLL cov230_t_LLLLLRLLLLLLLLLLR
theorem cov230_t_LLLLLRLLLLLLLLLR : cover4 230 true 34 (splitR (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitL (splitL root)))))))))))))))) = true := by decide +kernel
theorem cov230_t_LLLLLRLLLLLLLLL : cover4 230 true 35 (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitL (splitL root))))))))))))))) = true :=
  cover4_step cov230_t_LLLLLRLLLLLLLLLL cov230_t_LLLLLRLLLLLLLLLR
theorem cov230_t_LLLLLRLLLLLLLLR : cover4 230 true 35 (splitR (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitL (splitL root))))))))))))))) = true := by decide +kernel
theorem cov230_t_LLLLLRLLLLLLLL : cover4 230 true 36 (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitL (splitL root)))))))))))))) = true :=
  cover4_step cov230_t_LLLLLRLLLLLLLLL cov230_t_LLLLLRLLLLLLLLR
theorem cov230_t_LLLLLRLLLLLLLRL : cover4 230 true 35 (splitL (splitR (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitL (splitL root))))))))))))))) = true := by decide +kernel
theorem cov230_t_LLLLLRLLLLLLLRR : cover4 230 true 35 (splitR (splitR (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitL (splitL root))))))))))))))) = true := by decide +kernel
theorem cov230_t_LLLLLRLLLLLLLR : cover4 230 true 36 (splitR (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitL (splitL root)))))))))))))) = true :=
  cover4_step cov230_t_LLLLLRLLLLLLLRL cov230_t_LLLLLRLLLLLLLRR
theorem cov230_t_LLLLLRLLLLLLL : cover4 230 true 37 (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitL (splitL root))))))))))))) = true :=
  cover4_step cov230_t_LLLLLRLLLLLLLL cov230_t_LLLLLRLLLLLLLR
theorem cov230_t_LLLLLRLLLLLLRLL : cover4 230 true 35 (splitL (splitL (splitR (splitL (splitL (splitL (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitL (splitL root))))))))))))))) = true := by decide +kernel
theorem cov230_t_LLLLLRLLLLLLRLR : cover4 230 true 35 (splitR (splitL (splitR (splitL (splitL (splitL (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitL (splitL root))))))))))))))) = true := by decide +kernel
theorem cov230_t_LLLLLRLLLLLLRL : cover4 230 true 36 (splitL (splitR (splitL (splitL (splitL (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitL (splitL root)))))))))))))) = true :=
  cover4_step cov230_t_LLLLLRLLLLLLRLL cov230_t_LLLLLRLLLLLLRLR
theorem cov230_t_LLLLLRLLLLLLRR : cover4 230 true 36 (splitR (splitR (splitL (splitL (splitL (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitL (splitL root)))))))))))))) = true := by decide +kernel
theorem cov230_t_LLLLLRLLLLLLR : cover4 230 true 37 (splitR (splitL (splitL (splitL (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitL (splitL root))))))))))))) = true :=
  cover4_step cov230_t_LLLLLRLLLLLLRL cov230_t_LLLLLRLLLLLLRR
theorem cov230_t_LLLLLRLLLLLL : cover4 230 true 38 (splitL (splitL (splitL (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitL (splitL root)))))))))))) = true :=
  cover4_step cov230_t_LLLLLRLLLLLLL cov230_t_LLLLLRLLLLLLR
theorem cov230_t_LLLLLRLLLLLR : cover4 230 true 38 (splitR (splitL (splitL (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitL (splitL root)))))))))))) = true := by decide +kernel
theorem cov230_t_LLLLLRLLLLL : cover4 230 true 39 (splitL (splitL (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitL (splitL root))))))))))) = true :=
  cover4_step cov230_t_LLLLLRLLLLLL cov230_t_LLLLLRLLLLLR
theorem cov230_t_LLLLLRLLLLR : cover4 230 true 39 (splitR (splitL (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitL (splitL root))))))))))) = true := by decide +kernel
theorem cov230_t_LLLLLRLLLL : cover4 230 true 40 (splitL (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitL (splitL root)))))))))) = true :=
  cover4_step cov230_t_LLLLLRLLLLL cov230_t_LLLLLRLLLLR
theorem cov230_t_LLLLLRLLLRLLLL : cover4 230 true 36 (splitL (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitL (splitL root)))))))))))))) = true := by decide +kernel
theorem cov230_t_LLLLLRLLLRLLLR : cover4 230 true 36 (splitR (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitL (splitL root)))))))))))))) = true := by decide +kernel
theorem cov230_t_LLLLLRLLLRLLL : cover4 230 true 37 (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitL (splitL root))))))))))))) = true :=
  cover4_step cov230_t_LLLLLRLLLRLLLL cov230_t_LLLLLRLLLRLLLR
theorem cov230_t_LLLLLRLLLRLLRL : cover4 230 true 36 (splitL (splitR (splitL (splitL (splitR (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitL (splitL root)))))))))))))) = true := by decide +kernel
theorem cov230_t_LLLLLRLLLRLLRR : cover4 230 true 36 (splitR (splitR (splitL (splitL (splitR (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitL (splitL root)))))))))))))) = true := by decide +kernel
theorem cov230_t_LLLLLRLLLRLLR : cover4 230 true 37 (splitR (splitL (splitL (splitR (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitL (splitL root))))))))))))) = true :=
  cover4_step cov230_t_LLLLLRLLLRLLRL cov230_t_LLLLLRLLLRLLRR
theorem cov230_t_LLLLLRLLLRLL : cover4 230 true 38 (splitL (splitL (splitR (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitL (splitL root)))))))))))) = true :=
  cover4_step cov230_t_LLLLLRLLLRLLL cov230_t_LLLLLRLLLRLLR
theorem cov230_t_LLLLLRLLLRLR : cover4 230 true 38 (splitR (splitL (splitR (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitL (splitL root)))))))))))) = true := by decide +kernel
theorem cov230_t_LLLLLRLLLRL : cover4 230 true 39 (splitL (splitR (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitL (splitL root))))))))))) = true :=
  cover4_step cov230_t_LLLLLRLLLRLL cov230_t_LLLLLRLLLRLR
theorem cov230_t_LLLLLRLLLRR : cover4 230 true 39 (splitR (splitR (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitL (splitL root))))))))))) = true := by decide +kernel
theorem cov230_t_LLLLLRLLLR : cover4 230 true 40 (splitR (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitL (splitL root)))))))))) = true :=
  cover4_step cov230_t_LLLLLRLLLRL cov230_t_LLLLLRLLLRR
theorem cov230_t_LLLLLRLLL : cover4 230 true 41 (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitL (splitL root))))))))) = true :=
  cover4_step cov230_t_LLLLLRLLLL cov230_t_LLLLLRLLLR
theorem cov230_t_LLLLLRLLRLLLLLL : cover4 230 true 35 (splitL (splitL (splitL (splitL (splitL (splitL (splitR (splitL (splitL (splitR (splitL (splitL (splitL (splitL (splitL root))))))))))))))) = true := by decide +kernel
theorem cov230_t_LLLLLRLLRLLLLLR : cover4 230 true 35 (splitR (splitL (splitL (splitL (splitL (splitL (splitR (splitL (splitL (splitR (splitL (splitL (splitL (splitL (splitL root))))))))))))))) = true := by decide +kernel
theorem cov230_t_LLLLLRLLRLLLLL : cover4 230 true 36 (splitL (splitL (splitL (splitL (splitL (splitR (splitL (splitL (splitR (splitL (splitL (splitL (splitL (splitL root)))))))))))))) = true :=
  cover4_step cov230_t_LLLLLRLLRLLLLLL cov230_t_LLLLLRLLRLLLLLR
theorem cov230_t_LLLLLRLLRLLLLR : cover4 230 true 36 (splitR (splitL (splitL (splitL (splitL (splitR (splitL (splitL (splitR (splitL (splitL (splitL (splitL (splitL root)))))))))))))) = true := by decide +kernel
theorem cov230_t_LLLLLRLLRLLLL : cover4 230 true 37 (splitL (splitL (splitL (splitL (splitR (splitL (splitL (splitR (splitL (splitL (splitL (splitL (splitL root))))))))))))) = true :=
  cover4_step cov230_t_LLLLLRLLRLLLLL cov230_t_LLLLLRLLRLLLLR
theorem cov230_t_LLLLLRLLRLLLRLLL : cover4 230 true 34 (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitR (splitL (splitL (splitR (splitL (splitL (splitL (splitL (splitL root)))))))))))))))) = true := by decide +kernel
theorem cov230_t_LLLLLRLLRLLLRLLR : cover4 230 true 34 (splitR (splitL (splitL (splitR (splitL (splitL (splitL (splitR (splitL (splitL (splitR (splitL (splitL (splitL (splitL (splitL root)))))))))))))))) = true := by decide +kernel
theorem cov230_t_LLLLLRLLRLLLRLL : cover4 230 true 35 (splitL (splitL (splitR (splitL (splitL (splitL (splitR (splitL (splitL (splitR (splitL (splitL (splitL (splitL (splitL root))))))))))))))) = true :=
  cover4_step cov230_t_LLLLLRLLRLLLRLLL cov230_t_LLLLLRLLRLLLRLLR
theorem cov230_t_LLLLLRLLRLLLRLR : cover4 230 true 35 (splitR (splitL (splitR (splitL (splitL (splitL (splitR (splitL (splitL (splitR (splitL (splitL (splitL (splitL (splitL root))))))))))))))) = true := by decide +kernel
theorem cov230_t_LLLLLRLLRLLLRL : cover4 230 true 36 (splitL (splitR (splitL (splitL (splitL (splitR (splitL (splitL (splitR (splitL (splitL (splitL (splitL (splitL root)))))))))))))) = true :=
  cover4_step cov230_t_LLLLLRLLRLLLRLL cov230_t_LLLLLRLLRLLLRLR
theorem cov230_t_LLLLLRLLRLLLRR : cover4 230 true 36 (splitR (splitR (splitL (splitL (splitL (splitR (splitL (splitL (splitR (splitL (splitL (splitL (splitL (splitL root)))))))))))))) = true := by decide +kernel
theorem cov230_t_LLLLLRLLRLLLR : cover4 230 true 37 (splitR (splitL (splitL (splitL (splitR (splitL (splitL (splitR (splitL (splitL (splitL (splitL (splitL root))))))))))))) = true :=
  cover4_step cov230_t_LLLLLRLLRLLLRL cov230_t_LLLLLRLLRLLLRR
theorem cov230_t_LLLLLRLLRLLL : cover4 230 true 38 (splitL (splitL (splitL (splitR (splitL (splitL (splitR (splitL (splitL (splitL (splitL (splitL root)))))))))))) = true :=
  cover4_step cov230_t_LLLLLRLLRLLLL cov230_t_LLLLLRLLRLLLR
theorem cov230_t_LLLLLRLLRLLR : cover4 230 true 38 (splitR (splitL (splitL (splitR (splitL (splitL (splitR (splitL (splitL (splitL (splitL (splitL root)))))))))))) = true := by decide +kernel
theorem cov230_t_LLLLLRLLRLL : cover4 230 true 39 (splitL (splitL (splitR (splitL (splitL (splitR (splitL (splitL (splitL (splitL (splitL root))))))))))) = true :=
  cover4_step cov230_t_LLLLLRLLRLLL cov230_t_LLLLLRLLRLLR
theorem cov230_t_LLLLLRLLRLR : cover4 230 true 39 (splitR (splitL (splitR (splitL (splitL (splitR (splitL (splitL (splitL (splitL (splitL root))))))))))) = true := by decide +kernel
theorem cov230_t_LLLLLRLLRL : cover4 230 true 40 (splitL (splitR (splitL (splitL (splitR (splitL (splitL (splitL (splitL (splitL root)))))))))) = true :=
  cover4_step cov230_t_LLLLLRLLRLL cov230_t_LLLLLRLLRLR
theorem cov230_t_LLLLLRLLRRLLL : cover4 230 true 37 (splitL (splitL (splitL (splitR (splitR (splitL (splitL (splitR (splitL (splitL (splitL (splitL (splitL root))))))))))))) = true := by decide +kernel
theorem cov230_t_LLLLLRLLRRLLR : cover4 230 true 37 (splitR (splitL (splitL (splitR (splitR (splitL (splitL (splitR (splitL (splitL (splitL (splitL (splitL root))))))))))))) = true := by decide +kernel
theorem cov230_t_LLLLLRLLRRLL : cover4 230 true 38 (splitL (splitL (splitR (splitR (splitL (splitL (splitR (splitL (splitL (splitL (splitL (splitL root)))))))))))) = true :=
  cover4_step cov230_t_LLLLLRLLRRLLL cov230_t_LLLLLRLLRRLLR
theorem cov230_t_LLLLLRLLRRLR : cover4 230 true 38 (splitR (splitL (splitR (splitR (splitL (splitL (splitR (splitL (splitL (splitL (splitL (splitL root)))))))))))) = true := by decide +kernel
theorem cov230_t_LLLLLRLLRRL : cover4 230 true 39 (splitL (splitR (splitR (splitL (splitL (splitR (splitL (splitL (splitL (splitL (splitL root))))))))))) = true :=
  cover4_step cov230_t_LLLLLRLLRRLL cov230_t_LLLLLRLLRRLR
theorem cov230_t_LLLLLRLLRRR : cover4 230 true 39 (splitR (splitR (splitR (splitL (splitL (splitR (splitL (splitL (splitL (splitL (splitL root))))))))))) = true := by decide +kernel
theorem cov230_t_LLLLLRLLRR : cover4 230 true 40 (splitR (splitR (splitL (splitL (splitR (splitL (splitL (splitL (splitL (splitL root)))))))))) = true :=
  cover4_step cov230_t_LLLLLRLLRRL cov230_t_LLLLLRLLRRR
theorem cov230_t_LLLLLRLLR : cover4 230 true 41 (splitR (splitL (splitL (splitR (splitL (splitL (splitL (splitL (splitL root))))))))) = true :=
  cover4_step cov230_t_LLLLLRLLRL cov230_t_LLLLLRLLRR
theorem cov230_t_LLLLLRLL : cover4 230 true 42 (splitL (splitL (splitR (splitL (splitL (splitL (splitL (splitL root)))))))) = true :=
  cover4_step cov230_t_LLLLLRLLL cov230_t_LLLLLRLLR
theorem cov230_t_LLLLLRLR : cover4 230 true 42 (splitR (splitL (splitR (splitL (splitL (splitL (splitL (splitL root)))))))) = true := by decide +kernel
theorem cov230_t_LLLLLRL : cover4 230 true 43 (splitL (splitR (splitL (splitL (splitL (splitL (splitL root))))))) = true :=
  cover4_step cov230_t_LLLLLRLL cov230_t_LLLLLRLR
theorem cov230_t_LLLLLRRLL : cover4 230 true 41 (splitL (splitL (splitR (splitR (splitL (splitL (splitL (splitL (splitL root))))))))) = true := by decide +kernel
theorem cov230_t_LLLLLRRLR : cover4 230 true 41 (splitR (splitL (splitR (splitR (splitL (splitL (splitL (splitL (splitL root))))))))) = true := by decide +kernel
theorem cov230_t_LLLLLRRL : cover4 230 true 42 (splitL (splitR (splitR (splitL (splitL (splitL (splitL (splitL root)))))))) = true :=
  cover4_step cov230_t_LLLLLRRLL cov230_t_LLLLLRRLR
theorem cov230_t_LLLLLRRR : cover4 230 true 42 (splitR (splitR (splitR (splitL (splitL (splitL (splitL (splitL root)))))))) = true := by decide +kernel
theorem cov230_t_LLLLLRR : cover4 230 true 43 (splitR (splitR (splitL (splitL (splitL (splitL (splitL root))))))) = true :=
  cover4_step cov230_t_LLLLLRRL cov230_t_LLLLLRRR
theorem cov230_t_LLLLLR : cover4 230 true 44 (splitR (splitL (splitL (splitL (splitL (splitL root)))))) = true :=
  cover4_step cov230_t_LLLLLRL cov230_t_LLLLLRR
theorem cov230_t_LLLLL : cover4 230 true 45 (splitL (splitL (splitL (splitL (splitL root))))) = true :=
  cover4_step cov230_t_LLLLLL cov230_t_LLLLLR
theorem cov230_t_LLLLRLLLLLLLLL : cover4 230 true 36 (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitL root)))))))))))))) = true := by decide +kernel
theorem cov230_t_LLLLRLLLLLLLLR : cover4 230 true 36 (splitR (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitL root)))))))))))))) = true := by decide +kernel
theorem cov230_t_LLLLRLLLLLLLL : cover4 230 true 37 (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitL root))))))))))))) = true :=
  cover4_step cov230_t_LLLLRLLLLLLLLL cov230_t_LLLLRLLLLLLLLR
theorem cov230_t_LLLLRLLLLLLLRL : cover4 230 true 36 (splitL (splitR (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitL root)))))))))))))) = true := by decide +kernel
theorem cov230_t_LLLLRLLLLLLLRRL : cover4 230 true 35 (splitL (splitR (splitR (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitL root))))))))))))))) = true := by decide +kernel
theorem cov230_t_LLLLRLLLLLLLRRR : cover4 230 true 35 (splitR (splitR (splitR (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitL root))))))))))))))) = true := by decide +kernel
theorem cov230_t_LLLLRLLLLLLLRR : cover4 230 true 36 (splitR (splitR (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitL root)))))))))))))) = true :=
  cover4_step cov230_t_LLLLRLLLLLLLRRL cov230_t_LLLLRLLLLLLLRRR
theorem cov230_t_LLLLRLLLLLLLR : cover4 230 true 37 (splitR (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitL root))))))))))))) = true :=
  cover4_step cov230_t_LLLLRLLLLLLLRL cov230_t_LLLLRLLLLLLLRR
theorem cov230_t_LLLLRLLLLLLL : cover4 230 true 38 (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitL root)))))))))))) = true :=
  cover4_step cov230_t_LLLLRLLLLLLLL cov230_t_LLLLRLLLLLLLR
theorem cov230_t_LLLLRLLLLLLR : cover4 230 true 38 (splitR (splitL (splitL (splitL (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitL root)))))))))))) = true := by decide +kernel
theorem cov230_t_LLLLRLLLLLL : cover4 230 true 39 (splitL (splitL (splitL (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitL root))))))))))) = true :=
  cover4_step cov230_t_LLLLRLLLLLLL cov230_t_LLLLRLLLLLLR
theorem cov230_t_LLLLRLLLLLR : cover4 230 true 39 (splitR (splitL (splitL (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitL root))))))))))) = true := by decide +kernel
theorem cov230_t_LLLLRLLLLL : cover4 230 true 40 (splitL (splitL (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitL root)))))))))) = true :=
  cover4_step cov230_t_LLLLRLLLLLL cov230_t_LLLLRLLLLLR
theorem cov230_t_LLLLRLLLLRLLLLLLL : cover4 230 true 33 (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitL root))))))))))))))))) = true := by decide +kernel
theorem cov230_t_LLLLRLLLLRLLLLLLR : cover4 230 true 33 (splitR (splitL (splitL (splitL (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitL root))))))))))))))))) = true := by decide +kernel
theorem cov230_t_LLLLRLLLLRLLLLLL : cover4 230 true 34 (splitL (splitL (splitL (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitL root)))))))))))))))) = true :=
  cover4_step cov230_t_LLLLRLLLLRLLLLLLL cov230_t_LLLLRLLLLRLLLLLLR
theorem cov230_t_LLLLRLLLLRLLLLLR : cover4 230 true 34 (splitR (splitL (splitL (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitL root)))))))))))))))) = true := by decide +kernel
theorem cov230_t_LLLLRLLLLRLLLLL : cover4 230 true 35 (splitL (splitL (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitL root))))))))))))))) = true :=
  cover4_step cov230_t_LLLLRLLLLRLLLLLL cov230_t_LLLLRLLLLRLLLLLR
theorem cov230_t_LLLLRLLLLRLLLLR : cover4 230 true 35 (splitR (splitL (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitL root))))))))))))))) = true := by decide +kernel
theorem cov230_t_LLLLRLLLLRLLLL : cover4 230 true 36 (splitL (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitL root)))))))))))))) = true :=
  cover4_step cov230_t_LLLLRLLLLRLLLLL cov230_t_LLLLRLLLLRLLLLR
theorem cov230_t_LLLLRLLLLRLLLRLLL : cover4 230 true 33 (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitL root))))))))))))))))) = true := by decide +kernel
theorem cov230_t_LLLLRLLLLRLLLRLLR : cover4 230 true 33 (splitR (splitL (splitL (splitR (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitL root))))))))))))))))) = true := by decide +kernel
theorem cov230_t_LLLLRLLLLRLLLRLL : cover4 230 true 34 (splitL (splitL (splitR (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitL root)))))))))))))))) = true :=
  cover4_step cov230_t_LLLLRLLLLRLLLRLLL cov230_t_LLLLRLLLLRLLLRLLR
theorem cov230_t_LLLLRLLLLRLLLRLR : cover4 230 true 34 (splitR (splitL (splitR (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitL root)))))))))))))))) = true := by decide +kernel
theorem cov230_t_LLLLRLLLLRLLLRL : cover4 230 true 35 (splitL (splitR (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitL root))))))))))))))) = true :=
  cover4_step cov230_t_LLLLRLLLLRLLLRLL cov230_t_LLLLRLLLLRLLLRLR
theorem cov230_t_LLLLRLLLLRLLLRR : cover4 230 true 35 (splitR (splitR (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitL root))))))))))))))) = true := by decide +kernel
theorem cov230_t_LLLLRLLLLRLLLR : cover4 230 true 36 (splitR (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitL root)))))))))))))) = true :=
  cover4_step cov230_t_LLLLRLLLLRLLLRL cov230_t_LLLLRLLLLRLLLRR
theorem cov230_t_LLLLRLLLLRLLL : cover4 230 true 37 (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitL root))))))))))))) = true :=
  cover4_step cov230_t_LLLLRLLLLRLLLL cov230_t_LLLLRLLLLRLLLR
theorem cov230_t_LLLLRLLLLRLLRLLLL : cover4 230 true 33 (splitL (splitL (splitL (splitL (splitR (splitL (splitL (splitR (splitL (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitL root))))))))))))))))) = true := by decide +kernel
theorem cov230_t_LLLLRLLLLRLLRLLLR : cover4 230 true 33 (splitR (splitL (splitL (splitL (splitR (splitL (splitL (splitR (splitL (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitL root))))))))))))))))) = true := by decide +kernel
theorem cov230_t_LLLLRLLLLRLLRLLL : cover4 230 true 34 (splitL (splitL (splitL (splitR (splitL (splitL (splitR (splitL (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitL root)))))))))))))))) = true :=
  cover4_step cov230_t_LLLLRLLLLRLLRLLLL cov230_t_LLLLRLLLLRLLRLLLR
theorem cov230_t_LLLLRLLLLRLLRLLR : cover4 230 true 34 (splitR (splitL (splitL (splitR (splitL (splitL (splitR (splitL (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitL root)))))))))))))))) = true := by decide +kernel
theorem cov230_t_LLLLRLLLLRLLRLL : cover4 230 true 35 (splitL (splitL (splitR (splitL (splitL (splitR (splitL (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitL root))))))))))))))) = true :=
  cover4_step cov230_t_LLLLRLLLLRLLRLLL cov230_t_LLLLRLLLLRLLRLLR
theorem cov230_t_LLLLRLLLLRLLRLR : cover4 230 true 35 (splitR (splitL (splitR (splitL (splitL (splitR (splitL (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitL root))))))))))))))) = true := by decide +kernel
theorem cov230_t_LLLLRLLLLRLLRL : cover4 230 true 36 (splitL (splitR (splitL (splitL (splitR (splitL (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitL root)))))))))))))) = true :=
  cover4_step cov230_t_LLLLRLLLLRLLRLL cov230_t_LLLLRLLLLRLLRLR
theorem cov230_t_LLLLRLLLLRLLRRLLL : cover4 230 true 33 (splitL (splitL (splitL (splitR (splitR (splitL (splitL (splitR (splitL (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitL root))))))))))))))))) = true := by decide +kernel
theorem cov230_t_LLLLRLLLLRLLRRLLR : cover4 230 true 33 (splitR (splitL (splitL (splitR (splitR (splitL (splitL (splitR (splitL (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitL root))))))))))))))))) = true := by decide +kernel
theorem cov230_t_LLLLRLLLLRLLRRLL : cover4 230 true 34 (splitL (splitL (splitR (splitR (splitL (splitL (splitR (splitL (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitL root)))))))))))))))) = true :=
  cover4_step cov230_t_LLLLRLLLLRLLRRLLL cov230_t_LLLLRLLLLRLLRRLLR
theorem cov230_t_LLLLRLLLLRLLRRLR : cover4 230 true 34 (splitR (splitL (splitR (splitR (splitL (splitL (splitR (splitL (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitL root)))))))))))))))) = true := by decide +kernel
theorem cov230_t_LLLLRLLLLRLLRRL : cover4 230 true 35 (splitL (splitR (splitR (splitL (splitL (splitR (splitL (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitL root))))))))))))))) = true :=
  cover4_step cov230_t_LLLLRLLLLRLLRRLL cov230_t_LLLLRLLLLRLLRRLR
theorem cov230_t_LLLLRLLLLRLLRRR : cover4 230 true 35 (splitR (splitR (splitR (splitL (splitL (splitR (splitL (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitL root))))))))))))))) = true := by decide +kernel
theorem cov230_t_LLLLRLLLLRLLRR : cover4 230 true 36 (splitR (splitR (splitL (splitL (splitR (splitL (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitL root)))))))))))))) = true :=
  cover4_step cov230_t_LLLLRLLLLRLLRRL cov230_t_LLLLRLLLLRLLRRR
theorem cov230_t_LLLLRLLLLRLLR : cover4 230 true 37 (splitR (splitL (splitL (splitR (splitL (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitL root))))))))))))) = true :=
  cover4_step cov230_t_LLLLRLLLLRLLRL cov230_t_LLLLRLLLLRLLRR
theorem cov230_t_LLLLRLLLLRLL : cover4 230 true 38 (splitL (splitL (splitR (splitL (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitL root)))))))))))) = true :=
  cover4_step cov230_t_LLLLRLLLLRLLL cov230_t_LLLLRLLLLRLLR
theorem cov230_t_LLLLRLLLLRLR : cover4 230 true 38 (splitR (splitL (splitR (splitL (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitL root)))))))))))) = true := by decide +kernel
theorem cov230_t_LLLLRLLLLRL : cover4 230 true 39 (splitL (splitR (splitL (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitL root))))))))))) = true :=
  cover4_step cov230_t_LLLLRLLLLRLL cov230_t_LLLLRLLLLRLR
theorem cov230_t_LLLLRLLLLRR : cover4 230 true 39 (splitR (splitR (splitL (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitL root))))))))))) = true := by decide +kernel
theorem cov230_t_LLLLRLLLLR : cover4 230 true 40 (splitR (splitL (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitL root)))))))))) = true :=
  cover4_step cov230_t_LLLLRLLLLRL cov230_t_LLLLRLLLLRR
theorem cov230_t_LLLLRLLLL : cover4 230 true 41 (splitL (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitL root))))))))) = true :=
  cover4_step cov230_t_LLLLRLLLLL cov230_t_LLLLRLLLLR
theorem cov230_t_LLLLRLLLRLLLLL : cover4 230 true 36 (splitL (splitL (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitL root)))))))))))))) = true := by decide +kernel
theorem cov230_t_LLLLRLLLRLLLLRLLL : cover4 230 true 33 (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitL root))))))))))))))))) = true := by decide +kernel
theorem cov230_t_LLLLRLLLRLLLLRLLR : cover4 230 true 33 (splitR (splitL (splitL (splitR (splitL (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitL root))))))))))))))))) = true := by decide +kernel
theorem cov230_t_LLLLRLLLRLLLLRLL : cover4 230 true 34 (splitL (splitL (splitR (splitL (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitL root)))))))))))))))) = true :=
  cover4_step cov230_t_LLLLRLLLRLLLLRLLL cov230_t_LLLLRLLLRLLLLRLLR
theorem cov230_t_LLLLRLLLRLLLLRLR : cover4 230 true 34 (splitR (splitL (splitR (splitL (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitL root)))))))))))))))) = true := by decide +kernel
theorem cov230_t_LLLLRLLLRLLLLRL : cover4 230 true 35 (splitL (splitR (splitL (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitL root))))))))))))))) = true :=
  cover4_step cov230_t_LLLLRLLLRLLLLRLL cov230_t_LLLLRLLLRLLLLRLR
theorem cov230_t_LLLLRLLLRLLLLRR : cover4 230 true 35 (splitR (splitR (splitL (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitL root))))))))))))))) = true := by decide +kernel
theorem cov230_t_LLLLRLLLRLLLLR : cover4 230 true 36 (splitR (splitL (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitL root)))))))))))))) = true :=
  cover4_step cov230_t_LLLLRLLLRLLLLRL cov230_t_LLLLRLLLRLLLLRR
theorem cov230_t_LLLLRLLLRLLLL : cover4 230 true 37 (splitL (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitL root))))))))))))) = true :=
  cover4_step cov230_t_LLLLRLLLRLLLLL cov230_t_LLLLRLLLRLLLLR
theorem cov230_t_LLLLRLLLRLLLRL : cover4 230 true 36 (splitL (splitR (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitL root)))))))))))))) = true := by decide +kernel
theorem cov230_t_LLLLRLLLRLLLRRLLL : cover4 230 true 33 (splitL (splitL (splitL (splitR (splitR (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitL root))))))))))))))))) = true := by decide +kernel
theorem cov230_t_LLLLRLLLRLLLRRLLR : cover4 230 true 33 (splitR (splitL (splitL (splitR (splitR (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitL root))))))))))))))))) = true := by decide +kernel
theorem cov230_t_LLLLRLLLRLLLRRLL : cover4 230 true 34 (splitL (splitL (splitR (splitR (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitL root)))))))))))))))) = true :=
  cover4_step cov230_t_LLLLRLLLRLLLRRLLL cov230_t_LLLLRLLLRLLLRRLLR
theorem cov230_t_LLLLRLLLRLLLRRLR : cover4 230 true 34 (splitR (splitL (splitR (splitR (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitL root)))))))))))))))) = true := by decide +kernel
theorem cov230_t_LLLLRLLLRLLLRRL : cover4 230 true 35 (splitL (splitR (splitR (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitL root))))))))))))))) = true :=
  cover4_step cov230_t_LLLLRLLLRLLLRRLL cov230_t_LLLLRLLLRLLLRRLR
theorem cov230_t_LLLLRLLLRLLLRRR : cover4 230 true 35 (splitR (splitR (splitR (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitL root))))))))))))))) = true := by decide +kernel
theorem cov230_t_LLLLRLLLRLLLRR : cover4 230 true 36 (splitR (splitR (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitL root)))))))))))))) = true :=
  cover4_step cov230_t_LLLLRLLLRLLLRRL cov230_t_LLLLRLLLRLLLRRR
theorem cov230_t_LLLLRLLLRLLLR : cover4 230 true 37 (splitR (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitL root))))))))))))) = true :=
  cover4_step cov230_t_LLLLRLLLRLLLRL cov230_t_LLLLRLLLRLLLRR
theorem cov230_t_LLLLRLLLRLLL : cover4 230 true 38 (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitL root)))))))))))) = true :=
  cover4_step cov230_t_LLLLRLLLRLLLL cov230_t_LLLLRLLLRLLLR
theorem cov230_t_LLLLRLLLRLLR : cover4 230 true 38 (splitR (splitL (splitL (splitR (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitL root)))))))))))) = true := by decide +kernel
theorem cov230_t_LLLLRLLLRLL : cover4 230 true 39 (splitL (splitL (splitR (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitL root))))))))))) = true :=
  cover4_step cov230_t_LLLLRLLLRLLL cov230_t_LLLLRLLLRLLR
theorem cov230_t_LLLLRLLLRLR : cover4 230 true 39 (splitR (splitL (splitR (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitL root))))))))))) = true := by decide +kernel
theorem cov230_t_LLLLRLLLRL : cover4 230 true 40 (splitL (splitR (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitL root)))))))))) = true :=
  cover4_step cov230_t_LLLLRLLLRLL cov230_t_LLLLRLLLRLR
theorem cov230_t_LLLLRLLLRRLLLLLLLL : cover4 230 true 32 (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitR (splitR (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitL root)))))))))))))))))) = true := by decide +kernel
theorem cov230_t_LLLLRLLLRRLLLLLLLR : cover4 230 true 32 (splitR (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitR (splitR (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitL root)))))))))))))))))) = true := by decide +kernel
theorem cov230_t_LLLLRLLLRRLLLLLLL : cover4 230 true 33 (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitR (splitR (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitL root))))))))))))))))) = true :=
  cover4_step cov230_t_LLLLRLLLRRLLLLLLLL cov230_t_LLLLRLLLRRLLLLLLLR
theorem cov230_t_LLLLRLLLRRLLLLLLRL : cover4 230 true 32 (splitL (splitR (splitL (splitL (splitL (splitL (splitL (splitL (splitR (splitR (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitL root)))))))))))))))))) = true := by decide +kernel
theorem cov230_t_LLLLRLLLRRLLLLLLRR : cover4 230 true 32 (splitR (splitR (splitL (splitL (splitL (splitL (splitL (splitL (splitR (splitR (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitL root)))))))))))))))))) = true := by decide +kernel
theorem cov230_t_LLLLRLLLRRLLLLLLR : cover4 230 true 33 (splitR (splitL (splitL (splitL (splitL (splitL (splitL (splitR (splitR (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitL root))))))))))))))))) = true :=
  cover4_step cov230_t_LLLLRLLLRRLLLLLLRL cov230_t_LLLLRLLLRRLLLLLLRR
theorem cov230_t_LLLLRLLLRRLLLLLL : cover4 230 true 34 (splitL (splitL (splitL (splitL (splitL (splitL (splitR (splitR (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitL root)))))))))))))))) = true :=
  cover4_step cov230_t_LLLLRLLLRRLLLLLLL cov230_t_LLLLRLLLRRLLLLLLR
theorem cov230_t_LLLLRLLLRRLLLLLR : cover4 230 true 34 (splitR (splitL (splitL (splitL (splitL (splitL (splitR (splitR (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitL root)))))))))))))))) = true := by decide +kernel
theorem cov230_t_LLLLRLLLRRLLLLL : cover4 230 true 35 (splitL (splitL (splitL (splitL (splitL (splitR (splitR (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitL root))))))))))))))) = true :=
  cover4_step cov230_t_LLLLRLLLRRLLLLLL cov230_t_LLLLRLLLRRLLLLLR
theorem cov230_t_LLLLRLLLRRLLLLR : cover4 230 true 35 (splitR (splitL (splitL (splitL (splitL (splitR (splitR (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitL root))))))))))))))) = true := by decide +kernel
theorem cov230_t_LLLLRLLLRRLLLL : cover4 230 true 36 (splitL (splitL (splitL (splitL (splitR (splitR (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitL root)))))))))))))) = true :=
  cover4_step cov230_t_LLLLRLLLRRLLLLL cov230_t_LLLLRLLLRRLLLLR
theorem cov230_t_LLLLRLLLRRLLLRLLLL : cover4 230 true 32 (splitL (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitR (splitR (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitL root)))))))))))))))))) = true := by decide +kernel
theorem cov230_t_LLLLRLLLRRLLLRLLLR : cover4 230 true 32 (splitR (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitR (splitR (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitL root)))))))))))))))))) = true := by decide +kernel
theorem cov230_t_LLLLRLLLRRLLLRLLL : cover4 230 true 33 (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitR (splitR (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitL root))))))))))))))))) = true :=
  cover4_step cov230_t_LLLLRLLLRRLLLRLLLL cov230_t_LLLLRLLLRRLLLRLLLR
theorem cov230_t_LLLLRLLLRRLLLRLLRL : cover4 230 true 32 (splitL (splitR (splitL (splitL (splitR (splitL (splitL (splitL (splitR (splitR (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitL root)))))))))))))))))) = true := by decide +kernel
theorem cov230_t_LLLLRLLLRRLLLRLLRR : cover4 230 true 32 (splitR (splitR (splitL (splitL (splitR (splitL (splitL (splitL (splitR (splitR (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitL root)))))))))))))))))) = true := by decide +kernel
theorem cov230_t_LLLLRLLLRRLLLRLLR : cover4 230 true 33 (splitR (splitL (splitL (splitR (splitL (splitL (splitL (splitR (splitR (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitL root))))))))))))))))) = true :=
  cover4_step cov230_t_LLLLRLLLRRLLLRLLRL cov230_t_LLLLRLLLRRLLLRLLRR
theorem cov230_t_LLLLRLLLRRLLLRLL : cover4 230 true 34 (splitL (splitL (splitR (splitL (splitL (splitL (splitR (splitR (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitL root)))))))))))))))) = true :=
  cover4_step cov230_t_LLLLRLLLRRLLLRLLL cov230_t_LLLLRLLLRRLLLRLLR
theorem cov230_t_LLLLRLLLRRLLLRLR : cover4 230 true 34 (splitR (splitL (splitR (splitL (splitL (splitL (splitR (splitR (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitL root)))))))))))))))) = true := by decide +kernel
theorem cov230_t_LLLLRLLLRRLLLRL : cover4 230 true 35 (splitL (splitR (splitL (splitL (splitL (splitR (splitR (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitL root))))))))))))))) = true :=
  cover4_step cov230_t_LLLLRLLLRRLLLRLL cov230_t_LLLLRLLLRRLLLRLR
theorem cov230_t_LLLLRLLLRRLLLRR : cover4 230 true 35 (splitR (splitR (splitL (splitL (splitL (splitR (splitR (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitL root))))))))))))))) = true := by decide +kernel
theorem cov230_t_LLLLRLLLRRLLLR : cover4 230 true 36 (splitR (splitL (splitL (splitL (splitR (splitR (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitL root)))))))))))))) = true :=
  cover4_step cov230_t_LLLLRLLLRRLLLRL cov230_t_LLLLRLLLRRLLLRR
theorem cov230_t_LLLLRLLLRRLLL : cover4 230 true 37 (splitL (splitL (splitL (splitR (splitR (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitL root))))))))))))) = true :=
  cover4_step cov230_t_LLLLRLLLRRLLLL cov230_t_LLLLRLLLRRLLLR
theorem cov230_t_LLLLRLLLRRLLRLLLLL : cover4 230 true 32 (splitL (splitL (splitL (splitL (splitL (splitR (splitL (splitL (splitR (splitR (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitL root)))))))))))))))))) = true := by decide +kernel
theorem cov230_t_LLLLRLLLRRLLRLLLLRL : cover4 230 true 31 (splitL (splitR (splitL (splitL (splitL (splitL (splitR (splitL (splitL (splitR (splitR (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitL root))))))))))))))))))) = true := by decide +kernel
theorem cov230_t_LLLLRLLLRRLLRLLLLRR : cover4 230 true 31 (splitR (splitR (splitL (splitL (splitL (splitL (splitR (splitL (splitL (splitR (splitR (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitL root))))))))))))))))))) = true := by decide +kernel
theorem cov230_t_LLLLRLLLRRLLRLLLLR : cover4 230 true 32 (splitR (splitL (splitL (splitL (splitL (splitR (splitL (splitL (splitR (splitR (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitL root)))))))))))))))))) = true :=
  cover4_step cov230_t_LLLLRLLLRRLLRLLLLRL cov230_t_LLLLRLLLRRLLRLLLLRR
theorem cov230_t_LLLLRLLLRRLLRLLLL : cover4 230 true 33 (splitL (splitL (splitL (splitL (splitR (splitL (splitL (splitR (splitR (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitL root))))))))))))))))) = true :=
  cover4_step cov230_t_LLLLRLLLRRLLRLLLLL cov230_t_LLLLRLLLRRLLRLLLLR
theorem cov230_t_LLLLRLLLRRLLRLLLRL : cover4 230 true 32 (splitL (splitR (splitL (splitL (splitL (splitR (splitL (splitL (splitR (splitR (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitL root)))))))))))))))))) = true := by decide +kernel
theorem cov230_t_LLLLRLLLRRLLRLLLRR : cover4 230 true 32 (splitR (splitR (splitL (splitL (splitL (splitR (splitL (splitL (splitR (splitR (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitL root)))))))))))))))))) = true := by decide +kernel
theorem cov230_t_LLLLRLLLRRLLRLLLR : cover4 230 true 33 (splitR (splitL (splitL (splitL (splitR (splitL (splitL (splitR (splitR (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitL root))))))))))))))))) = true :=
  cover4_step cov230_t_LLLLRLLLRRLLRLLLRL cov230_t_LLLLRLLLRRLLRLLLRR
theorem cov230_t_LLLLRLLLRRLLRLLL : cover4 230 true 34 (splitL (splitL (splitL (splitR (splitL (splitL (splitR (splitR (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitL root)))))))))))))))) = true :=
  cover4_step cov230_t_LLLLRLLLRRLLRLLLL cov230_t_LLLLRLLLRRLLRLLLR
theorem cov230_t_LLLLRLLLRRLLRLLR : cover4 230 true 34 (splitR (splitL (splitL (splitR (splitL (splitL (splitR (splitR (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitL root)))))))))))))))) = true := by decide +kernel
theorem cov230_t_LLLLRLLLRRLLRLL : cover4 230 true 35 (splitL (splitL (splitR (splitL (splitL (splitR (splitR (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitL root))))))))))))))) = true :=
  cover4_step cov230_t_LLLLRLLLRRLLRLLL cov230_t_LLLLRLLLRRLLRLLR
theorem cov230_t_LLLLRLLLRRLLRLR : cover4 230 true 35 (splitR (splitL (splitR (splitL (splitL (splitR (splitR (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitL root))))))))))))))) = true := by decide +kernel
theorem cov230_t_LLLLRLLLRRLLRL : cover4 230 true 36 (splitL (splitR (splitL (splitL (splitR (splitR (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitL root)))))))))))))) = true :=
  cover4_step cov230_t_LLLLRLLLRRLLRLL cov230_t_LLLLRLLLRRLLRLR
theorem cov230_t_LLLLRLLLRRLLRRLLLLL : cover4 230 true 31 (splitL (splitL (splitL (splitL (splitL (splitR (splitR (splitL (splitL (splitR (splitR (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitL root))))))))))))))))))) = true := by decide +kernel
theorem cov230_t_LLLLRLLLRRLLRRLLLLR : cover4 230 true 31 (splitR (splitL (splitL (splitL (splitL (splitR (splitR (splitL (splitL (splitR (splitR (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitL root))))))))))))))))))) = true := by decide +kernel
theorem cov230_t_LLLLRLLLRRLLRRLLLL : cover4 230 true 32 (splitL (splitL (splitL (splitL (splitR (splitR (splitL (splitL (splitR (splitR (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitL root)))))))))))))))))) = true :=
  cover4_step cov230_t_LLLLRLLLRRLLRRLLLLL cov230_t_LLLLRLLLRRLLRRLLLLR
theorem cov230_t_LLLLRLLLRRLLRRLLLR : cover4 230 true 32 (splitR (splitL (splitL (splitL (splitR (splitR (splitL (splitL (splitR (splitR (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitL root)))))))))))))))))) = true := by decide +kernel
theorem cov230_t_LLLLRLLLRRLLRRLLL : cover4 230 true 33 (splitL (splitL (splitL (splitR (splitR (splitL (splitL (splitR (splitR (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitL root))))))))))))))))) = true :=
  cover4_step cov230_t_LLLLRLLLRRLLRRLLLL cov230_t_LLLLRLLLRRLLRRLLLR
theorem cov230_t_LLLLRLLLRRLLRRLLRL : cover4 230 true 32 (splitL (splitR (splitL (splitL (splitR (splitR (splitL (splitL (splitR (splitR (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitL root)))))))))))))))))) = true := by decide +kernel
theorem cov230_t_LLLLRLLLRRLLRRLLRR : cover4 230 true 32 (splitR (splitR (splitL (splitL (splitR (splitR (splitL (splitL (splitR (splitR (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitL root)))))))))))))))))) = true := by decide +kernel
theorem cov230_t_LLLLRLLLRRLLRRLLR : cover4 230 true 33 (splitR (splitL (splitL (splitR (splitR (splitL (splitL (splitR (splitR (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitL root))))))))))))))))) = true :=
  cover4_step cov230_t_LLLLRLLLRRLLRRLLRL cov230_t_LLLLRLLLRRLLRRLLRR
theorem cov230_t_LLLLRLLLRRLLRRLL : cover4 230 true 34 (splitL (splitL (splitR (splitR (splitL (splitL (splitR (splitR (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitL root)))))))))))))))) = true :=
  cover4_step cov230_t_LLLLRLLLRRLLRRLLL cov230_t_LLLLRLLLRRLLRRLLR
theorem cov230_t_LLLLRLLLRRLLRRLR : cover4 230 true 34 (splitR (splitL (splitR (splitR (splitL (splitL (splitR (splitR (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitL root)))))))))))))))) = true := by decide +kernel
theorem cov230_t_LLLLRLLLRRLLRRL : cover4 230 true 35 (splitL (splitR (splitR (splitL (splitL (splitR (splitR (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitL root))))))))))))))) = true :=
  cover4_step cov230_t_LLLLRLLLRRLLRRLL cov230_t_LLLLRLLLRRLLRRLR
theorem cov230_t_LLLLRLLLRRLLRRR : cover4 230 true 35 (splitR (splitR (splitR (splitL (splitL (splitR (splitR (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitL root))))))))))))))) = true := by decide +kernel
theorem cov230_t_LLLLRLLLRRLLRR : cover4 230 true 36 (splitR (splitR (splitL (splitL (splitR (splitR (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitL root)))))))))))))) = true :=
  cover4_step cov230_t_LLLLRLLLRRLLRRL cov230_t_LLLLRLLLRRLLRRR
theorem cov230_t_LLLLRLLLRRLLR : cover4 230 true 37 (splitR (splitL (splitL (splitR (splitR (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitL root))))))))))))) = true :=
  cover4_step cov230_t_LLLLRLLLRRLLRL cov230_t_LLLLRLLLRRLLRR
theorem cov230_t_LLLLRLLLRRLL : cover4 230 true 38 (splitL (splitL (splitR (splitR (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitL root)))))))))))) = true :=
  cover4_step cov230_t_LLLLRLLLRRLLL cov230_t_LLLLRLLLRRLLR
theorem cov230_t_LLLLRLLLRRLR : cover4 230 true 38 (splitR (splitL (splitR (splitR (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitL root)))))))))))) = true := by decide +kernel
theorem cov230_t_LLLLRLLLRRL : cover4 230 true 39 (splitL (splitR (splitR (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitL root))))))))))) = true :=
  cover4_step cov230_t_LLLLRLLLRRLL cov230_t_LLLLRLLLRRLR
theorem cov230_t_LLLLRLLLRRRLL : cover4 230 true 37 (splitL (splitL (splitR (splitR (splitR (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitL root))))))))))))) = true := by decide +kernel
theorem cov230_t_LLLLRLLLRRRLR : cover4 230 true 37 (splitR (splitL (splitR (splitR (splitR (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitL root))))))))))))) = true := by decide +kernel
theorem cov230_t_LLLLRLLLRRRL : cover4 230 true 38 (splitL (splitR (splitR (splitR (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitL root)))))))))))) = true :=
  cover4_step cov230_t_LLLLRLLLRRRLL cov230_t_LLLLRLLLRRRLR
theorem cov230_t_LLLLRLLLRRRR : cover4 230 true 38 (splitR (splitR (splitR (splitR (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitL root)))))))))))) = true := by decide +kernel
theorem cov230_t_LLLLRLLLRRR : cover4 230 true 39 (splitR (splitR (splitR (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitL root))))))))))) = true :=
  cover4_step cov230_t_LLLLRLLLRRRL cov230_t_LLLLRLLLRRRR
theorem cov230_t_LLLLRLLLRR : cover4 230 true 40 (splitR (splitR (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitL root)))))))))) = true :=
  cover4_step cov230_t_LLLLRLLLRRL cov230_t_LLLLRLLLRRR
theorem cov230_t_LLLLRLLLR : cover4 230 true 41 (splitR (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitL root))))))))) = true :=
  cover4_step cov230_t_LLLLRLLLRL cov230_t_LLLLRLLLRR
theorem cov230_t_LLLLRLLL : cover4 230 true 42 (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitL root)))))))) = true :=
  cover4_step cov230_t_LLLLRLLLL cov230_t_LLLLRLLLR
theorem cov230_t_LLLLRLLR : cover4 230 true 42 (splitR (splitL (splitL (splitR (splitL (splitL (splitL (splitL root)))))))) = true := by decide +kernel
theorem cov230_t_LLLLRLL : cover4 230 true 43 (splitL (splitL (splitR (splitL (splitL (splitL (splitL root))))))) = true :=
  cover4_step cov230_t_LLLLRLLL cov230_t_LLLLRLLR
theorem cov230_t_LLLLRLRLL : cover4 230 true 41 (splitL (splitL (splitR (splitL (splitR (splitL (splitL (splitL (splitL root))))))))) = true := by decide +kernel
theorem cov230_t_LLLLRLRLR : cover4 230 true 41 (splitR (splitL (splitR (splitL (splitR (splitL (splitL (splitL (splitL root))))))))) = true := by decide +kernel
theorem cov230_t_LLLLRLRL : cover4 230 true 42 (splitL (splitR (splitL (splitR (splitL (splitL (splitL (splitL root)))))))) = true :=
  cover4_step cov230_t_LLLLRLRLL cov230_t_LLLLRLRLR
theorem cov230_t_LLLLRLRR : cover4 230 true 42 (splitR (splitR (splitL (splitR (splitL (splitL (splitL (splitL root)))))))) = true := by decide +kernel
theorem cov230_t_LLLLRLR : cover4 230 true 43 (splitR (splitL (splitR (splitL (splitL (splitL (splitL root))))))) = true :=
  cover4_step cov230_t_LLLLRLRL cov230_t_LLLLRLRR
theorem cov230_t_LLLLRL : cover4 230 true 44 (splitL (splitR (splitL (splitL (splitL (splitL root)))))) = true :=
  cover4_step cov230_t_LLLLRLL cov230_t_LLLLRLR
theorem cov230_t_LLLLRRLLLLLLLLLLL : cover4 230 true 33 (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitR (splitR (splitL (splitL (splitL (splitL root))))))))))))))))) = true := by decide +kernel
theorem cov230_t_LLLLRRLLLLLLLLLLR : cover4 230 true 33 (splitR (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitR (splitR (splitL (splitL (splitL (splitL root))))))))))))))))) = true := by decide +kernel
theorem cov230_t_LLLLRRLLLLLLLLLL : cover4 230 true 34 (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitR (splitR (splitL (splitL (splitL (splitL root)))))))))))))))) = true :=
  cover4_step cov230_t_LLLLRRLLLLLLLLLLL cov230_t_LLLLRRLLLLLLLLLLR
theorem cov230_t_LLLLRRLLLLLLLLLR : cover4 230 true 34 (splitR (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitR (splitR (splitL (splitL (splitL (splitL root)))))))))))))))) = true := by decide +kernel
theorem cov230_t_LLLLRRLLLLLLLLL : cover4 230 true 35 (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitR (splitR (splitL (splitL (splitL (splitL root))))))))))))))) = true :=
  cover4_step cov230_t_LLLLRRLLLLLLLLLL cov230_t_LLLLRRLLLLLLLLLR
theorem cov230_t_LLLLRRLLLLLLLLR : cover4 230 true 35 (splitR (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitR (splitR (splitL (splitL (splitL (splitL root))))))))))))))) = true := by decide +kernel
theorem cov230_t_LLLLRRLLLLLLLL : cover4 230 true 36 (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitR (splitR (splitL (splitL (splitL (splitL root)))))))))))))) = true :=
  cover4_step cov230_t_LLLLRRLLLLLLLLL cov230_t_LLLLRRLLLLLLLLR
theorem cov230_t_LLLLRRLLLLLLLR : cover4 230 true 36 (splitR (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitR (splitR (splitL (splitL (splitL (splitL root)))))))))))))) = true := by decide +kernel
theorem cov230_t_LLLLRRLLLLLLL : cover4 230 true 37 (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitR (splitR (splitL (splitL (splitL (splitL root))))))))))))) = true :=
  cover4_step cov230_t_LLLLRRLLLLLLLL cov230_t_LLLLRRLLLLLLLR
theorem cov230_t_LLLLRRLLLLLLRLLLL : cover4 230 true 33 (splitL (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitL (splitL (splitL (splitR (splitR (splitL (splitL (splitL (splitL root))))))))))))))))) = true := by decide +kernel
theorem cov230_t_LLLLRRLLLLLLRLLLR : cover4 230 true 33 (splitR (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitL (splitL (splitL (splitR (splitR (splitL (splitL (splitL (splitL root))))))))))))))))) = true := by decide +kernel
theorem cov230_t_LLLLRRLLLLLLRLLL : cover4 230 true 34 (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitL (splitL (splitL (splitR (splitR (splitL (splitL (splitL (splitL root)))))))))))))))) = true :=
  cover4_step cov230_t_LLLLRRLLLLLLRLLLL cov230_t_LLLLRRLLLLLLRLLLR
theorem cov230_t_LLLLRRLLLLLLRLLR : cover4 230 true 34 (splitR (splitL (splitL (splitR (splitL (splitL (splitL (splitL (splitL (splitL (splitR (splitR (splitL (splitL (splitL (splitL root)))))))))))))))) = true := by decide +kernel
theorem cov230_t_LLLLRRLLLLLLRLL : cover4 230 true 35 (splitL (splitL (splitR (splitL (splitL (splitL (splitL (splitL (splitL (splitR (splitR (splitL (splitL (splitL (splitL root))))))))))))))) = true :=
  cover4_step cov230_t_LLLLRRLLLLLLRLLL cov230_t_LLLLRRLLLLLLRLLR
theorem cov230_t_LLLLRRLLLLLLRLR : cover4 230 true 35 (splitR (splitL (splitR (splitL (splitL (splitL (splitL (splitL (splitL (splitR (splitR (splitL (splitL (splitL (splitL root))))))))))))))) = true := by decide +kernel
theorem cov230_t_LLLLRRLLLLLLRL : cover4 230 true 36 (splitL (splitR (splitL (splitL (splitL (splitL (splitL (splitL (splitR (splitR (splitL (splitL (splitL (splitL root)))))))))))))) = true :=
  cover4_step cov230_t_LLLLRRLLLLLLRLL cov230_t_LLLLRRLLLLLLRLR
theorem cov230_t_LLLLRRLLLLLLRR : cover4 230 true 36 (splitR (splitR (splitL (splitL (splitL (splitL (splitL (splitL (splitR (splitR (splitL (splitL (splitL (splitL root)))))))))))))) = true := by decide +kernel
theorem cov230_t_LLLLRRLLLLLLR : cover4 230 true 37 (splitR (splitL (splitL (splitL (splitL (splitL (splitL (splitR (splitR (splitL (splitL (splitL (splitL root))))))))))))) = true :=
  cover4_step cov230_t_LLLLRRLLLLLLRL cov230_t_LLLLRRLLLLLLRR
theorem cov230_t_LLLLRRLLLLLL : cover4 230 true 38 (splitL (splitL (splitL (splitL (splitL (splitL (splitR (splitR (splitL (splitL (splitL (splitL root)))))))))))) = true :=
  cover4_step cov230_t_LLLLRRLLLLLLL cov230_t_LLLLRRLLLLLLR
theorem cov230_t_LLLLRRLLLLLR : cover4 230 true 38 (splitR (splitL (splitL (splitL (splitL (splitL (splitR (splitR (splitL (splitL (splitL (splitL root)))))))))))) = true := by decide +kernel
theorem cov230_t_LLLLRRLLLLL : cover4 230 true 39 (splitL (splitL (splitL (splitL (splitL (splitR (splitR (splitL (splitL (splitL (splitL root))))))))))) = true :=
  cover4_step cov230_t_LLLLRRLLLLLL cov230_t_LLLLRRLLLLLR
theorem cov230_t_LLLLRRLLLLR : cover4 230 true 39 (splitR (splitL (splitL (splitL (splitL (splitR (splitR (splitL (splitL (splitL (splitL root))))))))))) = true := by decide +kernel
theorem cov230_t_LLLLRRLLLL : cover4 230 true 40 (splitL (splitL (splitL (splitL (splitR (splitR (splitL (splitL (splitL (splitL root)))))))))) = true :=
  cover4_step cov230_t_LLLLRRLLLLL cov230_t_LLLLRRLLLLR
theorem cov230_t_LLLLRRLLLRLLL : cover4 230 true 37 (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitR (splitR (splitL (splitL (splitL (splitL root))))))))))))) = true := by decide +kernel
theorem cov230_t_LLLLRRLLLRLLR : cover4 230 true 37 (splitR (splitL (splitL (splitR (splitL (splitL (splitL (splitR (splitR (splitL (splitL (splitL (splitL root))))))))))))) = true := by decide +kernel
theorem cov230_t_LLLLRRLLLRLL : cover4 230 true 38 (splitL (splitL (splitR (splitL (splitL (splitL (splitR (splitR (splitL (splitL (splitL (splitL root)))))))))))) = true :=
  cover4_step cov230_t_LLLLRRLLLRLLL cov230_t_LLLLRRLLLRLLR
theorem cov230_t_LLLLRRLLLRLR : cover4 230 true 38 (splitR (splitL (splitR (splitL (splitL (splitL (splitR (splitR (splitL (splitL (splitL (splitL root)))))))))))) = true := by decide +kernel
theorem cov230_t_LLLLRRLLLRL : cover4 230 true 39 (splitL (splitR (splitL (splitL (splitL (splitR (splitR (splitL (splitL (splitL (splitL root))))))))))) = true :=
  cover4_step cov230_t_LLLLRRLLLRLL cov230_t_LLLLRRLLLRLR
theorem cov230_t_LLLLRRLLLRR : cover4 230 true 39 (splitR (splitR (splitL (splitL (splitL (splitR (splitR (splitL (splitL (splitL (splitL root))))))))))) = true := by decide +kernel
theorem cov230_t_LLLLRRLLLR : cover4 230 true 40 (splitR (splitL (splitL (splitL (splitR (splitR (splitL (splitL (splitL (splitL root)))))))))) = true :=
  cover4_step cov230_t_LLLLRRLLLRL cov230_t_LLLLRRLLLRR
theorem cov230_t_LLLLRRLLL : cover4 230 true 41 (splitL (splitL (splitL (splitR (splitR (splitL (splitL (splitL (splitL root))))))))) = true :=
  cover4_step cov230_t_LLLLRRLLLL cov230_t_LLLLRRLLLR
theorem cov230_t_LLLLRRLLRLLLLLLLL : cover4 230 true 33 (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitR (splitL (splitL (splitR (splitR (splitL (splitL (splitL (splitL root))))))))))))))))) = true := by decide +kernel
theorem cov230_t_LLLLRRLLRLLLLLLLR : cover4 230 true 33 (splitR (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitR (splitL (splitL (splitR (splitR (splitL (splitL (splitL (splitL root))))))))))))))))) = true := by decide +kernel
theorem cov230_t_LLLLRRLLRLLLLLLL : cover4 230 true 34 (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitR (splitL (splitL (splitR (splitR (splitL (splitL (splitL (splitL root)))))))))))))))) = true :=
  cover4_step cov230_t_LLLLRRLLRLLLLLLLL cov230_t_LLLLRRLLRLLLLLLLR
theorem cov230_t_LLLLRRLLRLLLLLLR : cover4 230 true 34 (splitR (splitL (splitL (splitL (splitL (splitL (splitL (splitR (splitL (splitL (splitR (splitR (splitL (splitL (splitL (splitL root)))))))))))))))) = true := by decide +kernel
theorem cov230_t_LLLLRRLLRLLLLLL : cover4 230 true 35 (splitL (splitL (splitL (splitL (splitL (splitL (splitR (splitL (splitL (splitR (splitR (splitL (splitL (splitL (splitL root))))))))))))))) = true :=
  cover4_step cov230_t_LLLLRRLLRLLLLLLL cov230_t_LLLLRRLLRLLLLLLR
theorem cov230_t_LLLLRRLLRLLLLLR : cover4 230 true 35 (splitR (splitL (splitL (splitL (splitL (splitL (splitR (splitL (splitL (splitR (splitR (splitL (splitL (splitL (splitL root))))))))))))))) = true := by decide +kernel
theorem cov230_t_LLLLRRLLRLLLLL : cover4 230 true 36 (splitL (splitL (splitL (splitL (splitL (splitR (splitL (splitL (splitR (splitR (splitL (splitL (splitL (splitL root)))))))))))))) = true :=
  cover4_step cov230_t_LLLLRRLLRLLLLLL cov230_t_LLLLRRLLRLLLLLR
theorem cov230_t_LLLLRRLLRLLLLRLL : cover4 230 true 34 (splitL (splitL (splitR (splitL (splitL (splitL (splitL (splitR (splitL (splitL (splitR (splitR (splitL (splitL (splitL (splitL root)))))))))))))))) = true := by decide +kernel
theorem cov230_t_LLLLRRLLRLLLLRLR : cover4 230 true 34 (splitR (splitL (splitR (splitL (splitL (splitL (splitL (splitR (splitL (splitL (splitR (splitR (splitL (splitL (splitL (splitL root)))))))))))))))) = true := by decide +kernel
theorem cov230_t_LLLLRRLLRLLLLRL : cover4 230 true 35 (splitL (splitR (splitL (splitL (splitL (splitL (splitR (splitL (splitL (splitR (splitR (splitL (splitL (splitL (splitL root))))))))))))))) = true :=
  cover4_step cov230_t_LLLLRRLLRLLLLRLL cov230_t_LLLLRRLLRLLLLRLR
theorem cov230_t_LLLLRRLLRLLLLRR : cover4 230 true 35 (splitR (splitR (splitL (splitL (splitL (splitL (splitR (splitL (splitL (splitR (splitR (splitL (splitL (splitL (splitL root))))))))))))))) = true := by decide +kernel
theorem cov230_t_LLLLRRLLRLLLLR : cover4 230 true 36 (splitR (splitL (splitL (splitL (splitL (splitR (splitL (splitL (splitR (splitR (splitL (splitL (splitL (splitL root)))))))))))))) = true :=
  cover4_step cov230_t_LLLLRRLLRLLLLRL cov230_t_LLLLRRLLRLLLLRR
theorem cov230_t_LLLLRRLLRLLLL : cover4 230 true 37 (splitL (splitL (splitL (splitL (splitR (splitL (splitL (splitR (splitR (splitL (splitL (splitL (splitL root))))))))))))) = true :=
  cover4_step cov230_t_LLLLRRLLRLLLLL cov230_t_LLLLRRLLRLLLLR
theorem cov230_t_LLLLRRLLRLLLRLLLLL : cover4 230 true 32 (splitL (splitL (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitR (splitL (splitL (splitR (splitR (splitL (splitL (splitL (splitL root)))))))))))))))))) = true := by decide +kernel
theorem cov230_t_LLLLRRLLRLLLRLLLLR : cover4 230 true 32 (splitR (splitL (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitR (splitL (splitL (splitR (splitR (splitL (splitL (splitL (splitL root)))))))))))))))))) = true := by decide +kernel
theorem cov230_t_LLLLRRLLRLLLRLLLL : cover4 230 true 33 (splitL (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitR (splitL (splitL (splitR (splitR (splitL (splitL (splitL (splitL root))))))))))))))))) = true :=
  cover4_step cov230_t_LLLLRRLLRLLLRLLLLL cov230_t_LLLLRRLLRLLLRLLLLR
theorem cov230_t_LLLLRRLLRLLLRLLLR : cover4 230 true 33 (splitR (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitR (splitL (splitL (splitR (splitR (splitL (splitL (splitL (splitL root))))))))))))))))) = true := by decide +kernel
theorem cov230_t_LLLLRRLLRLLLRLLL : cover4 230 true 34 (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitR (splitL (splitL (splitR (splitR (splitL (splitL (splitL (splitL root)))))))))))))))) = true :=
  cover4_step cov230_t_LLLLRRLLRLLLRLLLL cov230_t_LLLLRRLLRLLLRLLLR
theorem cov230_t_LLLLRRLLRLLLRLLR : cover4 230 true 34 (splitR (splitL (splitL (splitR (splitL (splitL (splitL (splitR (splitL (splitL (splitR (splitR (splitL (splitL (splitL (splitL root)))))))))))))))) = true := by decide +kernel
theorem cov230_t_LLLLRRLLRLLLRLL : cover4 230 true 35 (splitL (splitL (splitR (splitL (splitL (splitL (splitR (splitL (splitL (splitR (splitR (splitL (splitL (splitL (splitL root))))))))))))))) = true :=
  cover4_step cov230_t_LLLLRRLLRLLLRLLL cov230_t_LLLLRRLLRLLLRLLR
theorem cov230_t_LLLLRRLLRLLLRLR : cover4 230 true 35 (splitR (splitL (splitR (splitL (splitL (splitL (splitR (splitL (splitL (splitR (splitR (splitL (splitL (splitL (splitL root))))))))))))))) = true := by decide +kernel
theorem cov230_t_LLLLRRLLRLLLRL : cover4 230 true 36 (splitL (splitR (splitL (splitL (splitL (splitR (splitL (splitL (splitR (splitR (splitL (splitL (splitL (splitL root)))))))))))))) = true :=
  cover4_step cov230_t_LLLLRRLLRLLLRLL cov230_t_LLLLRRLLRLLLRLR
theorem cov230_t_LLLLRRLLRLLLRRLL : cover4 230 true 34 (splitL (splitL (splitR (splitR (splitL (splitL (splitL (splitR (splitL (splitL (splitR (splitR (splitL (splitL (splitL (splitL root)))))))))))))))) = true := by decide +kernel
theorem cov230_t_LLLLRRLLRLLLRRLR : cover4 230 true 34 (splitR (splitL (splitR (splitR (splitL (splitL (splitL (splitR (splitL (splitL (splitR (splitR (splitL (splitL (splitL (splitL root)))))))))))))))) = true := by decide +kernel
theorem cov230_t_LLLLRRLLRLLLRRL : cover4 230 true 35 (splitL (splitR (splitR (splitL (splitL (splitL (splitR (splitL (splitL (splitR (splitR (splitL (splitL (splitL (splitL root))))))))))))))) = true :=
  cover4_step cov230_t_LLLLRRLLRLLLRRLL cov230_t_LLLLRRLLRLLLRRLR
theorem cov230_t_LLLLRRLLRLLLRRR : cover4 230 true 35 (splitR (splitR (splitR (splitL (splitL (splitL (splitR (splitL (splitL (splitR (splitR (splitL (splitL (splitL (splitL root))))))))))))))) = true := by decide +kernel
theorem cov230_t_LLLLRRLLRLLLRR : cover4 230 true 36 (splitR (splitR (splitL (splitL (splitL (splitR (splitL (splitL (splitR (splitR (splitL (splitL (splitL (splitL root)))))))))))))) = true :=
  cover4_step cov230_t_LLLLRRLLRLLLRRL cov230_t_LLLLRRLLRLLLRRR
theorem cov230_t_LLLLRRLLRLLLR : cover4 230 true 37 (splitR (splitL (splitL (splitL (splitR (splitL (splitL (splitR (splitR (splitL (splitL (splitL (splitL root))))))))))))) = true :=
  cover4_step cov230_t_LLLLRRLLRLLLRL cov230_t_LLLLRRLLRLLLRR
theorem cov230_t_LLLLRRLLRLLL : cover4 230 true 38 (splitL (splitL (splitL (splitR (splitL (splitL (splitR (splitR (splitL (splitL (splitL (splitL root)))))))))))) = true :=
  cover4_step cov230_t_LLLLRRLLRLLLL cov230_t_LLLLRRLLRLLLR
theorem cov230_t_LLLLRRLLRLLR : cover4 230 true 38 (splitR (splitL (splitL (splitR (splitL (splitL (splitR (splitR (splitL (splitL (splitL (splitL root)))))))))))) = true := by decide +kernel
theorem cov230_t_LLLLRRLLRLL : cover4 230 true 39 (splitL (splitL (splitR (splitL (splitL (splitR (splitR (splitL (splitL (splitL (splitL root))))))))))) = true :=
  cover4_step cov230_t_LLLLRRLLRLLL cov230_t_LLLLRRLLRLLR
theorem cov230_t_LLLLRRLLRLR : cover4 230 true 39 (splitR (splitL (splitR (splitL (splitL (splitR (splitR (splitL (splitL (splitL (splitL root))))))))))) = true := by decide +kernel
theorem cov230_t_LLLLRRLLRL : cover4 230 true 40 (splitL (splitR (splitL (splitL (splitR (splitR (splitL (splitL (splitL (splitL root)))))))))) = true :=
  cover4_step cov230_t_LLLLRRLLRLL cov230_t_LLLLRRLLRLR
theorem cov230_t_LLLLRRLLRRLLL : cover4 230 true 37 (splitL (splitL (splitL (splitR (splitR (splitL (splitL (splitR (splitR (splitL (splitL (splitL (splitL root))))))))))))) = true := by decide +kernel
theorem cov230_t_LLLLRRLLRRLLR : cover4 230 true 37 (splitR (splitL (splitL (splitR (splitR (splitL (splitL (splitR (splitR (splitL (splitL (splitL (splitL root))))))))))))) = true := by decide +kernel
theorem cov230_t_LLLLRRLLRRLL : cover4 230 true 38 (splitL (splitL (splitR (splitR (splitL (splitL (splitR (splitR (splitL (splitL (splitL (splitL root)))))))))))) = true :=
  cover4_step cov230_t_LLLLRRLLRRLLL cov230_t_LLLLRRLLRRLLR
theorem cov230_t_LLLLRRLLRRLR : cover4 230 true 38 (splitR (splitL (splitR (splitR (splitL (splitL (splitR (splitR (splitL (splitL (splitL (splitL root)))))))))))) = true := by decide +kernel
theorem cov230_t_LLLLRRLLRRL : cover4 230 true 39 (splitL (splitR (splitR (splitL (splitL (splitR (splitR (splitL (splitL (splitL (splitL root))))))))))) = true :=
  cover4_step cov230_t_LLLLRRLLRRLL cov230_t_LLLLRRLLRRLR
theorem cov230_t_LLLLRRLLRRR : cover4 230 true 39 (splitR (splitR (splitR (splitL (splitL (splitR (splitR (splitL (splitL (splitL (splitL root))))))))))) = true := by decide +kernel
theorem cov230_t_LLLLRRLLRR : cover4 230 true 40 (splitR (splitR (splitL (splitL (splitR (splitR (splitL (splitL (splitL (splitL root)))))))))) = true :=
  cover4_step cov230_t_LLLLRRLLRRL cov230_t_LLLLRRLLRRR
theorem cov230_t_LLLLRRLLR : cover4 230 true 41 (splitR (splitL (splitL (splitR (splitR (splitL (splitL (splitL (splitL root))))))))) = true :=
  cover4_step cov230_t_LLLLRRLLRL cov230_t_LLLLRRLLRR
theorem cov230_t_LLLLRRLL : cover4 230 true 42 (splitL (splitL (splitR (splitR (splitL (splitL (splitL (splitL root)))))))) = true :=
  cover4_step cov230_t_LLLLRRLLL cov230_t_LLLLRRLLR
theorem cov230_t_LLLLRRLR : cover4 230 true 42 (splitR (splitL (splitR (splitR (splitL (splitL (splitL (splitL root)))))))) = true := by decide +kernel
theorem cov230_t_LLLLRRL : cover4 230 true 43 (splitL (splitR (splitR (splitL (splitL (splitL (splitL root))))))) = true :=
  cover4_step cov230_t_LLLLRRLL cov230_t_LLLLRRLR
theorem cov230_t_LLLLRRRLL : cover4 230 true 41 (splitL (splitL (splitR (splitR (splitR (splitL (splitL (splitL (splitL root))))))))) = true := by decide +kernel
theorem cov230_t_LLLLRRRLR : cover4 230 true 41 (splitR (splitL (splitR (splitR (splitR (splitL (splitL (splitL (splitL root))))))))) = true := by decide +kernel
theorem cov230_t_LLLLRRRL : cover4 230 true 42 (splitL (splitR (splitR (splitR (splitL (splitL (splitL (splitL root)))))))) = true :=
  cover4_step cov230_t_LLLLRRRLL cov230_t_LLLLRRRLR
theorem cov230_t_LLLLRRRR : cover4 230 true 42 (splitR (splitR (splitR (splitR (splitL (splitL (splitL (splitL root)))))))) = true := by decide +kernel
theorem cov230_t_LLLLRRR : cover4 230 true 43 (splitR (splitR (splitR (splitL (splitL (splitL (splitL root))))))) = true :=
  cover4_step cov230_t_LLLLRRRL cov230_t_LLLLRRRR
theorem cov230_t_LLLLRR : cover4 230 true 44 (splitR (splitR (splitL (splitL (splitL (splitL root)))))) = true :=
  cover4_step cov230_t_LLLLRRL cov230_t_LLLLRRR
theorem cov230_t_LLLLR : cover4 230 true 45 (splitR (splitL (splitL (splitL (splitL root))))) = true :=
  cover4_step cov230_t_LLLLRL cov230_t_LLLLRR
theorem cov230_t_LLLL : cover4 230 true 46 (splitL (splitL (splitL (splitL root)))) = true :=
  cover4_step cov230_t_LLLLL cov230_t_LLLLR
theorem cov230_t_LLLRL : cover4 230 true 45 (splitL (splitR (splitL (splitL (splitL root))))) = true := by decide +kernel
theorem cov230_t_LLLRR : cover4 230 true 45 (splitR (splitR (splitL (splitL (splitL root))))) = true := by decide +kernel
theorem cov230_t_LLLR : cover4 230 true 46 (splitR (splitL (splitL (splitL root)))) = true :=
  cover4_step cov230_t_LLLRL cov230_t_LLLRR
theorem cov230_t_LLL : cover4 230 true 47 (splitL (splitL (splitL root))) = true :=
  cover4_step cov230_t_LLLL cov230_t_LLLR
theorem cov230_t_LLRLL : cover4 230 true 45 (splitL (splitL (splitR (splitL (splitL root))))) = true := by decide +kernel
theorem cov230_t_LLRLR : cover4 230 true 45 (splitR (splitL (splitR (splitL (splitL root))))) = true := by decide +kernel
theorem cov230_t_LLRL : cover4 230 true 46 (splitL (splitR (splitL (splitL root)))) = true :=
  cover4_step cov230_t_LLRLL cov230_t_LLRLR
theorem cov230_t_LLRR : cover4 230 true 46 (splitR (splitR (splitL (splitL root)))) = true := by decide +kernel
theorem cov230_t_LLR : cover4 230 true 47 (splitR (splitL (splitL root))) = true :=
  cover4_step cov230_t_LLRL cov230_t_LLRR
theorem cov230_t_LL : cover4 230 true 48 (splitL (splitL root)) = true :=
  cover4_step cov230_t_LLL cov230_t_LLR
theorem cov230_t_LRLLLLLLLLLLL : cover4 230 true 37 (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitR (splitL root))))))))))))) = true := by decide +kernel
theorem cov230_t_LRLLLLLLLLLLR : cover4 230 true 37 (splitR (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitR (splitL root))))))))))))) = true := by decide +kernel
theorem cov230_t_LRLLLLLLLLLL : cover4 230 true 38 (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitR (splitL root)))))))))))) = true :=
  cover4_step cov230_t_LRLLLLLLLLLLL cov230_t_LRLLLLLLLLLLR
theorem cov230_t_LRLLLLLLLLLR : cover4 230 true 38 (splitR (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitR (splitL root)))))))))))) = true := by decide +kernel
theorem cov230_t_LRLLLLLLLLL : cover4 230 true 39 (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitR (splitL root))))))))))) = true :=
  cover4_step cov230_t_LRLLLLLLLLLL cov230_t_LRLLLLLLLLLR
theorem cov230_t_LRLLLLLLLLR : cover4 230 true 39 (splitR (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitR (splitL root))))))))))) = true := by decide +kernel
theorem cov230_t_LRLLLLLLLL : cover4 230 true 40 (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitR (splitL root)))))))))) = true :=
  cover4_step cov230_t_LRLLLLLLLLL cov230_t_LRLLLLLLLLR
theorem cov230_t_LRLLLLLLLR : cover4 230 true 40 (splitR (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitR (splitL root)))))))))) = true := by decide +kernel
theorem cov230_t_LRLLLLLLL : cover4 230 true 41 (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitR (splitL root))))))))) = true :=
  cover4_step cov230_t_LRLLLLLLLL cov230_t_LRLLLLLLLR
theorem cov230_t_LRLLLLLLRLL : cover4 230 true 39 (splitL (splitL (splitR (splitL (splitL (splitL (splitL (splitL (splitL (splitR (splitL root))))))))))) = true := by decide +kernel
theorem cov230_t_LRLLLLLLRLR : cover4 230 true 39 (splitR (splitL (splitR (splitL (splitL (splitL (splitL (splitL (splitL (splitR (splitL root))))))))))) = true := by decide +kernel
theorem cov230_t_LRLLLLLLRL : cover4 230 true 40 (splitL (splitR (splitL (splitL (splitL (splitL (splitL (splitL (splitR (splitL root)))))))))) = true :=
  cover4_step cov230_t_LRLLLLLLRLL cov230_t_LRLLLLLLRLR
theorem cov230_t_LRLLLLLLRR : cover4 230 true 40 (splitR (splitR (splitL (splitL (splitL (splitL (splitL (splitL (splitR (splitL root)))))))))) = true := by decide +kernel
theorem cov230_t_LRLLLLLLR : cover4 230 true 41 (splitR (splitL (splitL (splitL (splitL (splitL (splitL (splitR (splitL root))))))))) = true :=
  cover4_step cov230_t_LRLLLLLLRL cov230_t_LRLLLLLLRR
theorem cov230_t_LRLLLLLL : cover4 230 true 42 (splitL (splitL (splitL (splitL (splitL (splitL (splitR (splitL root)))))))) = true :=
  cover4_step cov230_t_LRLLLLLLL cov230_t_LRLLLLLLR
theorem cov230_t_LRLLLLLR : cover4 230 true 42 (splitR (splitL (splitL (splitL (splitL (splitL (splitR (splitL root)))))))) = true := by decide +kernel
theorem cov230_t_LRLLLLL : cover4 230 true 43 (splitL (splitL (splitL (splitL (splitL (splitR (splitL root))))))) = true :=
  cover4_step cov230_t_LRLLLLLL cov230_t_LRLLLLLR
theorem cov230_t_LRLLLLRLL : cover4 230 true 41 (splitL (splitL (splitR (splitL (splitL (splitL (splitL (splitR (splitL root))))))))) = true := by decide +kernel
theorem cov230_t_LRLLLLRLR : cover4 230 true 41 (splitR (splitL (splitR (splitL (splitL (splitL (splitL (splitR (splitL root))))))))) = true := by decide +kernel
theorem cov230_t_LRLLLLRL : cover4 230 true 42 (splitL (splitR (splitL (splitL (splitL (splitL (splitR (splitL root)))))))) = true :=
  cover4_step cov230_t_LRLLLLRLL cov230_t_LRLLLLRLR
theorem cov230_t_LRLLLLRR : cover4 230 true 42 (splitR (splitR (splitL (splitL (splitL (splitL (splitR (splitL root)))))))) = true := by decide +kernel
theorem cov230_t_LRLLLLR : cover4 230 true 43 (splitR (splitL (splitL (splitL (splitL (splitR (splitL root))))))) = true :=
  cover4_step cov230_t_LRLLLLRL cov230_t_LRLLLLRR
theorem cov230_t_LRLLLL : cover4 230 true 44 (splitL (splitL (splitL (splitL (splitR (splitL root)))))) = true :=
  cover4_step cov230_t_LRLLLLL cov230_t_LRLLLLR
theorem cov230_t_LRLLLRLLL : cover4 230 true 41 (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitR (splitL root))))))))) = true := by decide +kernel
theorem cov230_t_LRLLLRLLR : cover4 230 true 41 (splitR (splitL (splitL (splitR (splitL (splitL (splitL (splitR (splitL root))))))))) = true := by decide +kernel
theorem cov230_t_LRLLLRLL : cover4 230 true 42 (splitL (splitL (splitR (splitL (splitL (splitL (splitR (splitL root)))))))) = true :=
  cover4_step cov230_t_LRLLLRLLL cov230_t_LRLLLRLLR
theorem cov230_t_LRLLLRLR : cover4 230 true 42 (splitR (splitL (splitR (splitL (splitL (splitL (splitR (splitL root)))))))) = true := by decide +kernel
theorem cov230_t_LRLLLRL : cover4 230 true 43 (splitL (splitR (splitL (splitL (splitL (splitR (splitL root))))))) = true :=
  cover4_step cov230_t_LRLLLRLL cov230_t_LRLLLRLR
theorem cov230_t_LRLLLRR : cover4 230 true 43 (splitR (splitR (splitL (splitL (splitL (splitR (splitL root))))))) = true := by decide +kernel
theorem cov230_t_LRLLLR : cover4 230 true 44 (splitR (splitL (splitL (splitL (splitR (splitL root)))))) = true :=
  cover4_step cov230_t_LRLLLRL cov230_t_LRLLLRR
theorem cov230_t_LRLLL : cover4 230 true 45 (splitL (splitL (splitL (splitR (splitL root))))) = true :=
  cover4_step cov230_t_LRLLLL cov230_t_LRLLLR
theorem cov230_t_LRLLRLLLLL : cover4 230 true 40 (splitL (splitL (splitL (splitL (splitL (splitR (splitL (splitL (splitR (splitL root)))))))))) = true := by decide +kernel
theorem cov230_t_LRLLRLLLLR : cover4 230 true 40 (splitR (splitL (splitL (splitL (splitL (splitR (splitL (splitL (splitR (splitL root)))))))))) = true := by decide +kernel
theorem cov230_t_LRLLRLLLL : cover4 230 true 41 (splitL (splitL (splitL (splitL (splitR (splitL (splitL (splitR (splitL root))))))))) = true :=
  cover4_step cov230_t_LRLLRLLLLL cov230_t_LRLLRLLLLR
theorem cov230_t_LRLLRLLLRL : cover4 230 true 40 (splitL (splitR (splitL (splitL (splitL (splitR (splitL (splitL (splitR (splitL root)))))))))) = true := by decide +kernel
theorem cov230_t_LRLLRLLLRR : cover4 230 true 40 (splitR (splitR (splitL (splitL (splitL (splitR (splitL (splitL (splitR (splitL root)))))))))) = true := by decide +kernel
theorem cov230_t_LRLLRLLLR : cover4 230 true 41 (splitR (splitL (splitL (splitL (splitR (splitL (splitL (splitR (splitL root))))))))) = true :=
  cover4_step cov230_t_LRLLRLLLRL cov230_t_LRLLRLLLRR
theorem cov230_t_LRLLRLLL : cover4 230 true 42 (splitL (splitL (splitL (splitR (splitL (splitL (splitR (splitL root)))))))) = true :=
  cover4_step cov230_t_LRLLRLLLL cov230_t_LRLLRLLLR
theorem cov230_t_LRLLRLLR : cover4 230 true 42 (splitR (splitL (splitL (splitR (splitL (splitL (splitR (splitL root)))))))) = true := by decide +kernel
theorem cov230_t_LRLLRLL : cover4 230 true 43 (splitL (splitL (splitR (splitL (splitL (splitR (splitL root))))))) = true :=
  cover4_step cov230_t_LRLLRLLL cov230_t_LRLLRLLR
theorem cov230_t_LRLLRLR : cover4 230 true 43 (splitR (splitL (splitR (splitL (splitL (splitR (splitL root))))))) = true := by decide +kernel
theorem cov230_t_LRLLRL : cover4 230 true 44 (splitL (splitR (splitL (splitL (splitR (splitL root)))))) = true :=
  cover4_step cov230_t_LRLLRLL cov230_t_LRLLRLR
theorem cov230_t_LRLLRRL : cover4 230 true 43 (splitL (splitR (splitR (splitL (splitL (splitR (splitL root))))))) = true := by decide +kernel
theorem cov230_t_LRLLRRR : cover4 230 true 43 (splitR (splitR (splitR (splitL (splitL (splitR (splitL root))))))) = true := by decide +kernel
theorem cov230_t_LRLLRR : cover4 230 true 44 (splitR (splitR (splitL (splitL (splitR (splitL root)))))) = true :=
  cover4_step cov230_t_LRLLRRL cov230_t_LRLLRRR
theorem cov230_t_LRLLR : cover4 230 true 45 (splitR (splitL (splitL (splitR (splitL root))))) = true :=
  cover4_step cov230_t_LRLLRL cov230_t_LRLLRR
theorem cov230_t_LRLL : cover4 230 true 46 (splitL (splitL (splitR (splitL root)))) = true :=
  cover4_step cov230_t_LRLLL cov230_t_LRLLR
theorem cov230_t_LRLR : cover4 230 true 46 (splitR (splitL (splitR (splitL root)))) = true := by decide +kernel
theorem cov230_t_LRL : cover4 230 true 47 (splitL (splitR (splitL root))) = true :=
  cover4_step cov230_t_LRLL cov230_t_LRLR
theorem cov230_t_LRRLLL : cover4 230 true 44 (splitL (splitL (splitL (splitR (splitR (splitL root)))))) = true := by decide +kernel
theorem cov230_t_LRRLLR : cover4 230 true 44 (splitR (splitL (splitL (splitR (splitR (splitL root)))))) = true := by decide +kernel
theorem cov230_t_LRRLL : cover4 230 true 45 (splitL (splitL (splitR (splitR (splitL root))))) = true :=
  cover4_step cov230_t_LRRLLL cov230_t_LRRLLR
theorem cov230_t_LRRLR : cover4 230 true 45 (splitR (splitL (splitR (splitR (splitL root))))) = true := by decide +kernel
theorem cov230_t_LRRL : cover4 230 true 46 (splitL (splitR (splitR (splitL root)))) = true :=
  cover4_step cov230_t_LRRLL cov230_t_LRRLR
theorem cov230_t_LRRR : cover4 230 true 46 (splitR (splitR (splitR (splitL root)))) = true := by decide +kernel
theorem cov230_t_LRR : cover4 230 true 47 (splitR (splitR (splitL root))) = true :=
  cover4_step cov230_t_LRRL cov230_t_LRRR
theorem cov230_t_LR : cover4 230 true 48 (splitR (splitL root)) = true :=
  cover4_step cov230_t_LRL cov230_t_LRR
theorem cov230_t_L : cover4 230 true 49 (splitL root) = true :=
  cover4_step cov230_t_LL cov230_t_LR
theorem cov230_t_RLLLLLLLLLLLLL : cover4 230 true 36 (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitR root)))))))))))))) = true := by decide +kernel
theorem cov230_t_RLLLLLLLLLLLLRLLL : cover4 230 true 33 (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitR root))))))))))))))))) = true := by decide +kernel
theorem cov230_t_RLLLLLLLLLLLLRLLR : cover4 230 true 33 (splitR (splitL (splitL (splitR (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitR root))))))))))))))))) = true := by decide +kernel
theorem cov230_t_RLLLLLLLLLLLLRLL : cover4 230 true 34 (splitL (splitL (splitR (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitR root)))))))))))))))) = true :=
  cover4_step cov230_t_RLLLLLLLLLLLLRLLL cov230_t_RLLLLLLLLLLLLRLLR
theorem cov230_t_RLLLLLLLLLLLLRLR : cover4 230 true 34 (splitR (splitL (splitR (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitR root)))))))))))))))) = true := by decide +kernel
theorem cov230_t_RLLLLLLLLLLLLRL : cover4 230 true 35 (splitL (splitR (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitR root))))))))))))))) = true :=
  cover4_step cov230_t_RLLLLLLLLLLLLRLL cov230_t_RLLLLLLLLLLLLRLR
theorem cov230_t_RLLLLLLLLLLLLRR : cover4 230 true 35 (splitR (splitR (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitR root))))))))))))))) = true := by decide +kernel
theorem cov230_t_RLLLLLLLLLLLLR : cover4 230 true 36 (splitR (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitR root)))))))))))))) = true :=
  cover4_step cov230_t_RLLLLLLLLLLLLRL cov230_t_RLLLLLLLLLLLLRR
theorem cov230_t_RLLLLLLLLLLLL : cover4 230 true 37 (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitR root))))))))))))) = true :=
  cover4_step cov230_t_RLLLLLLLLLLLLL cov230_t_RLLLLLLLLLLLLR
theorem cov230_t_RLLLLLLLLLLLRL : cover4 230 true 36 (splitL (splitR (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitR root)))))))))))))) = true := by decide +kernel
theorem cov230_t_RLLLLLLLLLLLRRLL : cover4 230 true 34 (splitL (splitL (splitR (splitR (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitR root)))))))))))))))) = true := by decide +kernel
theorem cov230_t_RLLLLLLLLLLLRRLR : cover4 230 true 34 (splitR (splitL (splitR (splitR (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitR root)))))))))))))))) = true := by decide +kernel
theorem cov230_t_RLLLLLLLLLLLRRL : cover4 230 true 35 (splitL (splitR (splitR (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitR root))))))))))))))) = true :=
  cover4_step cov230_t_RLLLLLLLLLLLRRLL cov230_t_RLLLLLLLLLLLRRLR
theorem cov230_t_RLLLLLLLLLLLRRR : cover4 230 true 35 (splitR (splitR (splitR (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitR root))))))))))))))) = true := by decide +kernel
theorem cov230_t_RLLLLLLLLLLLRR : cover4 230 true 36 (splitR (splitR (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitR root)))))))))))))) = true :=
  cover4_step cov230_t_RLLLLLLLLLLLRRL cov230_t_RLLLLLLLLLLLRRR
theorem cov230_t_RLLLLLLLLLLLR : cover4 230 true 37 (splitR (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitR root))))))))))))) = true :=
  cover4_step cov230_t_RLLLLLLLLLLLRL cov230_t_RLLLLLLLLLLLRR
theorem cov230_t_RLLLLLLLLLLL : cover4 230 true 38 (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitR root)))))))))))) = true :=
  cover4_step cov230_t_RLLLLLLLLLLLL cov230_t_RLLLLLLLLLLLR
theorem cov230_t_RLLLLLLLLLLR : cover4 230 true 38 (splitR (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitR root)))))))))))) = true := by decide +kernel
theorem cov230_t_RLLLLLLLLLL : cover4 230 true 39 (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitR root))))))))))) = true :=
  cover4_step cov230_t_RLLLLLLLLLLL cov230_t_RLLLLLLLLLLR
theorem cov230_t_RLLLLLLLLLR : cover4 230 true 39 (splitR (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitR root))))))))))) = true := by decide +kernel
theorem cov230_t_RLLLLLLLLL : cover4 230 true 40 (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitR root)))))))))) = true :=
  cover4_step cov230_t_RLLLLLLLLLL cov230_t_RLLLLLLLLLR
theorem cov230_t_RLLLLLLLLRLLLLLLLL : cover4 230 true 32 (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitR root)))))))))))))))))) = true := by decide +kernel
theorem cov230_t_RLLLLLLLLRLLLLLLLR : cover4 230 true 32 (splitR (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitR root)))))))))))))))))) = true := by decide +kernel
theorem cov230_t_RLLLLLLLLRLLLLLLL : cover4 230 true 33 (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitR root))))))))))))))))) = true :=
  cover4_step cov230_t_RLLLLLLLLRLLLLLLLL cov230_t_RLLLLLLLLRLLLLLLLR
theorem cov230_t_RLLLLLLLLRLLLLLLRL : cover4 230 true 32 (splitL (splitR (splitL (splitL (splitL (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitR root)))))))))))))))))) = true := by decide +kernel
theorem cov230_t_RLLLLLLLLRLLLLLLRR : cover4 230 true 32 (splitR (splitR (splitL (splitL (splitL (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitR root)))))))))))))))))) = true := by decide +kernel
theorem cov230_t_RLLLLLLLLRLLLLLLR : cover4 230 true 33 (splitR (splitL (splitL (splitL (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitR root))))))))))))))))) = true :=
  cover4_step cov230_t_RLLLLLLLLRLLLLLLRL cov230_t_RLLLLLLLLRLLLLLLRR
theorem cov230_t_RLLLLLLLLRLLLLLL : cover4 230 true 34 (splitL (splitL (splitL (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitR root)))))))))))))))) = true :=
  cover4_step cov230_t_RLLLLLLLLRLLLLLLL cov230_t_RLLLLLLLLRLLLLLLR
theorem cov230_t_RLLLLLLLLRLLLLLR : cover4 230 true 34 (splitR (splitL (splitL (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitR root)))))))))))))))) = true := by decide +kernel
theorem cov230_t_RLLLLLLLLRLLLLL : cover4 230 true 35 (splitL (splitL (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitR root))))))))))))))) = true :=
  cover4_step cov230_t_RLLLLLLLLRLLLLLL cov230_t_RLLLLLLLLRLLLLLR
theorem cov230_t_RLLLLLLLLRLLLLR : cover4 230 true 35 (splitR (splitL (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitR root))))))))))))))) = true := by decide +kernel
theorem cov230_t_RLLLLLLLLRLLLL : cover4 230 true 36 (splitL (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitR root)))))))))))))) = true :=
  cover4_step cov230_t_RLLLLLLLLRLLLLL cov230_t_RLLLLLLLLRLLLLR
theorem cov230_t_RLLLLLLLLRLLLRLLLL : cover4 230 true 32 (splitL (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitR root)))))))))))))))))) = true := by decide +kernel
theorem cov230_t_RLLLLLLLLRLLLRLLLR : cover4 230 true 32 (splitR (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitR root)))))))))))))))))) = true := by decide +kernel
theorem cov230_t_RLLLLLLLLRLLLRLLL : cover4 230 true 33 (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitR root))))))))))))))))) = true :=
  cover4_step cov230_t_RLLLLLLLLRLLLRLLLL cov230_t_RLLLLLLLLRLLLRLLLR
theorem cov230_t_RLLLLLLLLRLLLRLLRL : cover4 230 true 32 (splitL (splitR (splitL (splitL (splitR (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitR root)))))))))))))))))) = true := by decide +kernel
theorem cov230_t_RLLLLLLLLRLLLRLLRR : cover4 230 true 32 (splitR (splitR (splitL (splitL (splitR (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitR root)))))))))))))))))) = true := by decide +kernel
theorem cov230_t_RLLLLLLLLRLLLRLLR : cover4 230 true 33 (splitR (splitL (splitL (splitR (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitR root))))))))))))))))) = true :=
  cover4_step cov230_t_RLLLLLLLLRLLLRLLRL cov230_t_RLLLLLLLLRLLLRLLRR
theorem cov230_t_RLLLLLLLLRLLLRLL : cover4 230 true 34 (splitL (splitL (splitR (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitR root)))))))))))))))) = true :=
  cover4_step cov230_t_RLLLLLLLLRLLLRLLL cov230_t_RLLLLLLLLRLLLRLLR
theorem cov230_t_RLLLLLLLLRLLLRLR : cover4 230 true 34 (splitR (splitL (splitR (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitR root)))))))))))))))) = true := by decide +kernel
theorem cov230_t_RLLLLLLLLRLLLRL : cover4 230 true 35 (splitL (splitR (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitR root))))))))))))))) = true :=
  cover4_step cov230_t_RLLLLLLLLRLLLRLL cov230_t_RLLLLLLLLRLLLRLR
theorem cov230_t_RLLLLLLLLRLLLRR : cover4 230 true 35 (splitR (splitR (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitR root))))))))))))))) = true := by decide +kernel
theorem cov230_t_RLLLLLLLLRLLLR : cover4 230 true 36 (splitR (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitR root)))))))))))))) = true :=
  cover4_step cov230_t_RLLLLLLLLRLLLRL cov230_t_RLLLLLLLLRLLLRR
theorem cov230_t_RLLLLLLLLRLLL : cover4 230 true 37 (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitR root))))))))))))) = true :=
  cover4_step cov230_t_RLLLLLLLLRLLLL cov230_t_RLLLLLLLLRLLLR
theorem cov230_t_RLLLLLLLLRLLRLLLLL : cover4 230 true 32 (splitL (splitL (splitL (splitL (splitL (splitR (splitL (splitL (splitR (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitR root)))))))))))))))))) = true := by decide +kernel
theorem cov230_t_RLLLLLLLLRLLRLLLLR : cover4 230 true 32 (splitR (splitL (splitL (splitL (splitL (splitR (splitL (splitL (splitR (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitR root)))))))))))))))))) = true := by decide +kernel
theorem cov230_t_RLLLLLLLLRLLRLLLL : cover4 230 true 33 (splitL (splitL (splitL (splitL (splitR (splitL (splitL (splitR (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitR root))))))))))))))))) = true :=
  cover4_step cov230_t_RLLLLLLLLRLLRLLLLL cov230_t_RLLLLLLLLRLLRLLLLR
theorem cov230_t_RLLLLLLLLRLLRLLLRL : cover4 230 true 32 (splitL (splitR (splitL (splitL (splitL (splitR (splitL (splitL (splitR (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitR root)))))))))))))))))) = true := by decide +kernel
theorem cov230_t_RLLLLLLLLRLLRLLLRR : cover4 230 true 32 (splitR (splitR (splitL (splitL (splitL (splitR (splitL (splitL (splitR (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitR root)))))))))))))))))) = true := by decide +kernel
theorem cov230_t_RLLLLLLLLRLLRLLLR : cover4 230 true 33 (splitR (splitL (splitL (splitL (splitR (splitL (splitL (splitR (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitR root))))))))))))))))) = true :=
  cover4_step cov230_t_RLLLLLLLLRLLRLLLRL cov230_t_RLLLLLLLLRLLRLLLRR
theorem cov230_t_RLLLLLLLLRLLRLLL : cover4 230 true 34 (splitL (splitL (splitL (splitR (splitL (splitL (splitR (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitR root)))))))))))))))) = true :=
  cover4_step cov230_t_RLLLLLLLLRLLRLLLL cov230_t_RLLLLLLLLRLLRLLLR
theorem cov230_t_RLLLLLLLLRLLRLLR : cover4 230 true 34 (splitR (splitL (splitL (splitR (splitL (splitL (splitR (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitR root)))))))))))))))) = true := by decide +kernel
theorem cov230_t_RLLLLLLLLRLLRLL : cover4 230 true 35 (splitL (splitL (splitR (splitL (splitL (splitR (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitR root))))))))))))))) = true :=
  cover4_step cov230_t_RLLLLLLLLRLLRLLL cov230_t_RLLLLLLLLRLLRLLR
theorem cov230_t_RLLLLLLLLRLLRLR : cover4 230 true 35 (splitR (splitL (splitR (splitL (splitL (splitR (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitR root))))))))))))))) = true := by decide +kernel
theorem cov230_t_RLLLLLLLLRLLRL : cover4 230 true 36 (splitL (splitR (splitL (splitL (splitR (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitR root)))))))))))))) = true :=
  cover4_step cov230_t_RLLLLLLLLRLLRLL cov230_t_RLLLLLLLLRLLRLR
theorem cov230_t_RLLLLLLLLRLLRRLLLL : cover4 230 true 32 (splitL (splitL (splitL (splitL (splitR (splitR (splitL (splitL (splitR (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitR root)))))))))))))))))) = true := by decide +kernel
theorem cov230_t_RLLLLLLLLRLLRRLLLR : cover4 230 true 32 (splitR (splitL (splitL (splitL (splitR (splitR (splitL (splitL (splitR (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitR root)))))))))))))))))) = true := by decide +kernel
theorem cov230_t_RLLLLLLLLRLLRRLLL : cover4 230 true 33 (splitL (splitL (splitL (splitR (splitR (splitL (splitL (splitR (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitR root))))))))))))))))) = true :=
  cover4_step cov230_t_RLLLLLLLLRLLRRLLLL cov230_t_RLLLLLLLLRLLRRLLLR
theorem cov230_t_RLLLLLLLLRLLRRLLRL : cover4 230 true 32 (splitL (splitR (splitL (splitL (splitR (splitR (splitL (splitL (splitR (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitR root)))))))))))))))))) = true := by decide +kernel
theorem cov230_t_RLLLLLLLLRLLRRLLRR : cover4 230 true 32 (splitR (splitR (splitL (splitL (splitR (splitR (splitL (splitL (splitR (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitR root)))))))))))))))))) = true := by decide +kernel
theorem cov230_t_RLLLLLLLLRLLRRLLR : cover4 230 true 33 (splitR (splitL (splitL (splitR (splitR (splitL (splitL (splitR (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitR root))))))))))))))))) = true :=
  cover4_step cov230_t_RLLLLLLLLRLLRRLLRL cov230_t_RLLLLLLLLRLLRRLLRR
theorem cov230_t_RLLLLLLLLRLLRRLL : cover4 230 true 34 (splitL (splitL (splitR (splitR (splitL (splitL (splitR (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitR root)))))))))))))))) = true :=
  cover4_step cov230_t_RLLLLLLLLRLLRRLLL cov230_t_RLLLLLLLLRLLRRLLR
theorem cov230_t_RLLLLLLLLRLLRRLR : cover4 230 true 34 (splitR (splitL (splitR (splitR (splitL (splitL (splitR (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitR root)))))))))))))))) = true := by decide +kernel
theorem cov230_t_RLLLLLLLLRLLRRL : cover4 230 true 35 (splitL (splitR (splitR (splitL (splitL (splitR (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitR root))))))))))))))) = true :=
  cover4_step cov230_t_RLLLLLLLLRLLRRLL cov230_t_RLLLLLLLLRLLRRLR
theorem cov230_t_RLLLLLLLLRLLRRR : cover4 230 true 35 (splitR (splitR (splitR (splitL (splitL (splitR (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitR root))))))))))))))) = true := by decide +kernel
theorem cov230_t_RLLLLLLLLRLLRR : cover4 230 true 36 (splitR (splitR (splitL (splitL (splitR (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitR root)))))))))))))) = true :=
  cover4_step cov230_t_RLLLLLLLLRLLRRL cov230_t_RLLLLLLLLRLLRRR
theorem cov230_t_RLLLLLLLLRLLR : cover4 230 true 37 (splitR (splitL (splitL (splitR (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitR root))))))))))))) = true :=
  cover4_step cov230_t_RLLLLLLLLRLLRL cov230_t_RLLLLLLLLRLLRR
theorem cov230_t_RLLLLLLLLRLL : cover4 230 true 38 (splitL (splitL (splitR (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitR root)))))))))))) = true :=
  cover4_step cov230_t_RLLLLLLLLRLLL cov230_t_RLLLLLLLLRLLR
theorem cov230_t_RLLLLLLLLRLR : cover4 230 true 38 (splitR (splitL (splitR (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitR root)))))))))))) = true := by decide +kernel
theorem cov230_t_RLLLLLLLLRL : cover4 230 true 39 (splitL (splitR (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitR root))))))))))) = true :=
  cover4_step cov230_t_RLLLLLLLLRLL cov230_t_RLLLLLLLLRLR
theorem cov230_t_RLLLLLLLLRRLL : cover4 230 true 37 (splitL (splitL (splitR (splitR (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitR root))))))))))))) = true := by decide +kernel
theorem cov230_t_RLLLLLLLLRRLR : cover4 230 true 37 (splitR (splitL (splitR (splitR (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitR root))))))))))))) = true := by decide +kernel
theorem cov230_t_RLLLLLLLLRRL : cover4 230 true 38 (splitL (splitR (splitR (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitR root)))))))))))) = true :=
  cover4_step cov230_t_RLLLLLLLLRRLL cov230_t_RLLLLLLLLRRLR
theorem cov230_t_RLLLLLLLLRRR : cover4 230 true 38 (splitR (splitR (splitR (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitR root)))))))))))) = true := by decide +kernel
theorem cov230_t_RLLLLLLLLRR : cover4 230 true 39 (splitR (splitR (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitR root))))))))))) = true :=
  cover4_step cov230_t_RLLLLLLLLRRL cov230_t_RLLLLLLLLRRR
theorem cov230_t_RLLLLLLLLR : cover4 230 true 40 (splitR (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitR root)))))))))) = true :=
  cover4_step cov230_t_RLLLLLLLLRL cov230_t_RLLLLLLLLRR
theorem cov230_t_RLLLLLLLL : cover4 230 true 41 (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitR root))))))))) = true :=
  cover4_step cov230_t_RLLLLLLLLL cov230_t_RLLLLLLLLR
theorem cov230_t_RLLLLLLLRLLLLL : cover4 230 true 36 (splitL (splitL (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitR root)))))))))))))) = true := by decide +kernel
theorem cov230_t_RLLLLLLLRLLLLRLLL : cover4 230 true 33 (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitR root))))))))))))))))) = true := by decide +kernel
theorem cov230_t_RLLLLLLLRLLLLRLLR : cover4 230 true 33 (splitR (splitL (splitL (splitR (splitL (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitR root))))))))))))))))) = true := by decide +kernel
theorem cov230_t_RLLLLLLLRLLLLRLL : cover4 230 true 34 (splitL (splitL (splitR (splitL (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitR root)))))))))))))))) = true :=
  cover4_step cov230_t_RLLLLLLLRLLLLRLLL cov230_t_RLLLLLLLRLLLLRLLR
theorem cov230_t_RLLLLLLLRLLLLRLR : cover4 230 true 34 (splitR (splitL (splitR (splitL (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitR root)))))))))))))))) = true := by decide +kernel
theorem cov230_t_RLLLLLLLRLLLLRL : cover4 230 true 35 (splitL (splitR (splitL (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitR root))))))))))))))) = true :=
  cover4_step cov230_t_RLLLLLLLRLLLLRLL cov230_t_RLLLLLLLRLLLLRLR
theorem cov230_t_RLLLLLLLRLLLLRR : cover4 230 true 35 (splitR (splitR (splitL (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitR root))))))))))))))) = true := by decide +kernel
theorem cov230_t_RLLLLLLLRLLLLR : cover4 230 true 36 (splitR (splitL (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitR root)))))))))))))) = true :=
  cover4_step cov230_t_RLLLLLLLRLLLLRL cov230_t_RLLLLLLLRLLLLRR
theorem cov230_t_RLLLLLLLRLLLL : cover4 230 true 37 (splitL (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitR root))))))))))))) = true :=
  cover4_step cov230_t_RLLLLLLLRLLLLL cov230_t_RLLLLLLLRLLLLR
theorem cov230_t_RLLLLLLLRLLLRL : cover4 230 true 36 (splitL (splitR (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitR root)))))))))))))) = true := by decide +kernel
theorem cov230_t_RLLLLLLLRLLLRRLLL : cover4 230 true 33 (splitL (splitL (splitL (splitR (splitR (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitR root))))))))))))))))) = true := by decide +kernel
theorem cov230_t_RLLLLLLLRLLLRRLLR : cover4 230 true 33 (splitR (splitL (splitL (splitR (splitR (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitR root))))))))))))))))) = true := by decide +kernel
theorem cov230_t_RLLLLLLLRLLLRRLL : cover4 230 true 34 (splitL (splitL (splitR (splitR (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitR root)))))))))))))))) = true :=
  cover4_step cov230_t_RLLLLLLLRLLLRRLLL cov230_t_RLLLLLLLRLLLRRLLR
theorem cov230_t_RLLLLLLLRLLLRRLR : cover4 230 true 34 (splitR (splitL (splitR (splitR (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitR root)))))))))))))))) = true := by decide +kernel
theorem cov230_t_RLLLLLLLRLLLRRL : cover4 230 true 35 (splitL (splitR (splitR (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitR root))))))))))))))) = true :=
  cover4_step cov230_t_RLLLLLLLRLLLRRLL cov230_t_RLLLLLLLRLLLRRLR
theorem cov230_t_RLLLLLLLRLLLRRR : cover4 230 true 35 (splitR (splitR (splitR (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitR root))))))))))))))) = true := by decide +kernel
theorem cov230_t_RLLLLLLLRLLLRR : cover4 230 true 36 (splitR (splitR (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitR root)))))))))))))) = true :=
  cover4_step cov230_t_RLLLLLLLRLLLRRL cov230_t_RLLLLLLLRLLLRRR
theorem cov230_t_RLLLLLLLRLLLR : cover4 230 true 37 (splitR (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitR root))))))))))))) = true :=
  cover4_step cov230_t_RLLLLLLLRLLLRL cov230_t_RLLLLLLLRLLLRR
theorem cov230_t_RLLLLLLLRLLL : cover4 230 true 38 (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitR root)))))))))))) = true :=
  cover4_step cov230_t_RLLLLLLLRLLLL cov230_t_RLLLLLLLRLLLR
theorem cov230_t_RLLLLLLLRLLR : cover4 230 true 38 (splitR (splitL (splitL (splitR (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitR root)))))))))))) = true := by decide +kernel
theorem cov230_t_RLLLLLLLRLL : cover4 230 true 39 (splitL (splitL (splitR (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitR root))))))))))) = true :=
  cover4_step cov230_t_RLLLLLLLRLLL cov230_t_RLLLLLLLRLLR
theorem cov230_t_RLLLLLLLRLR : cover4 230 true 39 (splitR (splitL (splitR (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitR root))))))))))) = true := by decide +kernel
theorem cov230_t_RLLLLLLLRL : cover4 230 true 40 (splitL (splitR (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitR root)))))))))) = true :=
  cover4_step cov230_t_RLLLLLLLRLL cov230_t_RLLLLLLLRLR
theorem cov230_t_RLLLLLLLRRLLLLLLLL : cover4 230 true 32 (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitR (splitR (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitR root)))))))))))))))))) = true := by decide +kernel
theorem cov230_t_RLLLLLLLRRLLLLLLLR : cover4 230 true 32 (splitR (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitR (splitR (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitR root)))))))))))))))))) = true := by decide +kernel
theorem cov230_t_RLLLLLLLRRLLLLLLL : cover4 230 true 33 (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitR (splitR (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitR root))))))))))))))))) = true :=
  cover4_step cov230_t_RLLLLLLLRRLLLLLLLL cov230_t_RLLLLLLLRRLLLLLLLR
theorem cov230_t_RLLLLLLLRRLLLLLLRL : cover4 230 true 32 (splitL (splitR (splitL (splitL (splitL (splitL (splitL (splitL (splitR (splitR (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitR root)))))))))))))))))) = true := by decide +kernel
theorem cov230_t_RLLLLLLLRRLLLLLLRR : cover4 230 true 32 (splitR (splitR (splitL (splitL (splitL (splitL (splitL (splitL (splitR (splitR (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitR root)))))))))))))))))) = true := by decide +kernel
theorem cov230_t_RLLLLLLLRRLLLLLLR : cover4 230 true 33 (splitR (splitL (splitL (splitL (splitL (splitL (splitL (splitR (splitR (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitR root))))))))))))))))) = true :=
  cover4_step cov230_t_RLLLLLLLRRLLLLLLRL cov230_t_RLLLLLLLRRLLLLLLRR
theorem cov230_t_RLLLLLLLRRLLLLLL : cover4 230 true 34 (splitL (splitL (splitL (splitL (splitL (splitL (splitR (splitR (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitR root)))))))))))))))) = true :=
  cover4_step cov230_t_RLLLLLLLRRLLLLLLL cov230_t_RLLLLLLLRRLLLLLLR
theorem cov230_t_RLLLLLLLRRLLLLLR : cover4 230 true 34 (splitR (splitL (splitL (splitL (splitL (splitL (splitR (splitR (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitR root)))))))))))))))) = true := by decide +kernel
theorem cov230_t_RLLLLLLLRRLLLLL : cover4 230 true 35 (splitL (splitL (splitL (splitL (splitL (splitR (splitR (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitR root))))))))))))))) = true :=
  cover4_step cov230_t_RLLLLLLLRRLLLLLL cov230_t_RLLLLLLLRRLLLLLR
theorem cov230_t_RLLLLLLLRRLLLLR : cover4 230 true 35 (splitR (splitL (splitL (splitL (splitL (splitR (splitR (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitR root))))))))))))))) = true := by decide +kernel
theorem cov230_t_RLLLLLLLRRLLLL : cover4 230 true 36 (splitL (splitL (splitL (splitL (splitR (splitR (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitR root)))))))))))))) = true :=
  cover4_step cov230_t_RLLLLLLLRRLLLLL cov230_t_RLLLLLLLRRLLLLR
theorem cov230_t_RLLLLLLLRRLLLRLLLLL : cover4 230 true 31 (splitL (splitL (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitR (splitR (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitR root))))))))))))))))))) = true := by decide +kernel
theorem cov230_t_RLLLLLLLRRLLLRLLLLR : cover4 230 true 31 (splitR (splitL (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitR (splitR (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitR root))))))))))))))))))) = true := by decide +kernel
theorem cov230_t_RLLLLLLLRRLLLRLLLL : cover4 230 true 32 (splitL (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitR (splitR (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitR root)))))))))))))))))) = true :=
  cover4_step cov230_t_RLLLLLLLRRLLLRLLLLL cov230_t_RLLLLLLLRRLLLRLLLLR
theorem cov230_t_RLLLLLLLRRLLLRLLLR : cover4 230 true 32 (splitR (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitR (splitR (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitR root)))))))))))))))))) = true := by decide +kernel
theorem cov230_t_RLLLLLLLRRLLLRLLL : cover4 230 true 33 (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitR (splitR (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitR root))))))))))))))))) = true :=
  cover4_step cov230_t_RLLLLLLLRRLLLRLLLL cov230_t_RLLLLLLLRRLLLRLLLR
theorem cov230_t_RLLLLLLLRRLLLRLLRLL : cover4 230 true 31 (splitL (splitL (splitR (splitL (splitL (splitR (splitL (splitL (splitL (splitR (splitR (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitR root))))))))))))))))))) = true := by decide +kernel
theorem cov230_t_RLLLLLLLRRLLLRLLRLR : cover4 230 true 31 (splitR (splitL (splitR (splitL (splitL (splitR (splitL (splitL (splitL (splitR (splitR (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitR root))))))))))))))))))) = true := by decide +kernel
theorem cov230_t_RLLLLLLLRRLLLRLLRL : cover4 230 true 32 (splitL (splitR (splitL (splitL (splitR (splitL (splitL (splitL (splitR (splitR (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitR root)))))))))))))))))) = true :=
  cover4_step cov230_t_RLLLLLLLRRLLLRLLRLL cov230_t_RLLLLLLLRRLLLRLLRLR
theorem cov230_t_RLLLLLLLRRLLLRLLRR : cover4 230 true 32 (splitR (splitR (splitL (splitL (splitR (splitL (splitL (splitL (splitR (splitR (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitR root)))))))))))))))))) = true := by decide +kernel
theorem cov230_t_RLLLLLLLRRLLLRLLR : cover4 230 true 33 (splitR (splitL (splitL (splitR (splitL (splitL (splitL (splitR (splitR (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitR root))))))))))))))))) = true :=
  cover4_step cov230_t_RLLLLLLLRRLLLRLLRL cov230_t_RLLLLLLLRRLLLRLLRR
theorem cov230_t_RLLLLLLLRRLLLRLL : cover4 230 true 34 (splitL (splitL (splitR (splitL (splitL (splitL (splitR (splitR (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitR root)))))))))))))))) = true :=
  cover4_step cov230_t_RLLLLLLLRRLLLRLLL cov230_t_RLLLLLLLRRLLLRLLR
theorem cov230_t_RLLLLLLLRRLLLRLR : cover4 230 true 34 (splitR (splitL (splitR (splitL (splitL (splitL (splitR (splitR (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitR root)))))))))))))))) = true := by decide +kernel
theorem cov230_t_RLLLLLLLRRLLLRL : cover4 230 true 35 (splitL (splitR (splitL (splitL (splitL (splitR (splitR (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitR root))))))))))))))) = true :=
  cover4_step cov230_t_RLLLLLLLRRLLLRLL cov230_t_RLLLLLLLRRLLLRLR
theorem cov230_t_RLLLLLLLRRLLLRR : cover4 230 true 35 (splitR (splitR (splitL (splitL (splitL (splitR (splitR (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitR root))))))))))))))) = true := by decide +kernel
theorem cov230_t_RLLLLLLLRRLLLR : cover4 230 true 36 (splitR (splitL (splitL (splitL (splitR (splitR (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitR root)))))))))))))) = true :=
  cover4_step cov230_t_RLLLLLLLRRLLLRL cov230_t_RLLLLLLLRRLLLRR
theorem cov230_t_RLLLLLLLRRLLL : cover4 230 true 37 (splitL (splitL (splitL (splitR (splitR (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitR root))))))))))))) = true :=
  cover4_step cov230_t_RLLLLLLLRRLLLL cov230_t_RLLLLLLLRRLLLR
theorem cov230_t_RLLLLLLLRRLLRLLLLL : cover4 230 true 32 (splitL (splitL (splitL (splitL (splitL (splitR (splitL (splitL (splitR (splitR (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitR root)))))))))))))))))) = true := by decide +kernel
theorem cov230_t_RLLLLLLLRRLLRLLLLRL : cover4 230 true 31 (splitL (splitR (splitL (splitL (splitL (splitL (splitR (splitL (splitL (splitR (splitR (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitR root))))))))))))))))))) = true := by decide +kernel
theorem cov230_t_RLLLLLLLRRLLRLLLLRR : cover4 230 true 31 (splitR (splitR (splitL (splitL (splitL (splitL (splitR (splitL (splitL (splitR (splitR (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitR root))))))))))))))))))) = true := by decide +kernel
theorem cov230_t_RLLLLLLLRRLLRLLLLR : cover4 230 true 32 (splitR (splitL (splitL (splitL (splitL (splitR (splitL (splitL (splitR (splitR (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitR root)))))))))))))))))) = true :=
  cover4_step cov230_t_RLLLLLLLRRLLRLLLLRL cov230_t_RLLLLLLLRRLLRLLLLRR
theorem cov230_t_RLLLLLLLRRLLRLLLL : cover4 230 true 33 (splitL (splitL (splitL (splitL (splitR (splitL (splitL (splitR (splitR (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitR root))))))))))))))))) = true :=
  cover4_step cov230_t_RLLLLLLLRRLLRLLLLL cov230_t_RLLLLLLLRRLLRLLLLR
theorem cov230_t_RLLLLLLLRRLLRLLLRL : cover4 230 true 32 (splitL (splitR (splitL (splitL (splitL (splitR (splitL (splitL (splitR (splitR (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitR root)))))))))))))))))) = true := by decide +kernel
theorem cov230_t_RLLLLLLLRRLLRLLLRRL : cover4 230 true 31 (splitL (splitR (splitR (splitL (splitL (splitL (splitR (splitL (splitL (splitR (splitR (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitR root))))))))))))))))))) = true := by decide +kernel
theorem cov230_t_RLLLLLLLRRLLRLLLRRR : cover4 230 true 31 (splitR (splitR (splitR (splitL (splitL (splitL (splitR (splitL (splitL (splitR (splitR (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitR root))))))))))))))))))) = true := by decide +kernel
theorem cov230_t_RLLLLLLLRRLLRLLLRR : cover4 230 true 32 (splitR (splitR (splitL (splitL (splitL (splitR (splitL (splitL (splitR (splitR (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitR root)))))))))))))))))) = true :=
  cover4_step cov230_t_RLLLLLLLRRLLRLLLRRL cov230_t_RLLLLLLLRRLLRLLLRRR
theorem cov230_t_RLLLLLLLRRLLRLLLR : cover4 230 true 33 (splitR (splitL (splitL (splitL (splitR (splitL (splitL (splitR (splitR (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitR root))))))))))))))))) = true :=
  cover4_step cov230_t_RLLLLLLLRRLLRLLLRL cov230_t_RLLLLLLLRRLLRLLLRR
theorem cov230_t_RLLLLLLLRRLLRLLL : cover4 230 true 34 (splitL (splitL (splitL (splitR (splitL (splitL (splitR (splitR (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitR root)))))))))))))))) = true :=
  cover4_step cov230_t_RLLLLLLLRRLLRLLLL cov230_t_RLLLLLLLRRLLRLLLR
theorem cov230_t_RLLLLLLLRRLLRLLR : cover4 230 true 34 (splitR (splitL (splitL (splitR (splitL (splitL (splitR (splitR (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitR root)))))))))))))))) = true := by decide +kernel
theorem cov230_t_RLLLLLLLRRLLRLL : cover4 230 true 35 (splitL (splitL (splitR (splitL (splitL (splitR (splitR (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitR root))))))))))))))) = true :=
  cover4_step cov230_t_RLLLLLLLRRLLRLLL cov230_t_RLLLLLLLRRLLRLLR
theorem cov230_t_RLLLLLLLRRLLRLR : cover4 230 true 35 (splitR (splitL (splitR (splitL (splitL (splitR (splitR (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitR root))))))))))))))) = true := by decide +kernel
theorem cov230_t_RLLLLLLLRRLLRL : cover4 230 true 36 (splitL (splitR (splitL (splitL (splitR (splitR (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitR root)))))))))))))) = true :=
  cover4_step cov230_t_RLLLLLLLRRLLRLL cov230_t_RLLLLLLLRRLLRLR
theorem cov230_t_RLLLLLLLRRLLRRLLLLL : cover4 230 true 31 (splitL (splitL (splitL (splitL (splitL (splitR (splitR (splitL (splitL (splitR (splitR (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitR root))))))))))))))))))) = true := by decide +kernel
theorem cov230_t_RLLLLLLLRRLLRRLLLLR : cover4 230 true 31 (splitR (splitL (splitL (splitL (splitL (splitR (splitR (splitL (splitL (splitR (splitR (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitR root))))))))))))))))))) = true := by decide +kernel
theorem cov230_t_RLLLLLLLRRLLRRLLLL : cover4 230 true 32 (splitL (splitL (splitL (splitL (splitR (splitR (splitL (splitL (splitR (splitR (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitR root)))))))))))))))))) = true :=
  cover4_step cov230_t_RLLLLLLLRRLLRRLLLLL cov230_t_RLLLLLLLRRLLRRLLLLR
theorem cov230_t_RLLLLLLLRRLLRRLLLR : cover4 230 true 32 (splitR (splitL (splitL (splitL (splitR (splitR (splitL (splitL (splitR (splitR (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitR root)))))))))))))))))) = true := by decide +kernel
theorem cov230_t_RLLLLLLLRRLLRRLLL : cover4 230 true 33 (splitL (splitL (splitL (splitR (splitR (splitL (splitL (splitR (splitR (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitR root))))))))))))))))) = true :=
  cover4_step cov230_t_RLLLLLLLRRLLRRLLLL cov230_t_RLLLLLLLRRLLRRLLLR
theorem cov230_t_RLLLLLLLRRLLRRLLRLL : cover4 230 true 31 (splitL (splitL (splitR (splitL (splitL (splitR (splitR (splitL (splitL (splitR (splitR (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitR root))))))))))))))))))) = true := by decide +kernel
theorem cov230_t_RLLLLLLLRRLLRRLLRLR : cover4 230 true 31 (splitR (splitL (splitR (splitL (splitL (splitR (splitR (splitL (splitL (splitR (splitR (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitR root))))))))))))))))))) = true := by decide +kernel
theorem cov230_t_RLLLLLLLRRLLRRLLRL : cover4 230 true 32 (splitL (splitR (splitL (splitL (splitR (splitR (splitL (splitL (splitR (splitR (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitR root)))))))))))))))))) = true :=
  cover4_step cov230_t_RLLLLLLLRRLLRRLLRLL cov230_t_RLLLLLLLRRLLRRLLRLR
theorem cov230_t_RLLLLLLLRRLLRRLLRR : cover4 230 true 32 (splitR (splitR (splitL (splitL (splitR (splitR (splitL (splitL (splitR (splitR (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitR root)))))))))))))))))) = true := by decide +kernel
theorem cov230_t_RLLLLLLLRRLLRRLLR : cover4 230 true 33 (splitR (splitL (splitL (splitR (splitR (splitL (splitL (splitR (splitR (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitR root))))))))))))))))) = true :=
  cover4_step cov230_t_RLLLLLLLRRLLRRLLRL cov230_t_RLLLLLLLRRLLRRLLRR
theorem cov230_t_RLLLLLLLRRLLRRLL : cover4 230 true 34 (splitL (splitL (splitR (splitR (splitL (splitL (splitR (splitR (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitR root)))))))))))))))) = true :=
  cover4_step cov230_t_RLLLLLLLRRLLRRLLL cov230_t_RLLLLLLLRRLLRRLLR
theorem cov230_t_RLLLLLLLRRLLRRLR : cover4 230 true 34 (splitR (splitL (splitR (splitR (splitL (splitL (splitR (splitR (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitR root)))))))))))))))) = true := by decide +kernel
theorem cov230_t_RLLLLLLLRRLLRRL : cover4 230 true 35 (splitL (splitR (splitR (splitL (splitL (splitR (splitR (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitR root))))))))))))))) = true :=
  cover4_step cov230_t_RLLLLLLLRRLLRRLL cov230_t_RLLLLLLLRRLLRRLR
theorem cov230_t_RLLLLLLLRRLLRRR : cover4 230 true 35 (splitR (splitR (splitR (splitL (splitL (splitR (splitR (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitR root))))))))))))))) = true := by decide +kernel
theorem cov230_t_RLLLLLLLRRLLRR : cover4 230 true 36 (splitR (splitR (splitL (splitL (splitR (splitR (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitR root)))))))))))))) = true :=
  cover4_step cov230_t_RLLLLLLLRRLLRRL cov230_t_RLLLLLLLRRLLRRR
theorem cov230_t_RLLLLLLLRRLLR : cover4 230 true 37 (splitR (splitL (splitL (splitR (splitR (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitR root))))))))))))) = true :=
  cover4_step cov230_t_RLLLLLLLRRLLRL cov230_t_RLLLLLLLRRLLRR
theorem cov230_t_RLLLLLLLRRLL : cover4 230 true 38 (splitL (splitL (splitR (splitR (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitR root)))))))))))) = true :=
  cover4_step cov230_t_RLLLLLLLRRLLL cov230_t_RLLLLLLLRRLLR
theorem cov230_t_RLLLLLLLRRLR : cover4 230 true 38 (splitR (splitL (splitR (splitR (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitR root)))))))))))) = true := by decide +kernel
theorem cov230_t_RLLLLLLLRRL : cover4 230 true 39 (splitL (splitR (splitR (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitR root))))))))))) = true :=
  cover4_step cov230_t_RLLLLLLLRRLL cov230_t_RLLLLLLLRRLR
theorem cov230_t_RLLLLLLLRRRLL : cover4 230 true 37 (splitL (splitL (splitR (splitR (splitR (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitR root))))))))))))) = true := by decide +kernel
theorem cov230_t_RLLLLLLLRRRLR : cover4 230 true 37 (splitR (splitL (splitR (splitR (splitR (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitR root))))))))))))) = true := by decide +kernel
theorem cov230_t_RLLLLLLLRRRL : cover4 230 true 38 (splitL (splitR (splitR (splitR (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitR root)))))))))))) = true :=
  cover4_step cov230_t_RLLLLLLLRRRLL cov230_t_RLLLLLLLRRRLR
theorem cov230_t_RLLLLLLLRRRR : cover4 230 true 38 (splitR (splitR (splitR (splitR (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitR root)))))))))))) = true := by decide +kernel
theorem cov230_t_RLLLLLLLRRR : cover4 230 true 39 (splitR (splitR (splitR (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitR root))))))))))) = true :=
  cover4_step cov230_t_RLLLLLLLRRRL cov230_t_RLLLLLLLRRRR
theorem cov230_t_RLLLLLLLRR : cover4 230 true 40 (splitR (splitR (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitR root)))))))))) = true :=
  cover4_step cov230_t_RLLLLLLLRRL cov230_t_RLLLLLLLRRR
theorem cov230_t_RLLLLLLLR : cover4 230 true 41 (splitR (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitR root))))))))) = true :=
  cover4_step cov230_t_RLLLLLLLRL cov230_t_RLLLLLLLRR
theorem cov230_t_RLLLLLLL : cover4 230 true 42 (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitR root)))))))) = true :=
  cover4_step cov230_t_RLLLLLLLL cov230_t_RLLLLLLLR
theorem cov230_t_RLLLLLLR : cover4 230 true 42 (splitR (splitL (splitL (splitL (splitL (splitL (splitL (splitR root)))))))) = true := by decide +kernel
theorem cov230_t_RLLLLLL : cover4 230 true 43 (splitL (splitL (splitL (splitL (splitL (splitL (splitR root))))))) = true :=
  cover4_step cov230_t_RLLLLLLL cov230_t_RLLLLLLR
theorem cov230_t_RLLLLLRLL : cover4 230 true 41 (splitL (splitL (splitR (splitL (splitL (splitL (splitL (splitL (splitR root))))))))) = true := by decide +kernel
theorem cov230_t_RLLLLLRLR : cover4 230 true 41 (splitR (splitL (splitR (splitL (splitL (splitL (splitL (splitL (splitR root))))))))) = true := by decide +kernel
theorem cov230_t_RLLLLLRL : cover4 230 true 42 (splitL (splitR (splitL (splitL (splitL (splitL (splitL (splitR root)))))))) = true :=
  cover4_step cov230_t_RLLLLLRLL cov230_t_RLLLLLRLR
theorem cov230_t_RLLLLLRR : cover4 230 true 42 (splitR (splitR (splitL (splitL (splitL (splitL (splitL (splitR root)))))))) = true := by decide +kernel
theorem cov230_t_RLLLLLR : cover4 230 true 43 (splitR (splitL (splitL (splitL (splitL (splitL (splitR root))))))) = true :=
  cover4_step cov230_t_RLLLLLRL cov230_t_RLLLLLRR
theorem cov230_t_RLLLLL : cover4 230 true 44 (splitL (splitL (splitL (splitL (splitL (splitR root)))))) = true :=
  cover4_step cov230_t_RLLLLLL cov230_t_RLLLLLR
theorem cov230_t_RLLLLRLLLLLLLLLLL : cover4 230 true 33 (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitL (splitR root))))))))))))))))) = true := by decide +kernel
theorem cov230_t_RLLLLRLLLLLLLLLLR : cover4 230 true 33 (splitR (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitL (splitR root))))))))))))))))) = true := by decide +kernel
theorem cov230_t_RLLLLRLLLLLLLLLL : cover4 230 true 34 (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitL (splitR root)))))))))))))))) = true :=
  cover4_step cov230_t_RLLLLRLLLLLLLLLLL cov230_t_RLLLLRLLLLLLLLLLR
theorem cov230_t_RLLLLRLLLLLLLLLR : cover4 230 true 34 (splitR (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitL (splitR root)))))))))))))))) = true := by decide +kernel
theorem cov230_t_RLLLLRLLLLLLLLL : cover4 230 true 35 (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitL (splitR root))))))))))))))) = true :=
  cover4_step cov230_t_RLLLLRLLLLLLLLLL cov230_t_RLLLLRLLLLLLLLLR
theorem cov230_t_RLLLLRLLLLLLLLR : cover4 230 true 35 (splitR (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitL (splitR root))))))))))))))) = true := by decide +kernel
theorem cov230_t_RLLLLRLLLLLLLL : cover4 230 true 36 (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitL (splitR root)))))))))))))) = true :=
  cover4_step cov230_t_RLLLLRLLLLLLLLL cov230_t_RLLLLRLLLLLLLLR
theorem cov230_t_RLLLLRLLLLLLLRL : cover4 230 true 35 (splitL (splitR (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitL (splitR root))))))))))))))) = true := by decide +kernel
theorem cov230_t_RLLLLRLLLLLLLRR : cover4 230 true 35 (splitR (splitR (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitL (splitR root))))))))))))))) = true := by decide +kernel
theorem cov230_t_RLLLLRLLLLLLLR : cover4 230 true 36 (splitR (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitL (splitR root)))))))))))))) = true :=
  cover4_step cov230_t_RLLLLRLLLLLLLRL cov230_t_RLLLLRLLLLLLLRR
theorem cov230_t_RLLLLRLLLLLLL : cover4 230 true 37 (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitL (splitR root))))))))))))) = true :=
  cover4_step cov230_t_RLLLLRLLLLLLLL cov230_t_RLLLLRLLLLLLLR
theorem cov230_t_RLLLLRLLLLLLRLLLL : cover4 230 true 33 (splitL (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitL (splitR root))))))))))))))))) = true := by decide +kernel
theorem cov230_t_RLLLLRLLLLLLRLLLR : cover4 230 true 33 (splitR (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitL (splitR root))))))))))))))))) = true := by decide +kernel
theorem cov230_t_RLLLLRLLLLLLRLLL : cover4 230 true 34 (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitL (splitR root)))))))))))))))) = true :=
  cover4_step cov230_t_RLLLLRLLLLLLRLLLL cov230_t_RLLLLRLLLLLLRLLLR
theorem cov230_t_RLLLLRLLLLLLRLLR : cover4 230 true 34 (splitR (splitL (splitL (splitR (splitL (splitL (splitL (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitL (splitR root)))))))))))))))) = true := by decide +kernel
theorem cov230_t_RLLLLRLLLLLLRLL : cover4 230 true 35 (splitL (splitL (splitR (splitL (splitL (splitL (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitL (splitR root))))))))))))))) = true :=
  cover4_step cov230_t_RLLLLRLLLLLLRLLL cov230_t_RLLLLRLLLLLLRLLR
theorem cov230_t_RLLLLRLLLLLLRLR : cover4 230 true 35 (splitR (splitL (splitR (splitL (splitL (splitL (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitL (splitR root))))))))))))))) = true := by decide +kernel
theorem cov230_t_RLLLLRLLLLLLRL : cover4 230 true 36 (splitL (splitR (splitL (splitL (splitL (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitL (splitR root)))))))))))))) = true :=
  cover4_step cov230_t_RLLLLRLLLLLLRLL cov230_t_RLLLLRLLLLLLRLR
theorem cov230_t_RLLLLRLLLLLLRRL : cover4 230 true 35 (splitL (splitR (splitR (splitL (splitL (splitL (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitL (splitR root))))))))))))))) = true := by decide +kernel
theorem cov230_t_RLLLLRLLLLLLRRR : cover4 230 true 35 (splitR (splitR (splitR (splitL (splitL (splitL (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitL (splitR root))))))))))))))) = true := by decide +kernel
theorem cov230_t_RLLLLRLLLLLLRR : cover4 230 true 36 (splitR (splitR (splitL (splitL (splitL (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitL (splitR root)))))))))))))) = true :=
  cover4_step cov230_t_RLLLLRLLLLLLRRL cov230_t_RLLLLRLLLLLLRRR
theorem cov230_t_RLLLLRLLLLLLR : cover4 230 true 37 (splitR (splitL (splitL (splitL (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitL (splitR root))))))))))))) = true :=
  cover4_step cov230_t_RLLLLRLLLLLLRL cov230_t_RLLLLRLLLLLLRR
theorem cov230_t_RLLLLRLLLLLL : cover4 230 true 38 (splitL (splitL (splitL (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitL (splitR root)))))))))))) = true :=
  cover4_step cov230_t_RLLLLRLLLLLLL cov230_t_RLLLLRLLLLLLR
theorem cov230_t_RLLLLRLLLLLR : cover4 230 true 38 (splitR (splitL (splitL (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitL (splitR root)))))))))))) = true := by decide +kernel
theorem cov230_t_RLLLLRLLLLL : cover4 230 true 39 (splitL (splitL (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitL (splitR root))))))))))) = true :=
  cover4_step cov230_t_RLLLLRLLLLLL cov230_t_RLLLLRLLLLLR
theorem cov230_t_RLLLLRLLLLR : cover4 230 true 39 (splitR (splitL (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitL (splitR root))))))))))) = true := by decide +kernel
theorem cov230_t_RLLLLRLLLL : cover4 230 true 40 (splitL (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitL (splitR root)))))))))) = true :=
  cover4_step cov230_t_RLLLLRLLLLL cov230_t_RLLLLRLLLLR
theorem cov230_t_RLLLLRLLLRLLL : cover4 230 true 37 (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitL (splitR root))))))))))))) = true := by decide +kernel
theorem cov230_t_RLLLLRLLLRLLR : cover4 230 true 37 (splitR (splitL (splitL (splitR (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitL (splitR root))))))))))))) = true := by decide +kernel
theorem cov230_t_RLLLLRLLLRLL : cover4 230 true 38 (splitL (splitL (splitR (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitL (splitR root)))))))))))) = true :=
  cover4_step cov230_t_RLLLLRLLLRLLL cov230_t_RLLLLRLLLRLLR
theorem cov230_t_RLLLLRLLLRLR : cover4 230 true 38 (splitR (splitL (splitR (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitL (splitR root)))))))))))) = true := by decide +kernel
theorem cov230_t_RLLLLRLLLRL : cover4 230 true 39 (splitL (splitR (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitL (splitR root))))))))))) = true :=
  cover4_step cov230_t_RLLLLRLLLRLL cov230_t_RLLLLRLLLRLR
theorem cov230_t_RLLLLRLLLRR : cover4 230 true 39 (splitR (splitR (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitL (splitR root))))))))))) = true := by decide +kernel
theorem cov230_t_RLLLLRLLLR : cover4 230 true 40 (splitR (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitL (splitR root)))))))))) = true :=
  cover4_step cov230_t_RLLLLRLLLRL cov230_t_RLLLLRLLLRR
theorem cov230_t_RLLLLRLLL : cover4 230 true 41 (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitL (splitR root))))))))) = true :=
  cover4_step cov230_t_RLLLLRLLLL cov230_t_RLLLLRLLLR
theorem cov230_t_RLLLLRLLRLLLLLLLL : cover4 230 true 33 (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitR (splitL (splitL (splitR (splitL (splitL (splitL (splitL (splitR root))))))))))))))))) = true := by decide +kernel
theorem cov230_t_RLLLLRLLRLLLLLLLR : cover4 230 true 33 (splitR (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitR (splitL (splitL (splitR (splitL (splitL (splitL (splitL (splitR root))))))))))))))))) = true := by decide +kernel
theorem cov230_t_RLLLLRLLRLLLLLLL : cover4 230 true 34 (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitR (splitL (splitL (splitR (splitL (splitL (splitL (splitL (splitR root)))))))))))))))) = true :=
  cover4_step cov230_t_RLLLLRLLRLLLLLLLL cov230_t_RLLLLRLLRLLLLLLLR
theorem cov230_t_RLLLLRLLRLLLLLLR : cover4 230 true 34 (splitR (splitL (splitL (splitL (splitL (splitL (splitL (splitR (splitL (splitL (splitR (splitL (splitL (splitL (splitL (splitR root)))))))))))))))) = true := by decide +kernel
theorem cov230_t_RLLLLRLLRLLLLLL : cover4 230 true 35 (splitL (splitL (splitL (splitL (splitL (splitL (splitR (splitL (splitL (splitR (splitL (splitL (splitL (splitL (splitR root))))))))))))))) = true :=
  cover4_step cov230_t_RLLLLRLLRLLLLLLL cov230_t_RLLLLRLLRLLLLLLR
theorem cov230_t_RLLLLRLLRLLLLLR : cover4 230 true 35 (splitR (splitL (splitL (splitL (splitL (splitL (splitR (splitL (splitL (splitR (splitL (splitL (splitL (splitL (splitR root))))))))))))))) = true := by decide +kernel
theorem cov230_t_RLLLLRLLRLLLLL : cover4 230 true 36 (splitL (splitL (splitL (splitL (splitL (splitR (splitL (splitL (splitR (splitL (splitL (splitL (splitL (splitR root)))))))))))))) = true :=
  cover4_step cov230_t_RLLLLRLLRLLLLLL cov230_t_RLLLLRLLRLLLLLR
theorem cov230_t_RLLLLRLLRLLLLRL : cover4 230 true 35 (splitL (splitR (splitL (splitL (splitL (splitL (splitR (splitL (splitL (splitR (splitL (splitL (splitL (splitL (splitR root))))))))))))))) = true := by decide +kernel
theorem cov230_t_RLLLLRLLRLLLLRR : cover4 230 true 35 (splitR (splitR (splitL (splitL (splitL (splitL (splitR (splitL (splitL (splitR (splitL (splitL (splitL (splitL (splitR root))))))))))))))) = true := by decide +kernel
theorem cov230_t_RLLLLRLLRLLLLR : cover4 230 true 36 (splitR (splitL (splitL (splitL (splitL (splitR (splitL (splitL (splitR (splitL (splitL (splitL (splitL (splitR root)))))))))))))) = true :=
  cover4_step cov230_t_RLLLLRLLRLLLLRL cov230_t_RLLLLRLLRLLLLRR
theorem cov230_t_RLLLLRLLRLLLL : cover4 230 true 37 (splitL (splitL (splitL (splitL (splitR (splitL (splitL (splitR (splitL (splitL (splitL (splitL (splitR root))))))))))))) = true :=
  cover4_step cov230_t_RLLLLRLLRLLLLL cov230_t_RLLLLRLLRLLLLR
theorem cov230_t_RLLLLRLLRLLLRLLLL : cover4 230 true 33 (splitL (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitR (splitL (splitL (splitR (splitL (splitL (splitL (splitL (splitR root))))))))))))))))) = true := by decide +kernel
theorem cov230_t_RLLLLRLLRLLLRLLLRL : cover4 230 true 32 (splitL (splitR (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitR (splitL (splitL (splitR (splitL (splitL (splitL (splitL (splitR root)))))))))))))))))) = true := by decide +kernel
theorem cov230_t_RLLLLRLLRLLLRLLLRR : cover4 230 true 32 (splitR (splitR (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitR (splitL (splitL (splitR (splitL (splitL (splitL (splitL (splitR root)))))))))))))))))) = true := by decide +kernel
theorem cov230_t_RLLLLRLLRLLLRLLLR : cover4 230 true 33 (splitR (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitR (splitL (splitL (splitR (splitL (splitL (splitL (splitL (splitR root))))))))))))))))) = true :=
  cover4_step cov230_t_RLLLLRLLRLLLRLLLRL cov230_t_RLLLLRLLRLLLRLLLRR
theorem cov230_t_RLLLLRLLRLLLRLLL : cover4 230 true 34 (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitR (splitL (splitL (splitR (splitL (splitL (splitL (splitL (splitR root)))))))))))))))) = true :=
  cover4_step cov230_t_RLLLLRLLRLLLRLLLL cov230_t_RLLLLRLLRLLLRLLLR
theorem cov230_t_RLLLLRLLRLLLRLLR : cover4 230 true 34 (splitR (splitL (splitL (splitR (splitL (splitL (splitL (splitR (splitL (splitL (splitR (splitL (splitL (splitL (splitL (splitR root)))))))))))))))) = true := by decide +kernel
theorem cov230_t_RLLLLRLLRLLLRLL : cover4 230 true 35 (splitL (splitL (splitR (splitL (splitL (splitL (splitR (splitL (splitL (splitR (splitL (splitL (splitL (splitL (splitR root))))))))))))))) = true :=
  cover4_step cov230_t_RLLLLRLLRLLLRLLL cov230_t_RLLLLRLLRLLLRLLR
theorem cov230_t_RLLLLRLLRLLLRLR : cover4 230 true 35 (splitR (splitL (splitR (splitL (splitL (splitL (splitR (splitL (splitL (splitR (splitL (splitL (splitL (splitL (splitR root))))))))))))))) = true := by decide +kernel
theorem cov230_t_RLLLLRLLRLLLRL : cover4 230 true 36 (splitL (splitR (splitL (splitL (splitL (splitR (splitL (splitL (splitR (splitL (splitL (splitL (splitL (splitR root)))))))))))))) = true :=
  cover4_step cov230_t_RLLLLRLLRLLLRLL cov230_t_RLLLLRLLRLLLRLR
theorem cov230_t_RLLLLRLLRLLLRRL : cover4 230 true 35 (splitL (splitR (splitR (splitL (splitL (splitL (splitR (splitL (splitL (splitR (splitL (splitL (splitL (splitL (splitR root))))))))))))))) = true := by decide +kernel
theorem cov230_t_RLLLLRLLRLLLRRR : cover4 230 true 35 (splitR (splitR (splitR (splitL (splitL (splitL (splitR (splitL (splitL (splitR (splitL (splitL (splitL (splitL (splitR root))))))))))))))) = true := by decide +kernel
theorem cov230_t_RLLLLRLLRLLLRR : cover4 230 true 36 (splitR (splitR (splitL (splitL (splitL (splitR (splitL (splitL (splitR (splitL (splitL (splitL (splitL (splitR root)))))))))))))) = true :=
  cover4_step cov230_t_RLLLLRLLRLLLRRL cov230_t_RLLLLRLLRLLLRRR
theorem cov230_t_RLLLLRLLRLLLR : cover4 230 true 37 (splitR (splitL (splitL (splitL (splitR (splitL (splitL (splitR (splitL (splitL (splitL (splitL (splitR root))))))))))))) = true :=
  cover4_step cov230_t_RLLLLRLLRLLLRL cov230_t_RLLLLRLLRLLLRR
theorem cov230_t_RLLLLRLLRLLL : cover4 230 true 38 (splitL (splitL (splitL (splitR (splitL (splitL (splitR (splitL (splitL (splitL (splitL (splitR root)))))))))))) = true :=
  cover4_step cov230_t_RLLLLRLLRLLLL cov230_t_RLLLLRLLRLLLR
theorem cov230_t_RLLLLRLLRLLR : cover4 230 true 38 (splitR (splitL (splitL (splitR (splitL (splitL (splitR (splitL (splitL (splitL (splitL (splitR root)))))))))))) = true := by decide +kernel
theorem cov230_t_RLLLLRLLRLL : cover4 230 true 39 (splitL (splitL (splitR (splitL (splitL (splitR (splitL (splitL (splitL (splitL (splitR root))))))))))) = true :=
  cover4_step cov230_t_RLLLLRLLRLLL cov230_t_RLLLLRLLRLLR
theorem cov230_t_RLLLLRLLRLRL : cover4 230 true 38 (splitL (splitR (splitL (splitR (splitL (splitL (splitR (splitL (splitL (splitL (splitL (splitR root)))))))))))) = true := by decide +kernel
theorem cov230_t_RLLLLRLLRLRR : cover4 230 true 38 (splitR (splitR (splitL (splitR (splitL (splitL (splitR (splitL (splitL (splitL (splitL (splitR root)))))))))))) = true := by decide +kernel
theorem cov230_t_RLLLLRLLRLR : cover4 230 true 39 (splitR (splitL (splitR (splitL (splitL (splitR (splitL (splitL (splitL (splitL (splitR root))))))))))) = true :=
  cover4_step cov230_t_RLLLLRLLRLRL cov230_t_RLLLLRLLRLRR
theorem cov230_t_RLLLLRLLRL : cover4 230 true 40 (splitL (splitR (splitL (splitL (splitR (splitL (splitL (splitL (splitL (splitR root)))))))))) = true :=
  cover4_step cov230_t_RLLLLRLLRLL cov230_t_RLLLLRLLRLR
theorem cov230_t_RLLLLRLLRRLLL : cover4 230 true 37 (splitL (splitL (splitL (splitR (splitR (splitL (splitL (splitR (splitL (splitL (splitL (splitL (splitR root))))))))))))) = true := by decide +kernel
theorem cov230_t_RLLLLRLLRRLLR : cover4 230 true 37 (splitR (splitL (splitL (splitR (splitR (splitL (splitL (splitR (splitL (splitL (splitL (splitL (splitR root))))))))))))) = true := by decide +kernel
theorem cov230_t_RLLLLRLLRRLL : cover4 230 true 38 (splitL (splitL (splitR (splitR (splitL (splitL (splitR (splitL (splitL (splitL (splitL (splitR root)))))))))))) = true :=
  cover4_step cov230_t_RLLLLRLLRRLLL cov230_t_RLLLLRLLRRLLR
theorem cov230_t_RLLLLRLLRRLR : cover4 230 true 38 (splitR (splitL (splitR (splitR (splitL (splitL (splitR (splitL (splitL (splitL (splitL (splitR root)))))))))))) = true := by decide +kernel
theorem cov230_t_RLLLLRLLRRL : cover4 230 true 39 (splitL (splitR (splitR (splitL (splitL (splitR (splitL (splitL (splitL (splitL (splitR root))))))))))) = true :=
  cover4_step cov230_t_RLLLLRLLRRLL cov230_t_RLLLLRLLRRLR
theorem cov230_t_RLLLLRLLRRR : cover4 230 true 39 (splitR (splitR (splitR (splitL (splitL (splitR (splitL (splitL (splitL (splitL (splitR root))))))))))) = true := by decide +kernel
theorem cov230_t_RLLLLRLLRR : cover4 230 true 40 (splitR (splitR (splitL (splitL (splitR (splitL (splitL (splitL (splitL (splitR root)))))))))) = true :=
  cover4_step cov230_t_RLLLLRLLRRL cov230_t_RLLLLRLLRRR
theorem cov230_t_RLLLLRLLR : cover4 230 true 41 (splitR (splitL (splitL (splitR (splitL (splitL (splitL (splitL (splitR root))))))))) = true :=
  cover4_step cov230_t_RLLLLRLLRL cov230_t_RLLLLRLLRR
theorem cov230_t_RLLLLRLL : cover4 230 true 42 (splitL (splitL (splitR (splitL (splitL (splitL (splitL (splitR root)))))))) = true :=
  cover4_step cov230_t_RLLLLRLLL cov230_t_RLLLLRLLR
theorem cov230_t_RLLLLRLR : cover4 230 true 42 (splitR (splitL (splitR (splitL (splitL (splitL (splitL (splitR root)))))))) = true := by decide +kernel
theorem cov230_t_RLLLLRL : cover4 230 true 43 (splitL (splitR (splitL (splitL (splitL (splitL (splitR root))))))) = true :=
  cover4_step cov230_t_RLLLLRLL cov230_t_RLLLLRLR
theorem cov230_t_RLLLLRRLL : cover4 230 true 41 (splitL (splitL (splitR (splitR (splitL (splitL (splitL (splitL (splitR root))))))))) = true := by decide +kernel
theorem cov230_t_RLLLLRRLR : cover4 230 true 41 (splitR (splitL (splitR (splitR (splitL (splitL (splitL (splitL (splitR root))))))))) = true := by decide +kernel
theorem cov230_t_RLLLLRRL : cover4 230 true 42 (splitL (splitR (splitR (splitL (splitL (splitL (splitL (splitR root)))))))) = true :=
  cover4_step cov230_t_RLLLLRRLL cov230_t_RLLLLRRLR
theorem cov230_t_RLLLLRRR : cover4 230 true 42 (splitR (splitR (splitR (splitL (splitL (splitL (splitL (splitR root)))))))) = true := by decide +kernel
theorem cov230_t_RLLLLRR : cover4 230 true 43 (splitR (splitR (splitL (splitL (splitL (splitL (splitR root))))))) = true :=
  cover4_step cov230_t_RLLLLRRL cov230_t_RLLLLRRR
theorem cov230_t_RLLLLR : cover4 230 true 44 (splitR (splitL (splitL (splitL (splitL (splitR root)))))) = true :=
  cover4_step cov230_t_RLLLLRL cov230_t_RLLLLRR
theorem cov230_t_RLLLL : cover4 230 true 45 (splitL (splitL (splitL (splitL (splitR root))))) = true :=
  cover4_step cov230_t_RLLLLL cov230_t_RLLLLR
theorem cov230_t_RLLLRLLLLLLLLL : cover4 230 true 36 (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitR root)))))))))))))) = true := by decide +kernel
theorem cov230_t_RLLLRLLLLLLLLRLLL : cover4 230 true 33 (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitR root))))))))))))))))) = true := by decide +kernel
theorem cov230_t_RLLLRLLLLLLLLRLLR : cover4 230 true 33 (splitR (splitL (splitL (splitR (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitR root))))))))))))))))) = true := by decide +kernel
theorem cov230_t_RLLLRLLLLLLLLRLL : cover4 230 true 34 (splitL (splitL (splitR (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitR root)))))))))))))))) = true :=
  cover4_step cov230_t_RLLLRLLLLLLLLRLLL cov230_t_RLLLRLLLLLLLLRLLR
theorem cov230_t_RLLLRLLLLLLLLRLR : cover4 230 true 34 (splitR (splitL (splitR (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitR root)))))))))))))))) = true := by decide +kernel
theorem cov230_t_RLLLRLLLLLLLLRL : cover4 230 true 35 (splitL (splitR (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitR root))))))))))))))) = true :=
  cover4_step cov230_t_RLLLRLLLLLLLLRLL cov230_t_RLLLRLLLLLLLLRLR
theorem cov230_t_RLLLRLLLLLLLLRR : cover4 230 true 35 (splitR (splitR (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitR root))))))))))))))) = true := by decide +kernel
theorem cov230_t_RLLLRLLLLLLLLR : cover4 230 true 36 (splitR (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitR root)))))))))))))) = true :=
  cover4_step cov230_t_RLLLRLLLLLLLLRL cov230_t_RLLLRLLLLLLLLRR
theorem cov230_t_RLLLRLLLLLLLL : cover4 230 true 37 (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitR root))))))))))))) = true :=
  cover4_step cov230_t_RLLLRLLLLLLLLL cov230_t_RLLLRLLLLLLLLR
theorem cov230_t_RLLLRLLLLLLLRL : cover4 230 true 36 (splitL (splitR (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitR root)))))))))))))) = true := by decide +kernel
theorem cov230_t_RLLLRLLLLLLLRRLLL : cover4 230 true 33 (splitL (splitL (splitL (splitR (splitR (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitR root))))))))))))))))) = true := by decide +kernel
theorem cov230_t_RLLLRLLLLLLLRRLLR : cover4 230 true 33 (splitR (splitL (splitL (splitR (splitR (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitR root))))))))))))))))) = true := by decide +kernel
theorem cov230_t_RLLLRLLLLLLLRRLL : cover4 230 true 34 (splitL (splitL (splitR (splitR (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitR root)))))))))))))))) = true :=
  cover4_step cov230_t_RLLLRLLLLLLLRRLLL cov230_t_RLLLRLLLLLLLRRLLR
theorem cov230_t_RLLLRLLLLLLLRRLR : cover4 230 true 34 (splitR (splitL (splitR (splitR (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitR root)))))))))))))))) = true := by decide +kernel
theorem cov230_t_RLLLRLLLLLLLRRL : cover4 230 true 35 (splitL (splitR (splitR (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitR root))))))))))))))) = true :=
  cover4_step cov230_t_RLLLRLLLLLLLRRLL cov230_t_RLLLRLLLLLLLRRLR
theorem cov230_t_RLLLRLLLLLLLRRR : cover4 230 true 35 (splitR (splitR (splitR (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitR root))))))))))))))) = true := by decide +kernel
theorem cov230_t_RLLLRLLLLLLLRR : cover4 230 true 36 (splitR (splitR (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitR root)))))))))))))) = true :=
  cover4_step cov230_t_RLLLRLLLLLLLRRL cov230_t_RLLLRLLLLLLLRRR
theorem cov230_t_RLLLRLLLLLLLR : cover4 230 true 37 (splitR (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitR root))))))))))))) = true :=
  cover4_step cov230_t_RLLLRLLLLLLLRL cov230_t_RLLLRLLLLLLLRR
theorem cov230_t_RLLLRLLLLLLL : cover4 230 true 38 (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitR root)))))))))))) = true :=
  cover4_step cov230_t_RLLLRLLLLLLLL cov230_t_RLLLRLLLLLLLR
theorem cov230_t_RLLLRLLLLLLR : cover4 230 true 38 (splitR (splitL (splitL (splitL (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitR root)))))))))))) = true := by decide +kernel
theorem cov230_t_RLLLRLLLLLL : cover4 230 true 39 (splitL (splitL (splitL (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitR root))))))))))) = true :=
  cover4_step cov230_t_RLLLRLLLLLLL cov230_t_RLLLRLLLLLLR
theorem cov230_t_RLLLRLLLLLR : cover4 230 true 39 (splitR (splitL (splitL (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitR root))))))))))) = true := by decide +kernel
theorem cov230_t_RLLLRLLLLL : cover4 230 true 40 (splitL (splitL (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitR root)))))))))) = true :=
  cover4_step cov230_t_RLLLRLLLLLL cov230_t_RLLLRLLLLLR
theorem cov230_t_RLLLRLLLLRLLLLLLLL : cover4 230 true 32 (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitR root)))))))))))))))))) = true := by decide +kernel
theorem cov230_t_RLLLRLLLLRLLLLLLLRL : cover4 230 true 31 (splitL (splitR (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitR root))))))))))))))))))) = true := by decide +kernel
theorem cov230_t_RLLLRLLLLRLLLLLLLRR : cover4 230 true 31 (splitR (splitR (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitR root))))))))))))))))))) = true := by decide +kernel
theorem cov230_t_RLLLRLLLLRLLLLLLLR : cover4 230 true 32 (splitR (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitR root)))))))))))))))))) = true :=
  cover4_step cov230_t_RLLLRLLLLRLLLLLLLRL cov230_t_RLLLRLLLLRLLLLLLLRR
theorem cov230_t_RLLLRLLLLRLLLLLLL : cover4 230 true 33 (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitR root))))))))))))))))) = true :=
  cover4_step cov230_t_RLLLRLLLLRLLLLLLLL cov230_t_RLLLRLLLLRLLLLLLLR
theorem cov230_t_RLLLRLLLLRLLLLLLRL : cover4 230 true 32 (splitL (splitR (splitL (splitL (splitL (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitR root)))))))))))))))))) = true := by decide +kernel
theorem cov230_t_RLLLRLLLLRLLLLLLRRL : cover4 230 true 31 (splitL (splitR (splitR (splitL (splitL (splitL (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitR root))))))))))))))))))) = true := by decide +kernel
theorem cov230_t_RLLLRLLLLRLLLLLLRRR : cover4 230 true 31 (splitR (splitR (splitR (splitL (splitL (splitL (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitR root))))))))))))))))))) = true := by decide +kernel
theorem cov230_t_RLLLRLLLLRLLLLLLRR : cover4 230 true 32 (splitR (splitR (splitL (splitL (splitL (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitR root)))))))))))))))))) = true :=
  cover4_step cov230_t_RLLLRLLLLRLLLLLLRRL cov230_t_RLLLRLLLLRLLLLLLRRR
theorem cov230_t_RLLLRLLLLRLLLLLLR : cover4 230 true 33 (splitR (splitL (splitL (splitL (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitR root))))))))))))))))) = true :=
  cover4_step cov230_t_RLLLRLLLLRLLLLLLRL cov230_t_RLLLRLLLLRLLLLLLRR
theorem cov230_t_RLLLRLLLLRLLLLLL : cover4 230 true 34 (splitL (splitL (splitL (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitR root)))))))))))))))) = true :=
  cover4_step cov230_t_RLLLRLLLLRLLLLLLL cov230_t_RLLLRLLLLRLLLLLLR
theorem cov230_t_RLLLRLLLLRLLLLLR : cover4 230 true 34 (splitR (splitL (splitL (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitR root)))))))))))))))) = true := by decide +kernel
theorem cov230_t_RLLLRLLLLRLLLLL : cover4 230 true 35 (splitL (splitL (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitR root))))))))))))))) = true :=
  cover4_step cov230_t_RLLLRLLLLRLLLLLL cov230_t_RLLLRLLLLRLLLLLR
theorem cov230_t_RLLLRLLLLRLLLLR : cover4 230 true 35 (splitR (splitL (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitR root))))))))))))))) = true := by decide +kernel
theorem cov230_t_RLLLRLLLLRLLLL : cover4 230 true 36 (splitL (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitR root)))))))))))))) = true :=
  cover4_step cov230_t_RLLLRLLLLRLLLLL cov230_t_RLLLRLLLLRLLLLR
theorem cov230_t_RLLLRLLLLRLLLRLLLLL : cover4 230 true 31 (splitL (splitL (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitR root))))))))))))))))))) = true := by decide +kernel
theorem cov230_t_RLLLRLLLLRLLLRLLLLR : cover4 230 true 31 (splitR (splitL (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitR root))))))))))))))))))) = true := by decide +kernel
theorem cov230_t_RLLLRLLLLRLLLRLLLL : cover4 230 true 32 (splitL (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitR root)))))))))))))))))) = true :=
  cover4_step cov230_t_RLLLRLLLLRLLLRLLLLL cov230_t_RLLLRLLLLRLLLRLLLLR
theorem cov230_t_RLLLRLLLLRLLLRLLLRL : cover4 230 true 31 (splitL (splitR (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitR root))))))))))))))))))) = true := by decide +kernel
theorem cov230_t_RLLLRLLLLRLLLRLLLRR : cover4 230 true 31 (splitR (splitR (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitR root))))))))))))))))))) = true := by decide +kernel
theorem cov230_t_RLLLRLLLLRLLLRLLLR : cover4 230 true 32 (splitR (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitR root)))))))))))))))))) = true :=
  cover4_step cov230_t_RLLLRLLLLRLLLRLLLRL cov230_t_RLLLRLLLLRLLLRLLLRR
theorem cov230_t_RLLLRLLLLRLLLRLLL : cover4 230 true 33 (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitR root))))))))))))))))) = true :=
  cover4_step cov230_t_RLLLRLLLLRLLLRLLLL cov230_t_RLLLRLLLLRLLLRLLLR
theorem cov230_t_RLLLRLLLLRLLLRLLRLLL : cover4 230 true 30 (splitL (splitL (splitL (splitR (splitL (splitL (splitR (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitR root)))))))))))))))))))) = true := by decide +kernel
theorem cov230_t_RLLLRLLLLRLLLRLLRLLR : cover4 230 true 30 (splitR (splitL (splitL (splitR (splitL (splitL (splitR (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitR root)))))))))))))))))))) = true := by decide +kernel
theorem cov230_t_RLLLRLLLLRLLLRLLRLL : cover4 230 true 31 (splitL (splitL (splitR (splitL (splitL (splitR (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitR root))))))))))))))))))) = true :=
  cover4_step cov230_t_RLLLRLLLLRLLLRLLRLLL cov230_t_RLLLRLLLLRLLLRLLRLLR
theorem cov230_t_RLLLRLLLLRLLLRLLRLR : cover4 230 true 31 (splitR (splitL (splitR (splitL (splitL (splitR (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitR root))))))))))))))))))) = true := by decide +kernel
theorem cov230_t_RLLLRLLLLRLLLRLLRL : cover4 230 true 32 (splitL (splitR (splitL (splitL (splitR (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitR root)))))))))))))))))) = true :=
  cover4_step cov230_t_RLLLRLLLLRLLLRLLRLL cov230_t_RLLLRLLLLRLLLRLLRLR
theorem cov230_t_RLLLRLLLLRLLLRLLRRL : cover4 230 true 31 (splitL (splitR (splitR (splitL (splitL (splitR (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitR root))))))))))))))))))) = true := by decide +kernel
theorem cov230_t_RLLLRLLLLRLLLRLLRRR : cover4 230 true 31 (splitR (splitR (splitR (splitL (splitL (splitR (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitR root))))))))))))))))))) = true := by decide +kernel
theorem cov230_t_RLLLRLLLLRLLLRLLRR : cover4 230 true 32 (splitR (splitR (splitL (splitL (splitR (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitR root)))))))))))))))))) = true :=
  cover4_step cov230_t_RLLLRLLLLRLLLRLLRRL cov230_t_RLLLRLLLLRLLLRLLRRR
theorem cov230_t_RLLLRLLLLRLLLRLLR : cover4 230 true 33 (splitR (splitL (splitL (splitR (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitR root))))))))))))))))) = true :=
  cover4_step cov230_t_RLLLRLLLLRLLLRLLRL cov230_t_RLLLRLLLLRLLLRLLRR
theorem cov230_t_RLLLRLLLLRLLLRLL : cover4 230 true 34 (splitL (splitL (splitR (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitR root)))))))))))))))) = true :=
  cover4_step cov230_t_RLLLRLLLLRLLLRLLL cov230_t_RLLLRLLLLRLLLRLLR
theorem cov230_t_RLLLRLLLLRLLLRLR : cover4 230 true 34 (splitR (splitL (splitR (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitR root)))))))))))))))) = true := by decide +kernel
theorem cov230_t_RLLLRLLLLRLLLRL : cover4 230 true 35 (splitL (splitR (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitR root))))))))))))))) = true :=
  cover4_step cov230_t_RLLLRLLLLRLLLRLL cov230_t_RLLLRLLLLRLLLRLR
theorem cov230_t_RLLLRLLLLRLLLRR : cover4 230 true 35 (splitR (splitR (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitR root))))))))))))))) = true := by decide +kernel
theorem cov230_t_RLLLRLLLLRLLLR : cover4 230 true 36 (splitR (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitR root)))))))))))))) = true :=
  cover4_step cov230_t_RLLLRLLLLRLLLRL cov230_t_RLLLRLLLLRLLLRR
theorem cov230_t_RLLLRLLLLRLLL : cover4 230 true 37 (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitR root))))))))))))) = true :=
  cover4_step cov230_t_RLLLRLLLLRLLLL cov230_t_RLLLRLLLLRLLLR
theorem cov230_t_RLLLRLLLLRLLRLLLLL : cover4 230 true 32 (splitL (splitL (splitL (splitL (splitL (splitR (splitL (splitL (splitR (splitL (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitR root)))))))))))))))))) = true := by decide +kernel
theorem cov230_t_RLLLRLLLLRLLRLLLLRLL : cover4 230 true 30 (splitL (splitL (splitR (splitL (splitL (splitL (splitL (splitR (splitL (splitL (splitR (splitL (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitR root)))))))))))))))))))) = true := by decide +kernel
theorem cov230_t_RLLLRLLLLRLLRLLLLRLR : cover4 230 true 30 (splitR (splitL (splitR (splitL (splitL (splitL (splitL (splitR (splitL (splitL (splitR (splitL (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitR root)))))))))))))))))))) = true := by decide +kernel
theorem cov230_t_RLLLRLLLLRLLRLLLLRL : cover4 230 true 31 (splitL (splitR (splitL (splitL (splitL (splitL (splitR (splitL (splitL (splitR (splitL (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitR root))))))))))))))))))) = true :=
  cover4_step cov230_t_RLLLRLLLLRLLRLLLLRLL cov230_t_RLLLRLLLLRLLRLLLLRLR
theorem cov230_t_RLLLRLLLLRLLRLLLLRR : cover4 230 true 31 (splitR (splitR (splitL (splitL (splitL (splitL (splitR (splitL (splitL (splitR (splitL (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitR root))))))))))))))))))) = true := by decide +kernel
theorem cov230_t_RLLLRLLLLRLLRLLLLR : cover4 230 true 32 (splitR (splitL (splitL (splitL (splitL (splitR (splitL (splitL (splitR (splitL (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitR root)))))))))))))))))) = true :=
  cover4_step cov230_t_RLLLRLLLLRLLRLLLLRL cov230_t_RLLLRLLLLRLLRLLLLRR
theorem cov230_t_RLLLRLLLLRLLRLLLL : cover4 230 true 33 (splitL (splitL (splitL (splitL (splitR (splitL (splitL (splitR (splitL (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitR root))))))))))))))))) = true :=
  cover4_step cov230_t_RLLLRLLLLRLLRLLLLL cov230_t_RLLLRLLLLRLLRLLLLR
theorem cov230_t_RLLLRLLLLRLLRLLLRL : cover4 230 true 32 (splitL (splitR (splitL (splitL (splitL (splitR (splitL (splitL (splitR (splitL (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitR root)))))))))))))))))) = true := by decide +kernel
theorem cov230_t_RLLLRLLLLRLLRLLLRRLLL : cover4 230 true 29 (splitL (splitL (splitL (splitR (splitR (splitL (splitL (splitL (splitR (splitL (splitL (splitR (splitL (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitR root))))))))))))))))))))) = true := by decide +kernel
theorem cov230_t_RLLLRLLLLRLLRLLLRRLLR : cover4 230 true 29 (splitR (splitL (splitL (splitR (splitR (splitL (splitL (splitL (splitR (splitL (splitL (splitR (splitL (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitR root))))))))))))))))))))) = true := by decide +kernel
theorem cov230_t_RLLLRLLLLRLLRLLLRRLL : cover4 230 true 30 (splitL (splitL (splitR (splitR (splitL (splitL (splitL (splitR (splitL (splitL (splitR (splitL (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitR root)))))))))))))))))))) = true :=
  cover4_step cov230_t_RLLLRLLLLRLLRLLLRRLLL cov230_t_RLLLRLLLLRLLRLLLRRLLR
theorem cov230_t_RLLLRLLLLRLLRLLLRRLR : cover4 230 true 30 (splitR (splitL (splitR (splitR (splitL (splitL (splitL (splitR (splitL (splitL (splitR (splitL (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitR root)))))))))))))))))))) = true := by decide +kernel
theorem cov230_t_RLLLRLLLLRLLRLLLRRL : cover4 230 true 31 (splitL (splitR (splitR (splitL (splitL (splitL (splitR (splitL (splitL (splitR (splitL (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitR root))))))))))))))))))) = true :=
  cover4_step cov230_t_RLLLRLLLLRLLRLLLRRLL cov230_t_RLLLRLLLLRLLRLLLRRLR
theorem cov230_t_RLLLRLLLLRLLRLLLRRR : cover4 230 true 31 (splitR (splitR (splitR (splitL (splitL (splitL (splitR (splitL (splitL (splitR (splitL (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitR root))))))))))))))))))) = true := by decide +kernel
theorem cov230_t_RLLLRLLLLRLLRLLLRR : cover4 230 true 32 (splitR (splitR (splitL (splitL (splitL (splitR (splitL (splitL (splitR (splitL (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitR root)))))))))))))))))) = true :=
  cover4_step cov230_t_RLLLRLLLLRLLRLLLRRL cov230_t_RLLLRLLLLRLLRLLLRRR
theorem cov230_t_RLLLRLLLLRLLRLLLR : cover4 230 true 33 (splitR (splitL (splitL (splitL (splitR (splitL (splitL (splitR (splitL (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitR root))))))))))))))))) = true :=
  cover4_step cov230_t_RLLLRLLLLRLLRLLLRL cov230_t_RLLLRLLLLRLLRLLLRR
theorem cov230_t_RLLLRLLLLRLLRLLL : cover4 230 true 34 (splitL (splitL (splitL (splitR (splitL (splitL (splitR (splitL (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitR root)))))))))))))))) = true :=
  cover4_step cov230_t_RLLLRLLLLRLLRLLLL cov230_t_RLLLRLLLLRLLRLLLR
theorem cov230_t_RLLLRLLLLRLLRLLR : cover4 230 true 34 (splitR (splitL (splitL (splitR (splitL (splitL (splitR (splitL (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitR root)))))))))))))))) = true := by decide +kernel
theorem cov230_t_RLLLRLLLLRLLRLL : cover4 230 true 35 (splitL (splitL (splitR (splitL (splitL (splitR (splitL (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitR root))))))))))))))) = true :=
  cover4_step cov230_t_RLLLRLLLLRLLRLLL cov230_t_RLLLRLLLLRLLRLLR
theorem cov230_t_RLLLRLLLLRLLRLR : cover4 230 true 35 (splitR (splitL (splitR (splitL (splitL (splitR (splitL (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitR root))))))))))))))) = true := by decide +kernel
theorem cov230_t_RLLLRLLLLRLLRL : cover4 230 true 36 (splitL (splitR (splitL (splitL (splitR (splitL (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitR root)))))))))))))) = true :=
  cover4_step cov230_t_RLLLRLLLLRLLRLL cov230_t_RLLLRLLLLRLLRLR
theorem cov230_t_RLLLRLLLLRLLRRLLLLLLL : cover4 230 true 29 (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitR (splitR (splitL (splitL (splitR (splitL (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitR root))))))))))))))))))))) = true := by decide +kernel
theorem cov230_t_RLLLRLLLLRLLRRLLLLLLR : cover4 230 true 29 (splitR (splitL (splitL (splitL (splitL (splitL (splitL (splitR (splitR (splitL (splitL (splitR (splitL (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitR root))))))))))))))))))))) = true := by decide +kernel
theorem cov230_t_RLLLRLLLLRLLRRLLLLLL : cover4 230 true 30 (splitL (splitL (splitL (splitL (splitL (splitL (splitR (splitR (splitL (splitL (splitR (splitL (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitR root)))))))))))))))))))) = true :=
  cover4_step cov230_t_RLLLRLLLLRLLRRLLLLLLL cov230_t_RLLLRLLLLRLLRRLLLLLLR
theorem cov230_t_RLLLRLLLLRLLRRLLLLLR : cover4 230 true 30 (splitR (splitL (splitL (splitL (splitL (splitL (splitR (splitR (splitL (splitL (splitR (splitL (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitR root)))))))))))))))))))) = true := by decide +kernel
theorem cov230_t_RLLLRLLLLRLLRRLLLLL : cover4 230 true 31 (splitL (splitL (splitL (splitL (splitL (splitR (splitR (splitL (splitL (splitR (splitL (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitR root))))))))))))))))))) = true :=
  cover4_step cov230_t_RLLLRLLLLRLLRRLLLLLL cov230_t_RLLLRLLLLRLLRRLLLLLR
theorem cov230_t_RLLLRLLLLRLLRRLLLLR : cover4 230 true 31 (splitR (splitL (splitL (splitL (splitL (splitR (splitR (splitL (splitL (splitR (splitL (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitR root))))))))))))))))))) = true := by decide +kernel
theorem cov230_t_RLLLRLLLLRLLRRLLLL : cover4 230 true 32 (splitL (splitL (splitL (splitL (splitR (splitR (splitL (splitL (splitR (splitL (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitR root)))))))))))))))))) = true :=
  cover4_step cov230_t_RLLLRLLLLRLLRRLLLLL cov230_t_RLLLRLLLLRLLRRLLLLR
theorem cov230_t_RLLLRLLLLRLLRRLLLRL : cover4 230 true 31 (splitL (splitR (splitL (splitL (splitL (splitR (splitR (splitL (splitL (splitR (splitL (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitR root))))))))))))))))))) = true := by decide +kernel
theorem cov230_t_RLLLRLLLLRLLRRLLLRR : cover4 230 true 31 (splitR (splitR (splitL (splitL (splitL (splitR (splitR (splitL (splitL (splitR (splitL (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitR root))))))))))))))))))) = true := by decide +kernel
theorem cov230_t_RLLLRLLLLRLLRRLLLR : cover4 230 true 32 (splitR (splitL (splitL (splitL (splitR (splitR (splitL (splitL (splitR (splitL (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitR root)))))))))))))))))) = true :=
  cover4_step cov230_t_RLLLRLLLLRLLRRLLLRL cov230_t_RLLLRLLLLRLLRRLLLRR
theorem cov230_t_RLLLRLLLLRLLRRLLL : cover4 230 true 33 (splitL (splitL (splitL (splitR (splitR (splitL (splitL (splitR (splitL (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitR root))))))))))))))))) = true :=
  cover4_step cov230_t_RLLLRLLLLRLLRRLLLL cov230_t_RLLLRLLLLRLLRRLLLR
theorem cov230_t_RLLLRLLLLRLLRRLLRLLLL : cover4 230 true 29 (splitL (splitL (splitL (splitL (splitR (splitL (splitL (splitR (splitR (splitL (splitL (splitR (splitL (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitR root))))))))))))))))))))) = true := by decide +kernel
theorem cov230_t_RLLLRLLLLRLLRRLLRLLLR : cover4 230 true 29 (splitR (splitL (splitL (splitL (splitR (splitL (splitL (splitR (splitR (splitL (splitL (splitR (splitL (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitR root))))))))))))))))))))) = true := by decide +kernel
theorem cov230_t_RLLLRLLLLRLLRRLLRLLL : cover4 230 true 30 (splitL (splitL (splitL (splitR (splitL (splitL (splitR (splitR (splitL (splitL (splitR (splitL (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitR root)))))))))))))))))))) = true :=
  cover4_step cov230_t_RLLLRLLLLRLLRRLLRLLLL cov230_t_RLLLRLLLLRLLRRLLRLLLR
theorem cov230_t_RLLLRLLLLRLLRRLLRLLR : cover4 230 true 30 (splitR (splitL (splitL (splitR (splitL (splitL (splitR (splitR (splitL (splitL (splitR (splitL (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitR root)))))))))))))))))))) = true := by decide +kernel
theorem cov230_t_RLLLRLLLLRLLRRLLRLL : cover4 230 true 31 (splitL (splitL (splitR (splitL (splitL (splitR (splitR (splitL (splitL (splitR (splitL (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitR root))))))))))))))))))) = true :=
  cover4_step cov230_t_RLLLRLLLLRLLRRLLRLLL cov230_t_RLLLRLLLLRLLRRLLRLLR
theorem cov230_t_RLLLRLLLLRLLRRLLRLR : cover4 230 true 31 (splitR (splitL (splitR (splitL (splitL (splitR (splitR (splitL (splitL (splitR (splitL (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitR root))))))))))))))))))) = true := by decide +kernel
theorem cov230_t_RLLLRLLLLRLLRRLLRL : cover4 230 true 32 (splitL (splitR (splitL (splitL (splitR (splitR (splitL (splitL (splitR (splitL (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitR root)))))))))))))))))) = true :=
  cover4_step cov230_t_RLLLRLLLLRLLRRLLRLL cov230_t_RLLLRLLLLRLLRRLLRLR
theorem cov230_t_RLLLRLLLLRLLRRLLRRLLL : cover4 230 true 29 (splitL (splitL (splitL (splitR (splitR (splitL (splitL (splitR (splitR (splitL (splitL (splitR (splitL (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitR root))))))))))))))))))))) = true := by decide +kernel
theorem cov230_t_RLLLRLLLLRLLRRLLRRLLR : cover4 230 true 29 (splitR (splitL (splitL (splitR (splitR (splitL (splitL (splitR (splitR (splitL (splitL (splitR (splitL (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitR root))))))))))))))))))))) = true := by decide +kernel
theorem cov230_t_RLLLRLLLLRLLRRLLRRLL : cover4 230 true 30 (splitL (splitL (splitR (splitR (splitL (splitL (splitR (splitR (splitL (splitL (splitR (splitL (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitR root)))))))))))))))))))) = true :=
  cover4_step cov230_t_RLLLRLLLLRLLRRLLRRLLL cov230_t_RLLLRLLLLRLLRRLLRRLLR
theorem cov230_t_RLLLRLLLLRLLRRLLRRLR : cover4 230 true 30 (splitR (splitL (splitR (splitR (splitL (splitL (splitR (splitR (splitL (splitL (splitR (splitL (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitR root)))))))))))))))))))) = true := by decide +kernel
theorem cov230_t_RLLLRLLLLRLLRRLLRRL : cover4 230 true 31 (splitL (splitR (splitR (splitL (splitL (splitR (splitR (splitL (splitL (splitR (splitL (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitR root))))))))))))))))))) = true :=
  cover4_step cov230_t_RLLLRLLLLRLLRRLLRRLL cov230_t_RLLLRLLLLRLLRRLLRRLR
theorem cov230_t_RLLLRLLLLRLLRRLLRRR : cover4 230 true 31 (splitR (splitR (splitR (splitL (splitL (splitR (splitR (splitL (splitL (splitR (splitL (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitR root))))))))))))))))))) = true := by decide +kernel
theorem cov230_t_RLLLRLLLLRLLRRLLRR : cover4 230 true 32 (splitR (splitR (splitL (splitL (splitR (splitR (splitL (splitL (splitR (splitL (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitR root)))))))))))))))))) = true :=
  cover4_step cov230_t_RLLLRLLLLRLLRRLLRRL cov230_t_RLLLRLLLLRLLRRLLRRR
theorem cov230_t_RLLLRLLLLRLLRRLLR : cover4 230 true 33 (splitR (splitL (splitL (splitR (splitR (splitL (splitL (splitR (splitL (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitR root))))))))))))))))) = true :=
  cover4_step cov230_t_RLLLRLLLLRLLRRLLRL cov230_t_RLLLRLLLLRLLRRLLRR
theorem cov230_t_RLLLRLLLLRLLRRLL : cover4 230 true 34 (splitL (splitL (splitR (splitR (splitL (splitL (splitR (splitL (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitR root)))))))))))))))) = true :=
  cover4_step cov230_t_RLLLRLLLLRLLRRLLL cov230_t_RLLLRLLLLRLLRRLLR
theorem cov230_t_RLLLRLLLLRLLRRLR : cover4 230 true 34 (splitR (splitL (splitR (splitR (splitL (splitL (splitR (splitL (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitR root)))))))))))))))) = true := by decide +kernel
theorem cov230_t_RLLLRLLLLRLLRRL : cover4 230 true 35 (splitL (splitR (splitR (splitL (splitL (splitR (splitL (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitR root))))))))))))))) = true :=
  cover4_step cov230_t_RLLLRLLLLRLLRRLL cov230_t_RLLLRLLLLRLLRRLR
theorem cov230_t_RLLLRLLLLRLLRRR : cover4 230 true 35 (splitR (splitR (splitR (splitL (splitL (splitR (splitL (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitR root))))))))))))))) = true := by decide +kernel
theorem cov230_t_RLLLRLLLLRLLRR : cover4 230 true 36 (splitR (splitR (splitL (splitL (splitR (splitL (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitR root)))))))))))))) = true :=
  cover4_step cov230_t_RLLLRLLLLRLLRRL cov230_t_RLLLRLLLLRLLRRR
theorem cov230_t_RLLLRLLLLRLLR : cover4 230 true 37 (splitR (splitL (splitL (splitR (splitL (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitR root))))))))))))) = true :=
  cover4_step cov230_t_RLLLRLLLLRLLRL cov230_t_RLLLRLLLLRLLRR
theorem cov230_t_RLLLRLLLLRLL : cover4 230 true 38 (splitL (splitL (splitR (splitL (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitR root)))))))))))) = true :=
  cover4_step cov230_t_RLLLRLLLLRLLL cov230_t_RLLLRLLLLRLLR
theorem cov230_t_RLLLRLLLLRLRL : cover4 230 true 37 (splitL (splitR (splitL (splitR (splitL (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitR root))))))))))))) = true := by decide +kernel
theorem cov230_t_RLLLRLLLLRLRR : cover4 230 true 37 (splitR (splitR (splitL (splitR (splitL (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitR root))))))))))))) = true := by decide +kernel
theorem cov230_t_RLLLRLLLLRLR : cover4 230 true 38 (splitR (splitL (splitR (splitL (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitR root)))))))))))) = true :=
  cover4_step cov230_t_RLLLRLLLLRLRL cov230_t_RLLLRLLLLRLRR
theorem cov230_t_RLLLRLLLLRL : cover4 230 true 39 (splitL (splitR (splitL (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitR root))))))))))) = true :=
  cover4_step cov230_t_RLLLRLLLLRLL cov230_t_RLLLRLLLLRLR
theorem cov230_t_RLLLRLLLLRRLL : cover4 230 true 37 (splitL (splitL (splitR (splitR (splitL (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitR root))))))))))))) = true := by decide +kernel
theorem cov230_t_RLLLRLLLLRRLR : cover4 230 true 37 (splitR (splitL (splitR (splitR (splitL (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitR root))))))))))))) = true := by decide +kernel
theorem cov230_t_RLLLRLLLLRRL : cover4 230 true 38 (splitL (splitR (splitR (splitL (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitR root)))))))))))) = true :=
  cover4_step cov230_t_RLLLRLLLLRRLL cov230_t_RLLLRLLLLRRLR
theorem cov230_t_RLLLRLLLLRRR : cover4 230 true 38 (splitR (splitR (splitR (splitL (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitR root)))))))))))) = true := by decide +kernel
theorem cov230_t_RLLLRLLLLRR : cover4 230 true 39 (splitR (splitR (splitL (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitR root))))))))))) = true :=
  cover4_step cov230_t_RLLLRLLLLRRL cov230_t_RLLLRLLLLRRR
theorem cov230_t_RLLLRLLLLR : cover4 230 true 40 (splitR (splitL (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitR root)))))))))) = true :=
  cover4_step cov230_t_RLLLRLLLLRL cov230_t_RLLLRLLLLRR
theorem cov230_t_RLLLRLLLL : cover4 230 true 41 (splitL (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitR root))))))))) = true :=
  cover4_step cov230_t_RLLLRLLLLL cov230_t_RLLLRLLLLR
theorem cov230_t_RLLLRLLLRLLLLL : cover4 230 true 36 (splitL (splitL (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitR root)))))))))))))) = true := by decide +kernel
theorem cov230_t_RLLLRLLLRLLLLRLLL : cover4 230 true 33 (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitR root))))))))))))))))) = true := by decide +kernel
theorem cov230_t_RLLLRLLLRLLLLRLLR : cover4 230 true 33 (splitR (splitL (splitL (splitR (splitL (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitR root))))))))))))))))) = true := by decide +kernel
theorem cov230_t_RLLLRLLLRLLLLRLL : cover4 230 true 34 (splitL (splitL (splitR (splitL (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitR root)))))))))))))))) = true :=
  cover4_step cov230_t_RLLLRLLLRLLLLRLLL cov230_t_RLLLRLLLRLLLLRLLR
theorem cov230_t_RLLLRLLLRLLLLRLR : cover4 230 true 34 (splitR (splitL (splitR (splitL (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitR root)))))))))))))))) = true := by decide +kernel
theorem cov230_t_RLLLRLLLRLLLLRL : cover4 230 true 35 (splitL (splitR (splitL (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitR root))))))))))))))) = true :=
  cover4_step cov230_t_RLLLRLLLRLLLLRLL cov230_t_RLLLRLLLRLLLLRLR
theorem cov230_t_RLLLRLLLRLLLLRR : cover4 230 true 35 (splitR (splitR (splitL (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitR root))))))))))))))) = true := by decide +kernel
theorem cov230_t_RLLLRLLLRLLLLR : cover4 230 true 36 (splitR (splitL (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitR root)))))))))))))) = true :=
  cover4_step cov230_t_RLLLRLLLRLLLLRL cov230_t_RLLLRLLLRLLLLRR
theorem cov230_t_RLLLRLLLRLLLL : cover4 230 true 37 (splitL (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitR root))))))))))))) = true :=
  cover4_step cov230_t_RLLLRLLLRLLLLL cov230_t_RLLLRLLLRLLLLR
theorem cov230_t_RLLLRLLLRLLLRL : cover4 230 true 36 (splitL (splitR (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitR root)))))))))))))) = true := by decide +kernel
theorem cov230_t_RLLLRLLLRLLLRRLLLL : cover4 230 true 32 (splitL (splitL (splitL (splitL (splitR (splitR (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitR root)))))))))))))))))) = true := by decide +kernel
theorem cov230_t_RLLLRLLLRLLLRRLLLR : cover4 230 true 32 (splitR (splitL (splitL (splitL (splitR (splitR (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitR root)))))))))))))))))) = true := by decide +kernel
theorem cov230_t_RLLLRLLLRLLLRRLLL : cover4 230 true 33 (splitL (splitL (splitL (splitR (splitR (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitR root))))))))))))))))) = true :=
  cover4_step cov230_t_RLLLRLLLRLLLRRLLLL cov230_t_RLLLRLLLRLLLRRLLLR
theorem cov230_t_RLLLRLLLRLLLRRLLRL : cover4 230 true 32 (splitL (splitR (splitL (splitL (splitR (splitR (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitR root)))))))))))))))))) = true := by decide +kernel
theorem cov230_t_RLLLRLLLRLLLRRLLRR : cover4 230 true 32 (splitR (splitR (splitL (splitL (splitR (splitR (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitR root)))))))))))))))))) = true := by decide +kernel
theorem cov230_t_RLLLRLLLRLLLRRLLR : cover4 230 true 33 (splitR (splitL (splitL (splitR (splitR (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitR root))))))))))))))))) = true :=
  cover4_step cov230_t_RLLLRLLLRLLLRRLLRL cov230_t_RLLLRLLLRLLLRRLLRR
theorem cov230_t_RLLLRLLLRLLLRRLL : cover4 230 true 34 (splitL (splitL (splitR (splitR (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitR root)))))))))))))))) = true :=
  cover4_step cov230_t_RLLLRLLLRLLLRRLLL cov230_t_RLLLRLLLRLLLRRLLR
theorem cov230_t_RLLLRLLLRLLLRRLR : cover4 230 true 34 (splitR (splitL (splitR (splitR (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitR root)))))))))))))))) = true := by decide +kernel
theorem cov230_t_RLLLRLLLRLLLRRL : cover4 230 true 35 (splitL (splitR (splitR (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitR root))))))))))))))) = true :=
  cover4_step cov230_t_RLLLRLLLRLLLRRLL cov230_t_RLLLRLLLRLLLRRLR
theorem cov230_t_RLLLRLLLRLLLRRR : cover4 230 true 35 (splitR (splitR (splitR (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitR root))))))))))))))) = true := by decide +kernel
theorem cov230_t_RLLLRLLLRLLLRR : cover4 230 true 36 (splitR (splitR (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitR root)))))))))))))) = true :=
  cover4_step cov230_t_RLLLRLLLRLLLRRL cov230_t_RLLLRLLLRLLLRRR
theorem cov230_t_RLLLRLLLRLLLR : cover4 230 true 37 (splitR (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitR root))))))))))))) = true :=
  cover4_step cov230_t_RLLLRLLLRLLLRL cov230_t_RLLLRLLLRLLLRR
theorem cov230_t_RLLLRLLLRLLL : cover4 230 true 38 (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitR root)))))))))))) = true :=
  cover4_step cov230_t_RLLLRLLLRLLLL cov230_t_RLLLRLLLRLLLR
theorem cov230_t_RLLLRLLLRLLR : cover4 230 true 38 (splitR (splitL (splitL (splitR (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitR root)))))))))))) = true := by decide +kernel
theorem cov230_t_RLLLRLLLRLL : cover4 230 true 39 (splitL (splitL (splitR (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitR root))))))))))) = true :=
  cover4_step cov230_t_RLLLRLLLRLLL cov230_t_RLLLRLLLRLLR
theorem cov230_t_RLLLRLLLRLR : cover4 230 true 39 (splitR (splitL (splitR (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitR root))))))))))) = true := by decide +kernel
theorem cov230_t_RLLLRLLLRL : cover4 230 true 40 (splitL (splitR (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitR root)))))))))) = true :=
  cover4_step cov230_t_RLLLRLLLRLL cov230_t_RLLLRLLLRLR
theorem cov230_t_RLLLRLLLRRLLLLLLLLL : cover4 230 true 31 (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitR (splitR (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitR root))))))))))))))))))) = true := by decide +kernel
theorem cov230_t_RLLLRLLLRRLLLLLLLLR : cover4 230 true 31 (splitR (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitR (splitR (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitR root))))))))))))))))))) = true := by decide +kernel
theorem cov230_t_RLLLRLLLRRLLLLLLLL : cover4 230 true 32 (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitR (splitR (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitR root)))))))))))))))))) = true :=
  cover4_step cov230_t_RLLLRLLLRRLLLLLLLLL cov230_t_RLLLRLLLRRLLLLLLLLR
theorem cov230_t_RLLLRLLLRRLLLLLLLRLLL : cover4 230 true 29 (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitR (splitR (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitR root))))))))))))))))))))) = true := by decide +kernel
theorem cov230_t_RLLLRLLLRRLLLLLLLRLLR : cover4 230 true 29 (splitR (splitL (splitL (splitR (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitR (splitR (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitR root))))))))))))))))))))) = true := by decide +kernel
theorem cov230_t_RLLLRLLLRRLLLLLLLRLL : cover4 230 true 30 (splitL (splitL (splitR (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitR (splitR (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitR root)))))))))))))))))))) = true :=
  cover4_step cov230_t_RLLLRLLLRRLLLLLLLRLLL cov230_t_RLLLRLLLRRLLLLLLLRLLR
theorem cov230_t_RLLLRLLLRRLLLLLLLRLR : cover4 230 true 30 (splitR (splitL (splitR (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitR (splitR (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitR root)))))))))))))))))))) = true := by decide +kernel
theorem cov230_t_RLLLRLLLRRLLLLLLLRL : cover4 230 true 31 (splitL (splitR (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitR (splitR (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitR root))))))))))))))))))) = true :=
  cover4_step cov230_t_RLLLRLLLRRLLLLLLLRLL cov230_t_RLLLRLLLRRLLLLLLLRLR
theorem cov230_t_RLLLRLLLRRLLLLLLLRR : cover4 230 true 31 (splitR (splitR (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitR (splitR (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitR root))))))))))))))))))) = true := by decide +kernel
theorem cov230_t_RLLLRLLLRRLLLLLLLR : cover4 230 true 32 (splitR (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitR (splitR (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitR root)))))))))))))))))) = true :=
  cover4_step cov230_t_RLLLRLLLRRLLLLLLLRL cov230_t_RLLLRLLLRRLLLLLLLRR
theorem cov230_t_RLLLRLLLRRLLLLLLL : cover4 230 true 33 (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitR (splitR (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitR root))))))))))))))))) = true :=
  cover4_step cov230_t_RLLLRLLLRRLLLLLLLL cov230_t_RLLLRLLLRRLLLLLLLR
theorem cov230_t_RLLLRLLLRRLLLLLLRLLL : cover4 230 true 30 (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitL (splitL (splitL (splitR (splitR (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitR root)))))))))))))))))))) = true := by decide +kernel
theorem cov230_t_RLLLRLLLRRLLLLLLRLLR : cover4 230 true 30 (splitR (splitL (splitL (splitR (splitL (splitL (splitL (splitL (splitL (splitL (splitR (splitR (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitR root)))))))))))))))))))) = true := by decide +kernel
theorem cov230_t_RLLLRLLLRRLLLLLLRLL : cover4 230 true 31 (splitL (splitL (splitR (splitL (splitL (splitL (splitL (splitL (splitL (splitR (splitR (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitR root))))))))))))))))))) = true :=
  cover4_step cov230_t_RLLLRLLLRRLLLLLLRLLL cov230_t_RLLLRLLLRRLLLLLLRLLR
theorem cov230_t_RLLLRLLLRRLLLLLLRLR : cover4 230 true 31 (splitR (splitL (splitR (splitL (splitL (splitL (splitL (splitL (splitL (splitR (splitR (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitR root))))))))))))))))))) = true := by decide +kernel
theorem cov230_t_RLLLRLLLRRLLLLLLRL : cover4 230 true 32 (splitL (splitR (splitL (splitL (splitL (splitL (splitL (splitL (splitR (splitR (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitR root)))))))))))))))))) = true :=
  cover4_step cov230_t_RLLLRLLLRRLLLLLLRLL cov230_t_RLLLRLLLRRLLLLLLRLR
theorem cov230_t_RLLLRLLLRRLLLLLLRRLLL : cover4 230 true 29 (splitL (splitL (splitL (splitR (splitR (splitL (splitL (splitL (splitL (splitL (splitL (splitR (splitR (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitR root))))))))))))))))))))) = true := by decide +kernel
theorem cov230_t_RLLLRLLLRRLLLLLLRRLLR : cover4 230 true 29 (splitR (splitL (splitL (splitR (splitR (splitL (splitL (splitL (splitL (splitL (splitL (splitR (splitR (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitR root))))))))))))))))))))) = true := by decide +kernel
theorem cov230_t_RLLLRLLLRRLLLLLLRRLL : cover4 230 true 30 (splitL (splitL (splitR (splitR (splitL (splitL (splitL (splitL (splitL (splitL (splitR (splitR (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitR root)))))))))))))))))))) = true :=
  cover4_step cov230_t_RLLLRLLLRRLLLLLLRRLLL cov230_t_RLLLRLLLRRLLLLLLRRLLR
theorem cov230_t_RLLLRLLLRRLLLLLLRRLR : cover4 230 true 30 (splitR (splitL (splitR (splitR (splitL (splitL (splitL (splitL (splitL (splitL (splitR (splitR (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitR root)))))))))))))))))))) = true := by decide +kernel
theorem cov230_t_RLLLRLLLRRLLLLLLRRL : cover4 230 true 31 (splitL (splitR (splitR (splitL (splitL (splitL (splitL (splitL (splitL (splitR (splitR (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitR root))))))))))))))))))) = true :=
  cover4_step cov230_t_RLLLRLLLRRLLLLLLRRLL cov230_t_RLLLRLLLRRLLLLLLRRLR
theorem cov230_t_RLLLRLLLRRLLLLLLRRR : cover4 230 true 31 (splitR (splitR (splitR (splitL (splitL (splitL (splitL (splitL (splitL (splitR (splitR (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitR root))))))))))))))))))) = true := by decide +kernel
theorem cov230_t_RLLLRLLLRRLLLLLLRR : cover4 230 true 32 (splitR (splitR (splitL (splitL (splitL (splitL (splitL (splitL (splitR (splitR (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitR root)))))))))))))))))) = true :=
  cover4_step cov230_t_RLLLRLLLRRLLLLLLRRL cov230_t_RLLLRLLLRRLLLLLLRRR
theorem cov230_t_RLLLRLLLRRLLLLLLR : cover4 230 true 33 (splitR (splitL (splitL (splitL (splitL (splitL (splitL (splitR (splitR (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitR root))))))))))))))))) = true :=
  cover4_step cov230_t_RLLLRLLLRRLLLLLLRL cov230_t_RLLLRLLLRRLLLLLLRR
theorem cov230_t_RLLLRLLLRRLLLLLL : cover4 230 true 34 (splitL (splitL (splitL (splitL (splitL (splitL (splitR (splitR (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitR root)))))))))))))))) = true :=
  cover4_step cov230_t_RLLLRLLLRRLLLLLLL cov230_t_RLLLRLLLRRLLLLLLR
theorem cov230_t_RLLLRLLLRRLLLLLR : cover4 230 true 34 (splitR (splitL (splitL (splitL (splitL (splitL (splitR (splitR (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitR root)))))))))))))))) = true := by decide +kernel
theorem cov230_t_RLLLRLLLRRLLLLL : cover4 230 true 35 (splitL (splitL (splitL (splitL (splitL (splitR (splitR (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitR root))))))))))))))) = true :=
  cover4_step cov230_t_RLLLRLLLRRLLLLLL cov230_t_RLLLRLLLRRLLLLLR
theorem cov230_t_RLLLRLLLRRLLLLR : cover4 230 true 35 (splitR (splitL (splitL (splitL (splitL (splitR (splitR (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitR root))))))))))))))) = true := by decide +kernel
theorem cov230_t_RLLLRLLLRRLLLL : cover4 230 true 36 (splitL (splitL (splitL (splitL (splitR (splitR (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitR root)))))))))))))) = true :=
  cover4_step cov230_t_RLLLRLLLRRLLLLL cov230_t_RLLLRLLLRRLLLLR
theorem cov230_t_RLLLRLLLRRLLLRLLLLLLL : cover4 230 true 29 (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitR (splitR (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitR root))))))))))))))))))))) = true := by decide +kernel
theorem cov230_t_RLLLRLLLRRLLLRLLLLLLR : cover4 230 true 29 (splitR (splitL (splitL (splitL (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitR (splitR (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitR root))))))))))))))))))))) = true := by decide +kernel
theorem cov230_t_RLLLRLLLRRLLLRLLLLLL : cover4 230 true 30 (splitL (splitL (splitL (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitR (splitR (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitR root)))))))))))))))))))) = true :=
  cover4_step cov230_t_RLLLRLLLRRLLLRLLLLLLL cov230_t_RLLLRLLLRRLLLRLLLLLLR
theorem cov230_t_RLLLRLLLRRLLLRLLLLLR : cover4 230 true 30 (splitR (splitL (splitL (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitR (splitR (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitR root)))))))))))))))))))) = true := by decide +kernel
theorem cov230_t_RLLLRLLLRRLLLRLLLLL : cover4 230 true 31 (splitL (splitL (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitR (splitR (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitR root))))))))))))))))))) = true :=
  cover4_step cov230_t_RLLLRLLLRRLLLRLLLLLL cov230_t_RLLLRLLLRRLLLRLLLLLR
theorem cov230_t_RLLLRLLLRRLLLRLLLLR : cover4 230 true 31 (splitR (splitL (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitR (splitR (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitR root))))))))))))))))))) = true := by decide +kernel
theorem cov230_t_RLLLRLLLRRLLLRLLLL : cover4 230 true 32 (splitL (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitR (splitR (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitR root)))))))))))))))))) = true :=
  cover4_step cov230_t_RLLLRLLLRRLLLRLLLLL cov230_t_RLLLRLLLRRLLLRLLLLR
theorem cov230_t_RLLLRLLLRRLLLRLLLRLLL : cover4 230 true 29 (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitR (splitR (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitR root))))))))))))))))))))) = true := by decide +kernel
theorem cov230_t_RLLLRLLLRRLLLRLLLRLLR : cover4 230 true 29 (splitR (splitL (splitL (splitR (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitR (splitR (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitR root))))))))))))))))))))) = true := by decide +kernel
theorem cov230_t_RLLLRLLLRRLLLRLLLRLL : cover4 230 true 30 (splitL (splitL (splitR (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitR (splitR (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitR root)))))))))))))))))))) = true :=
  cover4_step cov230_t_RLLLRLLLRRLLLRLLLRLLL cov230_t_RLLLRLLLRRLLLRLLLRLLR
theorem cov230_t_RLLLRLLLRRLLLRLLLRLR : cover4 230 true 30 (splitR (splitL (splitR (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitR (splitR (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitR root)))))))))))))))))))) = true := by decide +kernel
theorem cov230_t_RLLLRLLLRRLLLRLLLRL : cover4 230 true 31 (splitL (splitR (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitR (splitR (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitR root))))))))))))))))))) = true :=
  cover4_step cov230_t_RLLLRLLLRRLLLRLLLRLL cov230_t_RLLLRLLLRRLLLRLLLRLR
theorem cov230_t_RLLLRLLLRRLLLRLLLRR : cover4 230 true 31 (splitR (splitR (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitR (splitR (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitR root))))))))))))))))))) = true := by decide +kernel
theorem cov230_t_RLLLRLLLRRLLLRLLLR : cover4 230 true 32 (splitR (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitR (splitR (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitR root)))))))))))))))))) = true :=
  cover4_step cov230_t_RLLLRLLLRRLLLRLLLRL cov230_t_RLLLRLLLRRLLLRLLLRR
theorem cov230_t_RLLLRLLLRRLLLRLLL : cover4 230 true 33 (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitR (splitR (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitR root))))))))))))))))) = true :=
  cover4_step cov230_t_RLLLRLLLRRLLLRLLLL cov230_t_RLLLRLLLRRLLLRLLLR
theorem cov230_t_RLLLRLLLRRLLLRLLRLLLL : cover4 230 true 29 (splitL (splitL (splitL (splitL (splitR (splitL (splitL (splitR (splitL (splitL (splitL (splitR (splitR (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitR root))))))))))))))))))))) = true := by decide +kernel
theorem cov230_t_RLLLRLLLRRLLLRLLRLLLR : cover4 230 true 29 (splitR (splitL (splitL (splitL (splitR (splitL (splitL (splitR (splitL (splitL (splitL (splitR (splitR (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitR root))))))))))))))))))))) = true := by decide +kernel
theorem cov230_t_RLLLRLLLRRLLLRLLRLLL : cover4 230 true 30 (splitL (splitL (splitL (splitR (splitL (splitL (splitR (splitL (splitL (splitL (splitR (splitR (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitR root)))))))))))))))))))) = true :=
  cover4_step cov230_t_RLLLRLLLRRLLLRLLRLLLL cov230_t_RLLLRLLLRRLLLRLLRLLLR
theorem cov230_t_RLLLRLLLRRLLLRLLRLLR : cover4 230 true 30 (splitR (splitL (splitL (splitR (splitL (splitL (splitR (splitL (splitL (splitL (splitR (splitR (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitR root)))))))))))))))))))) = true := by decide +kernel
theorem cov230_t_RLLLRLLLRRLLLRLLRLL : cover4 230 true 31 (splitL (splitL (splitR (splitL (splitL (splitR (splitL (splitL (splitL (splitR (splitR (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitR root))))))))))))))))))) = true :=
  cover4_step cov230_t_RLLLRLLLRRLLLRLLRLLL cov230_t_RLLLRLLLRRLLLRLLRLLR
theorem cov230_t_RLLLRLLLRRLLLRLLRLR : cover4 230 true 31 (splitR (splitL (splitR (splitL (splitL (splitR (splitL (splitL (splitL (splitR (splitR (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitR root))))))))))))))))))) = true := by decide +kernel
theorem cov230_t_RLLLRLLLRRLLLRLLRL : cover4 230 true 32 (splitL (splitR (splitL (splitL (splitR (splitL (splitL (splitL (splitR (splitR (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitR root)))))))))))))))))) = true :=
  cover4_step cov230_t_RLLLRLLLRRLLLRLLRLL cov230_t_RLLLRLLLRRLLLRLLRLR
theorem cov230_t_RLLLRLLLRRLLLRLLRRLLL : cover4 230 true 29 (splitL (splitL (splitL (splitR (splitR (splitL (splitL (splitR (splitL (splitL (splitL (splitR (splitR (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitR root))))))))))))))))))))) = true := by decide +kernel
theorem cov230_t_RLLLRLLLRRLLLRLLRRLLR : cover4 230 true 29 (splitR (splitL (splitL (splitR (splitR (splitL (splitL (splitR (splitL (splitL (splitL (splitR (splitR (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitR root))))))))))))))))))))) = true := by decide +kernel
theorem cov230_t_RLLLRLLLRRLLLRLLRRLL : cover4 230 true 30 (splitL (splitL (splitR (splitR (splitL (splitL (splitR (splitL (splitL (splitL (splitR (splitR (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitR root)))))))))))))))))))) = true :=
  cover4_step cov230_t_RLLLRLLLRRLLLRLLRRLLL cov230_t_RLLLRLLLRRLLLRLLRRLLR
theorem cov230_t_RLLLRLLLRRLLLRLLRRLR : cover4 230 true 30 (splitR (splitL (splitR (splitR (splitL (splitL (splitR (splitL (splitL (splitL (splitR (splitR (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitR root)))))))))))))))))))) = true := by decide +kernel
theorem cov230_t_RLLLRLLLRRLLLRLLRRL : cover4 230 true 31 (splitL (splitR (splitR (splitL (splitL (splitR (splitL (splitL (splitL (splitR (splitR (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitR root))))))))))))))))))) = true :=
  cover4_step cov230_t_RLLLRLLLRRLLLRLLRRLL cov230_t_RLLLRLLLRRLLLRLLRRLR
theorem cov230_t_RLLLRLLLRRLLLRLLRRR : cover4 230 true 31 (splitR (splitR (splitR (splitL (splitL (splitR (splitL (splitL (splitL (splitR (splitR (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitR root))))))))))))))))))) = true := by decide +kernel
theorem cov230_t_RLLLRLLLRRLLLRLLRR : cover4 230 true 32 (splitR (splitR (splitL (splitL (splitR (splitL (splitL (splitL (splitR (splitR (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitR root)))))))))))))))))) = true :=
  cover4_step cov230_t_RLLLRLLLRRLLLRLLRRL cov230_t_RLLLRLLLRRLLLRLLRRR
theorem cov230_t_RLLLRLLLRRLLLRLLR : cover4 230 true 33 (splitR (splitL (splitL (splitR (splitL (splitL (splitL (splitR (splitR (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitR root))))))))))))))))) = true :=
  cover4_step cov230_t_RLLLRLLLRRLLLRLLRL cov230_t_RLLLRLLLRRLLLRLLRR
theorem cov230_t_RLLLRLLLRRLLLRLL : cover4 230 true 34 (splitL (splitL (splitR (splitL (splitL (splitL (splitR (splitR (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitR root)))))))))))))))) = true :=
  cover4_step cov230_t_RLLLRLLLRRLLLRLLL cov230_t_RLLLRLLLRRLLLRLLR
theorem cov230_t_RLLLRLLLRRLLLRLR : cover4 230 true 34 (splitR (splitL (splitR (splitL (splitL (splitL (splitR (splitR (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitR root)))))))))))))))) = true := by decide +kernel
theorem cov230_t_RLLLRLLLRRLLLRL : cover4 230 true 35 (splitL (splitR (splitL (splitL (splitL (splitR (splitR (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitR root))))))))))))))) = true :=
  cover4_step cov230_t_RLLLRLLLRRLLLRLL cov230_t_RLLLRLLLRRLLLRLR
theorem cov230_t_RLLLRLLLRRLLLRRL : cover4 230 true 34 (splitL (splitR (splitR (splitL (splitL (splitL (splitR (splitR (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitR root)))))))))))))))) = true := by decide +kernel
theorem cov230_t_RLLLRLLLRRLLLRRR : cover4 230 true 34 (splitR (splitR (splitR (splitL (splitL (splitL (splitR (splitR (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitR root)))))))))))))))) = true := by decide +kernel
theorem cov230_t_RLLLRLLLRRLLLRR : cover4 230 true 35 (splitR (splitR (splitL (splitL (splitL (splitR (splitR (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitR root))))))))))))))) = true :=
  cover4_step cov230_t_RLLLRLLLRRLLLRRL cov230_t_RLLLRLLLRRLLLRRR
theorem cov230_t_RLLLRLLLRRLLLR : cover4 230 true 36 (splitR (splitL (splitL (splitL (splitR (splitR (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitR root)))))))))))))) = true :=
  cover4_step cov230_t_RLLLRLLLRRLLLRL cov230_t_RLLLRLLLRRLLLRR
theorem cov230_t_RLLLRLLLRRLLL : cover4 230 true 37 (splitL (splitL (splitL (splitR (splitR (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitR root))))))))))))) = true :=
  cover4_step cov230_t_RLLLRLLLRRLLLL cov230_t_RLLLRLLLRRLLLR
theorem cov230_t_RLLLRLLLRRLLRLLLLLLLL : cover4 230 true 29 (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitR (splitL (splitL (splitR (splitR (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitR root))))))))))))))))))))) = true := by decide +kernel
theorem cov230_t_RLLLRLLLRRLLRLLLLLLLR : cover4 230 true 29 (splitR (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitR (splitL (splitL (splitR (splitR (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitR root))))))))))))))))))))) = true := by decide +kernel
theorem cov230_t_RLLLRLLLRRLLRLLLLLLL : cover4 230 true 30 (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitR (splitL (splitL (splitR (splitR (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitR root)))))))))))))))))))) = true :=
  cover4_step cov230_t_RLLLRLLLRRLLRLLLLLLLL cov230_t_RLLLRLLLRRLLRLLLLLLLR
theorem cov230_t_RLLLRLLLRRLLRLLLLLLR : cover4 230 true 30 (splitR (splitL (splitL (splitL (splitL (splitL (splitL (splitR (splitL (splitL (splitR (splitR (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitR root)))))))))))))))))))) = true := by decide +kernel
theorem cov230_t_RLLLRLLLRRLLRLLLLLL : cover4 230 true 31 (splitL (splitL (splitL (splitL (splitL (splitL (splitR (splitL (splitL (splitR (splitR (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitR root))))))))))))))))))) = true :=
  cover4_step cov230_t_RLLLRLLLRRLLRLLLLLLL cov230_t_RLLLRLLLRRLLRLLLLLLR
theorem cov230_t_RLLLRLLLRRLLRLLLLLR : cover4 230 true 31 (splitR (splitL (splitL (splitL (splitL (splitL (splitR (splitL (splitL (splitR (splitR (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitR root))))))))))))))))))) = true := by decide +kernel
theorem cov230_t_RLLLRLLLRRLLRLLLLL : cover4 230 true 32 (splitL (splitL (splitL (splitL (splitL (splitR (splitL (splitL (splitR (splitR (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitR root)))))))))))))))))) = true :=
  cover4_step cov230_t_RLLLRLLLRRLLRLLLLLL cov230_t_RLLLRLLLRRLLRLLLLLR
theorem cov230_t_RLLLRLLLRRLLRLLLLRLLL : cover4 230 true 29 (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitL (splitR (splitL (splitL (splitR (splitR (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitR root))))))))))))))))))))) = true := by decide +kernel
theorem cov230_t_RLLLRLLLRRLLRLLLLRLLR : cover4 230 true 29 (splitR (splitL (splitL (splitR (splitL (splitL (splitL (splitL (splitR (splitL (splitL (splitR (splitR (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitR root))))))))))))))))))))) = true := by decide +kernel
theorem cov230_t_RLLLRLLLRRLLRLLLLRLL : cover4 230 true 30 (splitL (splitL (splitR (splitL (splitL (splitL (splitL (splitR (splitL (splitL (splitR (splitR (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitR root)))))))))))))))))))) = true :=
  cover4_step cov230_t_RLLLRLLLRRLLRLLLLRLLL cov230_t_RLLLRLLLRRLLRLLLLRLLR
theorem cov230_t_RLLLRLLLRRLLRLLLLRLR : cover4 230 true 30 (splitR (splitL (splitR (splitL (splitL (splitL (splitL (splitR (splitL (splitL (splitR (splitR (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitR root)))))))))))))))))))) = true := by decide +kernel
theorem cov230_t_RLLLRLLLRRLLRLLLLRL : cover4 230 true 31 (splitL (splitR (splitL (splitL (splitL (splitL (splitR (splitL (splitL (splitR (splitR (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitR root))))))))))))))))))) = true :=
  cover4_step cov230_t_RLLLRLLLRRLLRLLLLRLL cov230_t_RLLLRLLLRRLLRLLLLRLR
theorem cov230_t_RLLLRLLLRRLLRLLLLRR : cover4 230 true 31 (splitR (splitR (splitL (splitL (splitL (splitL (splitR (splitL (splitL (splitR (splitR (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitR root))))))))))))))))))) = true := by decide +kernel
theorem cov230_t_RLLLRLLLRRLLRLLLLR : cover4 230 true 32 (splitR (splitL (splitL (splitL (splitL (splitR (splitL (splitL (splitR (splitR (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitR root)))))))))))))))))) = true :=
  cover4_step cov230_t_RLLLRLLLRRLLRLLLLRL cov230_t_RLLLRLLLRRLLRLLLLRR
theorem cov230_t_RLLLRLLLRRLLRLLLL : cover4 230 true 33 (splitL (splitL (splitL (splitL (splitR (splitL (splitL (splitR (splitR (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitR root))))))))))))))))) = true :=
  cover4_step cov230_t_RLLLRLLLRRLLRLLLLL cov230_t_RLLLRLLLRRLLRLLLLR
theorem cov230_t_RLLLRLLLRRLLRLLLRLLLL : cover4 230 true 29 (splitL (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitR (splitL (splitL (splitR (splitR (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitR root))))))))))))))))))))) = true := by decide +kernel
theorem cov230_t_RLLLRLLLRRLLRLLLRLLLR : cover4 230 true 29 (splitR (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitR (splitL (splitL (splitR (splitR (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitR root))))))))))))))))))))) = true := by decide +kernel
theorem cov230_t_RLLLRLLLRRLLRLLLRLLL : cover4 230 true 30 (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitR (splitL (splitL (splitR (splitR (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitR root)))))))))))))))))))) = true :=
  cover4_step cov230_t_RLLLRLLLRRLLRLLLRLLLL cov230_t_RLLLRLLLRRLLRLLLRLLLR
theorem cov230_t_RLLLRLLLRRLLRLLLRLLR : cover4 230 true 30 (splitR (splitL (splitL (splitR (splitL (splitL (splitL (splitR (splitL (splitL (splitR (splitR (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitR root)))))))))))))))))))) = true := by decide +kernel
theorem cov230_t_RLLLRLLLRRLLRLLLRLL : cover4 230 true 31 (splitL (splitL (splitR (splitL (splitL (splitL (splitR (splitL (splitL (splitR (splitR (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitR root))))))))))))))))))) = true :=
  cover4_step cov230_t_RLLLRLLLRRLLRLLLRLLL cov230_t_RLLLRLLLRRLLRLLLRLLR
theorem cov230_t_RLLLRLLLRRLLRLLLRLR : cover4 230 true 31 (splitR (splitL (splitR (splitL (splitL (splitL (splitR (splitL (splitL (splitR (splitR (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitR root))))))))))))))))))) = true := by decide +kernel
theorem cov230_t_RLLLRLLLRRLLRLLLRL : cover4 230 true 32 (splitL (splitR (splitL (splitL (splitL (splitR (splitL (splitL (splitR (splitR (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitR root)))))))))))))))))) = true :=
  cover4_step cov230_t_RLLLRLLLRRLLRLLLRLL cov230_t_RLLLRLLLRRLLRLLLRLR
theorem cov230_t_RLLLRLLLRRLLRLLLRRLLLL : cover4 230 true 28 (splitL (splitL (splitL (splitL (splitR (splitR (splitL (splitL (splitL (splitR (splitL (splitL (splitR (splitR (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitR root)))))))))))))))))))))) = true := by decide +kernel
theorem cov230_t_RLLLRLLLRRLLRLLLRRLLLR : cover4 230 true 28 (splitR (splitL (splitL (splitL (splitR (splitR (splitL (splitL (splitL (splitR (splitL (splitL (splitR (splitR (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitR root)))))))))))))))))))))) = true := by decide +kernel
theorem cov230_t_RLLLRLLLRRLLRLLLRRLLL : cover4 230 true 29 (splitL (splitL (splitL (splitR (splitR (splitL (splitL (splitL (splitR (splitL (splitL (splitR (splitR (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitR root))))))))))))))))))))) = true :=
  cover4_step cov230_t_RLLLRLLLRRLLRLLLRRLLLL cov230_t_RLLLRLLLRRLLRLLLRRLLLR
theorem cov230_t_RLLLRLLLRRLLRLLLRRLLRL : cover4 230 true 28 (splitL (splitR (splitL (splitL (splitR (splitR (splitL (splitL (splitL (splitR (splitL (splitL (splitR (splitR (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitR root)))))))))))))))))))))) = true := by decide +kernel
theorem cov230_t_RLLLRLLLRRLLRLLLRRLLRR : cover4 230 true 28 (splitR (splitR (splitL (splitL (splitR (splitR (splitL (splitL (splitL (splitR (splitL (splitL (splitR (splitR (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitR root)))))))))))))))))))))) = true := by decide +kernel
theorem cov230_t_RLLLRLLLRRLLRLLLRRLLR : cover4 230 true 29 (splitR (splitL (splitL (splitR (splitR (splitL (splitL (splitL (splitR (splitL (splitL (splitR (splitR (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitR root))))))))))))))))))))) = true :=
  cover4_step cov230_t_RLLLRLLLRRLLRLLLRRLLRL cov230_t_RLLLRLLLRRLLRLLLRRLLRR
theorem cov230_t_RLLLRLLLRRLLRLLLRRLL : cover4 230 true 30 (splitL (splitL (splitR (splitR (splitL (splitL (splitL (splitR (splitL (splitL (splitR (splitR (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitR root)))))))))))))))))))) = true :=
  cover4_step cov230_t_RLLLRLLLRRLLRLLLRRLLL cov230_t_RLLLRLLLRRLLRLLLRRLLR
theorem cov230_t_RLLLRLLLRRLLRLLLRRLR : cover4 230 true 30 (splitR (splitL (splitR (splitR (splitL (splitL (splitL (splitR (splitL (splitL (splitR (splitR (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitR root)))))))))))))))))))) = true := by decide +kernel
theorem cov230_t_RLLLRLLLRRLLRLLLRRL : cover4 230 true 31 (splitL (splitR (splitR (splitL (splitL (splitL (splitR (splitL (splitL (splitR (splitR (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitR root))))))))))))))))))) = true :=
  cover4_step cov230_t_RLLLRLLLRRLLRLLLRRLL cov230_t_RLLLRLLLRRLLRLLLRRLR
theorem cov230_t_RLLLRLLLRRLLRLLLRRR : cover4 230 true 31 (splitR (splitR (splitR (splitL (splitL (splitL (splitR (splitL (splitL (splitR (splitR (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitR root))))))))))))))))))) = true := by decide +kernel
theorem cov230_t_RLLLRLLLRRLLRLLLRR : cover4 230 true 32 (splitR (splitR (splitL (splitL (splitL (splitR (splitL (splitL (splitR (splitR (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitR root)))))))))))))))))) = true :=
  cover4_step cov230_t_RLLLRLLLRRLLRLLLRRL cov230_t_RLLLRLLLRRLLRLLLRRR
theorem cov230_t_RLLLRLLLRRLLRLLLR : cover4 230 true 33 (splitR (splitL (splitL (splitL (splitR (splitL (splitL (splitR (splitR (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitR root))))))))))))))))) = true :=
  cover4_step cov230_t_RLLLRLLLRRLLRLLLRL cov230_t_RLLLRLLLRRLLRLLLRR
theorem cov230_t_RLLLRLLLRRLLRLLL : cover4 230 true 34 (splitL (splitL (splitL (splitR (splitL (splitL (splitR (splitR (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitR root)))))))))))))))) = true :=
  cover4_step cov230_t_RLLLRLLLRRLLRLLLL cov230_t_RLLLRLLLRRLLRLLLR
theorem cov230_t_RLLLRLLLRRLLRLLR : cover4 230 true 34 (splitR (splitL (splitL (splitR (splitL (splitL (splitR (splitR (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitR root)))))))))))))))) = true := by decide +kernel
theorem cov230_t_RLLLRLLLRRLLRLL : cover4 230 true 35 (splitL (splitL (splitR (splitL (splitL (splitR (splitR (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitR root))))))))))))))) = true :=
  cover4_step cov230_t_RLLLRLLLRRLLRLLL cov230_t_RLLLRLLLRRLLRLLR
theorem cov230_t_RLLLRLLLRRLLRLRL : cover4 230 true 34 (splitL (splitR (splitL (splitR (splitL (splitL (splitR (splitR (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitR root)))))))))))))))) = true := by decide +kernel
theorem cov230_t_RLLLRLLLRRLLRLRR : cover4 230 true 34 (splitR (splitR (splitL (splitR (splitL (splitL (splitR (splitR (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitR root)))))))))))))))) = true := by decide +kernel
theorem cov230_t_RLLLRLLLRRLLRLR : cover4 230 true 35 (splitR (splitL (splitR (splitL (splitL (splitR (splitR (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitR root))))))))))))))) = true :=
  cover4_step cov230_t_RLLLRLLLRRLLRLRL cov230_t_RLLLRLLLRRLLRLRR
theorem cov230_t_RLLLRLLLRRLLRL : cover4 230 true 36 (splitL (splitR (splitL (splitL (splitR (splitR (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitR root)))))))))))))) = true :=
  cover4_step cov230_t_RLLLRLLLRRLLRLL cov230_t_RLLLRLLLRRLLRLR
theorem cov230_t_RLLLRLLLRRLLRRLLLLLLLL : cover4 230 true 28 (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitR (splitR (splitL (splitL (splitR (splitR (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitR root)))))))))))))))))))))) = true := by decide +kernel
theorem cov230_t_RLLLRLLLRRLLRRLLLLLLLR : cover4 230 true 28 (splitR (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitR (splitR (splitL (splitL (splitR (splitR (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitR root)))))))))))))))))))))) = true := by decide +kernel
theorem cov230_t_RLLLRLLLRRLLRRLLLLLLL : cover4 230 true 29 (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitR (splitR (splitL (splitL (splitR (splitR (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitR root))))))))))))))))))))) = true :=
  cover4_step cov230_t_RLLLRLLLRRLLRRLLLLLLLL cov230_t_RLLLRLLLRRLLRRLLLLLLLR
theorem cov230_t_RLLLRLLLRRLLRRLLLLLLRL : cover4 230 true 28 (splitL (splitR (splitL (splitL (splitL (splitL (splitL (splitL (splitR (splitR (splitL (splitL (splitR (splitR (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitR root)))))))))))))))))))))) = true := by decide +kernel
theorem cov230_t_RLLLRLLLRRLLRRLLLLLLRR : cover4 230 true 28 (splitR (splitR (splitL (splitL (splitL (splitL (splitL (splitL (splitR (splitR (splitL (splitL (splitR (splitR (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitR root)))))))))))))))))))))) = true := by decide +kernel
theorem cov230_t_RLLLRLLLRRLLRRLLLLLLR : cover4 230 true 29 (splitR (splitL (splitL (splitL (splitL (splitL (splitL (splitR (splitR (splitL (splitL (splitR (splitR (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitR root))))))))))))))))))))) = true :=
  cover4_step cov230_t_RLLLRLLLRRLLRRLLLLLLRL cov230_t_RLLLRLLLRRLLRRLLLLLLRR
theorem cov230_t_RLLLRLLLRRLLRRLLLLLL : cover4 230 true 30 (splitL (splitL (splitL (splitL (splitL (splitL (splitR (splitR (splitL (splitL (splitR (splitR (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitR root)))))))))))))))))))) = true :=
  cover4_step cov230_t_RLLLRLLLRRLLRRLLLLLLL cov230_t_RLLLRLLLRRLLRRLLLLLLR
theorem cov230_t_RLLLRLLLRRLLRRLLLLLR : cover4 230 true 30 (splitR (splitL (splitL (splitL (splitL (splitL (splitR (splitR (splitL (splitL (splitR (splitR (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitR root)))))))))))))))))))) = true := by decide +kernel
theorem cov230_t_RLLLRLLLRRLLRRLLLLL : cover4 230 true 31 (splitL (splitL (splitL (splitL (splitL (splitR (splitR (splitL (splitL (splitR (splitR (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitR root))))))))))))))))))) = true :=
  cover4_step cov230_t_RLLLRLLLRRLLRRLLLLLL cov230_t_RLLLRLLLRRLLRRLLLLLR
theorem cov230_t_RLLLRLLLRRLLRRLLLLR : cover4 230 true 31 (splitR (splitL (splitL (splitL (splitL (splitR (splitR (splitL (splitL (splitR (splitR (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitR root))))))))))))))))))) = true := by decide +kernel
theorem cov230_t_RLLLRLLLRRLLRRLLLL : cover4 230 true 32 (splitL (splitL (splitL (splitL (splitR (splitR (splitL (splitL (splitR (splitR (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitR root)))))))))))))))))) = true :=
  cover4_step cov230_t_RLLLRLLLRRLLRRLLLLL cov230_t_RLLLRLLLRRLLRRLLLLR
theorem cov230_t_RLLLRLLLRRLLRRLLLRLLL : cover4 230 true 29 (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitR (splitR (splitL (splitL (splitR (splitR (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitR root))))))))))))))))))))) = true := by decide +kernel
theorem cov230_t_RLLLRLLLRRLLRRLLLRLLR : cover4 230 true 29 (splitR (splitL (splitL (splitR (splitL (splitL (splitL (splitR (splitR (splitL (splitL (splitR (splitR (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitR root))))))))))))))))))))) = true := by decide +kernel
theorem cov230_t_RLLLRLLLRRLLRRLLLRLL : cover4 230 true 30 (splitL (splitL (splitR (splitL (splitL (splitL (splitR (splitR (splitL (splitL (splitR (splitR (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitR root)))))))))))))))))))) = true :=
  cover4_step cov230_t_RLLLRLLLRRLLRRLLLRLLL cov230_t_RLLLRLLLRRLLRRLLLRLLR
theorem cov230_t_RLLLRLLLRRLLRRLLLRLR : cover4 230 true 30 (splitR (splitL (splitR (splitL (splitL (splitL (splitR (splitR (splitL (splitL (splitR (splitR (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitR root)))))))))))))))))))) = true := by decide +kernel
theorem cov230_t_RLLLRLLLRRLLRRLLLRL : cover4 230 true 31 (splitL (splitR (splitL (splitL (splitL (splitR (splitR (splitL (splitL (splitR (splitR (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitR root))))))))))))))))))) = true :=
  cover4_step cov230_t_RLLLRLLLRRLLRRLLLRLL cov230_t_RLLLRLLLRRLLRRLLLRLR
theorem cov230_t_RLLLRLLLRRLLRRLLLRR : cover4 230 true 31 (splitR (splitR (splitL (splitL (splitL (splitR (splitR (splitL (splitL (splitR (splitR (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitR root))))))))))))))))))) = true := by decide +kernel
theorem cov230_t_RLLLRLLLRRLLRRLLLR : cover4 230 true 32 (splitR (splitL (splitL (splitL (splitR (splitR (splitL (splitL (splitR (splitR (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitR root)))))))))))))))))) = true :=
  cover4_step cov230_t_RLLLRLLLRRLLRRLLLRL cov230_t_RLLLRLLLRRLLRRLLLRR
theorem cov230_t_RLLLRLLLRRLLRRLLL : cover4 230 true 33 (splitL (splitL (splitL (splitR (splitR (splitL (splitL (splitR (splitR (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitR root))))))))))))))))) = true :=
  cover4_step cov230_t_RLLLRLLLRRLLRRLLLL cov230_t_RLLLRLLLRRLLRRLLLR
theorem cov230_t_RLLLRLLLRRLLRRLLRLLLLL : cover4 230 true 28 (splitL (splitL (splitL (splitL (splitL (splitR (splitL (splitL (splitR (splitR (splitL (splitL (splitR (splitR (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitR root)))))))))))))))))))))) = true := by decide +kernel
theorem cov230_t_RLLLRLLLRRLLRRLLRLLLLR : cover4 230 true 28 (splitR (splitL (splitL (splitL (splitL (splitR (splitL (splitL (splitR (splitR (splitL (splitL (splitR (splitR (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitR root)))))))))))))))))))))) = true := by decide +kernel
theorem cov230_t_RLLLRLLLRRLLRRLLRLLLL : cover4 230 true 29 (splitL (splitL (splitL (splitL (splitR (splitL (splitL (splitR (splitR (splitL (splitL (splitR (splitR (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitR root))))))))))))))))))))) = true :=
  cover4_step cov230_t_RLLLRLLLRRLLRRLLRLLLLL cov230_t_RLLLRLLLRRLLRRLLRLLLLR
theorem cov230_t_RLLLRLLLRRLLRRLLRLLLRLL : cover4 230 true 27 (splitL (splitL (splitR (splitL (splitL (splitL (splitR (splitL (splitL (splitR (splitR (splitL (splitL (splitR (splitR (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitR root))))))))))))))))))))))) = true := by decide +kernel
theorem cov230_t_RLLLRLLLRRLLRRLLRLLLRLR : cover4 230 true 27 (splitR (splitL (splitR (splitL (splitL (splitL (splitR (splitL (splitL (splitR (splitR (splitL (splitL (splitR (splitR (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitR root))))))))))))))))))))))) = true := by decide +kernel
theorem cov230_t_RLLLRLLLRRLLRRLLRLLLRL : cover4 230 true 28 (splitL (splitR (splitL (splitL (splitL (splitR (splitL (splitL (splitR (splitR (splitL (splitL (splitR (splitR (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitR root)))))))))))))))))))))) = true :=
  cover4_step cov230_t_RLLLRLLLRRLLRRLLRLLLRLL cov230_t_RLLLRLLLRRLLRRLLRLLLRLR
theorem cov230_t_RLLLRLLLRRLLRRLLRLLLRRL : cover4 230 true 27 (splitL (splitR (splitR (splitL (splitL (splitL (splitR (splitL (splitL (splitR (splitR (splitL (splitL (splitR (splitR (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitR root))))))))))))))))))))))) = true := by decide +kernel
theorem cov230_t_RLLLRLLLRRLLRRLLRLLLRRR : cover4 230 true 27 (splitR (splitR (splitR (splitL (splitL (splitL (splitR (splitL (splitL (splitR (splitR (splitL (splitL (splitR (splitR (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitR root))))))))))))))))))))))) = true := by decide +kernel
theorem cov230_t_RLLLRLLLRRLLRRLLRLLLRR : cover4 230 true 28 (splitR (splitR (splitL (splitL (splitL (splitR (splitL (splitL (splitR (splitR (splitL (splitL (splitR (splitR (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitR root)))))))))))))))))))))) = true :=
  cover4_step cov230_t_RLLLRLLLRRLLRRLLRLLLRRL cov230_t_RLLLRLLLRRLLRRLLRLLLRRR
theorem cov230_t_RLLLRLLLRRLLRRLLRLLLR : cover4 230 true 29 (splitR (splitL (splitL (splitL (splitR (splitL (splitL (splitR (splitR (splitL (splitL (splitR (splitR (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitR root))))))))))))))))))))) = true :=
  cover4_step cov230_t_RLLLRLLLRRLLRRLLRLLLRL cov230_t_RLLLRLLLRRLLRRLLRLLLRR
theorem cov230_t_RLLLRLLLRRLLRRLLRLLL : cover4 230 true 30 (splitL (splitL (splitL (splitR (splitL (splitL (splitR (splitR (splitL (splitL (splitR (splitR (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitR root)))))))))))))))))))) = true :=
  cover4_step cov230_t_RLLLRLLLRRLLRRLLRLLLL cov230_t_RLLLRLLLRRLLRRLLRLLLR
theorem cov230_t_RLLLRLLLRRLLRRLLRLLR : cover4 230 true 30 (splitR (splitL (splitL (splitR (splitL (splitL (splitR (splitR (splitL (splitL (splitR (splitR (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitR root)))))))))))))))))))) = true := by decide +kernel
theorem cov230_t_RLLLRLLLRRLLRRLLRLL : cover4 230 true 31 (splitL (splitL (splitR (splitL (splitL (splitR (splitR (splitL (splitL (splitR (splitR (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitR root))))))))))))))))))) = true :=
  cover4_step cov230_t_RLLLRLLLRRLLRRLLRLLL cov230_t_RLLLRLLLRRLLRRLLRLLR
theorem cov230_t_RLLLRLLLRRLLRRLLRLR : cover4 230 true 31 (splitR (splitL (splitR (splitL (splitL (splitR (splitR (splitL (splitL (splitR (splitR (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitR root))))))))))))))))))) = true := by decide +kernel
theorem cov230_t_RLLLRLLLRRLLRRLLRL : cover4 230 true 32 (splitL (splitR (splitL (splitL (splitR (splitR (splitL (splitL (splitR (splitR (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitR root)))))))))))))))))) = true :=
  cover4_step cov230_t_RLLLRLLLRRLLRRLLRLL cov230_t_RLLLRLLLRRLLRRLLRLR
theorem cov230_t_RLLLRLLLRRLLRRLLRRLLLL : cover4 230 true 28 (splitL (splitL (splitL (splitL (splitR (splitR (splitL (splitL (splitR (splitR (splitL (splitL (splitR (splitR (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitR root)))))))))))))))))))))) = true := by decide +kernel
theorem cov230_t_RLLLRLLLRRLLRRLLRRLLLR : cover4 230 true 28 (splitR (splitL (splitL (splitL (splitR (splitR (splitL (splitL (splitR (splitR (splitL (splitL (splitR (splitR (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitR root)))))))))))))))))))))) = true := by decide +kernel
theorem cov230_t_RLLLRLLLRRLLRRLLRRLLL : cover4 230 true 29 (splitL (splitL (splitL (splitR (splitR (splitL (splitL (splitR (splitR (splitL (splitL (splitR (splitR (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitR root))))))))))))))))))))) = true :=
  cover4_step cov230_t_RLLLRLLLRRLLRRLLRRLLLL cov230_t_RLLLRLLLRRLLRRLLRRLLLR
theorem cov230_t_RLLLRLLLRRLLRRLLRRLLRL : cover4 230 true 28 (splitL (splitR (splitL (splitL (splitR (splitR (splitL (splitL (splitR (splitR (splitL (splitL (splitR (splitR (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitR root)))))))))))))))))))))) = true := by decide +kernel
theorem cov230_t_RLLLRLLLRRLLRRLLRRLLRR : cover4 230 true 28 (splitR (splitR (splitL (splitL (splitR (splitR (splitL (splitL (splitR (splitR (splitL (splitL (splitR (splitR (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitR root)))))))))))))))))))))) = true := by decide +kernel
theorem cov230_t_RLLLRLLLRRLLRRLLRRLLR : cover4 230 true 29 (splitR (splitL (splitL (splitR (splitR (splitL (splitL (splitR (splitR (splitL (splitL (splitR (splitR (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitR root))))))))))))))))))))) = true :=
  cover4_step cov230_t_RLLLRLLLRRLLRRLLRRLLRL cov230_t_RLLLRLLLRRLLRRLLRRLLRR
theorem cov230_t_RLLLRLLLRRLLRRLLRRLL : cover4 230 true 30 (splitL (splitL (splitR (splitR (splitL (splitL (splitR (splitR (splitL (splitL (splitR (splitR (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitR root)))))))))))))))))))) = true :=
  cover4_step cov230_t_RLLLRLLLRRLLRRLLRRLLL cov230_t_RLLLRLLLRRLLRRLLRRLLR
theorem cov230_t_RLLLRLLLRRLLRRLLRRLR : cover4 230 true 30 (splitR (splitL (splitR (splitR (splitL (splitL (splitR (splitR (splitL (splitL (splitR (splitR (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitR root)))))))))))))))))))) = true := by decide +kernel
theorem cov230_t_RLLLRLLLRRLLRRLLRRL : cover4 230 true 31 (splitL (splitR (splitR (splitL (splitL (splitR (splitR (splitL (splitL (splitR (splitR (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitR root))))))))))))))))))) = true :=
  cover4_step cov230_t_RLLLRLLLRRLLRRLLRRLL cov230_t_RLLLRLLLRRLLRRLLRRLR
theorem cov230_t_RLLLRLLLRRLLRRLLRRR : cover4 230 true 31 (splitR (splitR (splitR (splitL (splitL (splitR (splitR (splitL (splitL (splitR (splitR (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitR root))))))))))))))))))) = true := by decide +kernel
theorem cov230_t_RLLLRLLLRRLLRRLLRR : cover4 230 true 32 (splitR (splitR (splitL (splitL (splitR (splitR (splitL (splitL (splitR (splitR (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitR root)))))))))))))))))) = true :=
  cover4_step cov230_t_RLLLRLLLRRLLRRLLRRL cov230_t_RLLLRLLLRRLLRRLLRRR
theorem cov230_t_RLLLRLLLRRLLRRLLR : cover4 230 true 33 (splitR (splitL (splitL (splitR (splitR (splitL (splitL (splitR (splitR (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitR root))))))))))))))))) = true :=
  cover4_step cov230_t_RLLLRLLLRRLLRRLLRL cov230_t_RLLLRLLLRRLLRRLLRR
theorem cov230_t_RLLLRLLLRRLLRRLL : cover4 230 true 34 (splitL (splitL (splitR (splitR (splitL (splitL (splitR (splitR (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitR root)))))))))))))))) = true :=
  cover4_step cov230_t_RLLLRLLLRRLLRRLLL cov230_t_RLLLRLLLRRLLRRLLR
theorem cov230_t_RLLLRLLLRRLLRRLR : cover4 230 true 34 (splitR (splitL (splitR (splitR (splitL (splitL (splitR (splitR (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitR root)))))))))))))))) = true := by decide +kernel
theorem cov230_t_RLLLRLLLRRLLRRL : cover4 230 true 35 (splitL (splitR (splitR (splitL (splitL (splitR (splitR (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitR root))))))))))))))) = true :=
  cover4_step cov230_t_RLLLRLLLRRLLRRLL cov230_t_RLLLRLLLRRLLRRLR
theorem cov230_t_RLLLRLLLRRLLRRRLL : cover4 230 true 33 (splitL (splitL (splitR (splitR (splitR (splitL (splitL (splitR (splitR (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitR root))))))))))))))))) = true := by decide +kernel
theorem cov230_t_RLLLRLLLRRLLRRRLR : cover4 230 true 33 (splitR (splitL (splitR (splitR (splitR (splitL (splitL (splitR (splitR (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitR root))))))))))))))))) = true := by decide +kernel
theorem cov230_t_RLLLRLLLRRLLRRRL : cover4 230 true 34 (splitL (splitR (splitR (splitR (splitL (splitL (splitR (splitR (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitR root)))))))))))))))) = true :=
  cover4_step cov230_t_RLLLRLLLRRLLRRRLL cov230_t_RLLLRLLLRRLLRRRLR
theorem cov230_t_RLLLRLLLRRLLRRRR : cover4 230 true 34 (splitR (splitR (splitR (splitR (splitL (splitL (splitR (splitR (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitR root)))))))))))))))) = true := by decide +kernel
theorem cov230_t_RLLLRLLLRRLLRRR : cover4 230 true 35 (splitR (splitR (splitR (splitL (splitL (splitR (splitR (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitR root))))))))))))))) = true :=
  cover4_step cov230_t_RLLLRLLLRRLLRRRL cov230_t_RLLLRLLLRRLLRRRR
theorem cov230_t_RLLLRLLLRRLLRR : cover4 230 true 36 (splitR (splitR (splitL (splitL (splitR (splitR (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitR root)))))))))))))) = true :=
  cover4_step cov230_t_RLLLRLLLRRLLRRL cov230_t_RLLLRLLLRRLLRRR
theorem cov230_t_RLLLRLLLRRLLR : cover4 230 true 37 (splitR (splitL (splitL (splitR (splitR (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitR root))))))))))))) = true :=
  cover4_step cov230_t_RLLLRLLLRRLLRL cov230_t_RLLLRLLLRRLLRR
theorem cov230_t_RLLLRLLLRRLL : cover4 230 true 38 (splitL (splitL (splitR (splitR (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitR root)))))))))))) = true :=
  cover4_step cov230_t_RLLLRLLLRRLLL cov230_t_RLLLRLLLRRLLR
theorem cov230_t_RLLLRLLLRRLRL : cover4 230 true 37 (splitL (splitR (splitL (splitR (splitR (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitR root))))))))))))) = true := by decide +kernel
theorem cov230_t_RLLLRLLLRRLRR : cover4 230 true 37 (splitR (splitR (splitL (splitR (splitR (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitR root))))))))))))) = true := by decide +kernel
theorem cov230_t_RLLLRLLLRRLR : cover4 230 true 38 (splitR (splitL (splitR (splitR (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitR root)))))))))))) = true :=
  cover4_step cov230_t_RLLLRLLLRRLRL cov230_t_RLLLRLLLRRLRR
theorem cov230_t_RLLLRLLLRRL : cover4 230 true 39 (splitL (splitR (splitR (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitR root))))))))))) = true :=
  cover4_step cov230_t_RLLLRLLLRRLL cov230_t_RLLLRLLLRRLR
theorem cov230_t_RLLLRLLLRRRLL : cover4 230 true 37 (splitL (splitL (splitR (splitR (splitR (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitR root))))))))))))) = true := by decide +kernel
theorem cov230_t_RLLLRLLLRRRLR : cover4 230 true 37 (splitR (splitL (splitR (splitR (splitR (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitR root))))))))))))) = true := by decide +kernel
theorem cov230_t_RLLLRLLLRRRL : cover4 230 true 38 (splitL (splitR (splitR (splitR (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitR root)))))))))))) = true :=
  cover4_step cov230_t_RLLLRLLLRRRLL cov230_t_RLLLRLLLRRRLR
theorem cov230_t_RLLLRLLLRRRR : cover4 230 true 38 (splitR (splitR (splitR (splitR (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitR root)))))))))))) = true := by decide +kernel
theorem cov230_t_RLLLRLLLRRR : cover4 230 true 39 (splitR (splitR (splitR (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitR root))))))))))) = true :=
  cover4_step cov230_t_RLLLRLLLRRRL cov230_t_RLLLRLLLRRRR
theorem cov230_t_RLLLRLLLRR : cover4 230 true 40 (splitR (splitR (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitR root)))))))))) = true :=
  cover4_step cov230_t_RLLLRLLLRRL cov230_t_RLLLRLLLRRR
theorem cov230_t_RLLLRLLLR : cover4 230 true 41 (splitR (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitR root))))))))) = true :=
  cover4_step cov230_t_RLLLRLLLRL cov230_t_RLLLRLLLRR
theorem cov230_t_RLLLRLLL : cover4 230 true 42 (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitR root)))))))) = true :=
  cover4_step cov230_t_RLLLRLLLL cov230_t_RLLLRLLLR
theorem cov230_t_RLLLRLLRL : cover4 230 true 41 (splitL (splitR (splitL (splitL (splitR (splitL (splitL (splitL (splitR root))))))))) = true := by decide +kernel
theorem cov230_t_RLLLRLLRR : cover4 230 true 41 (splitR (splitR (splitL (splitL (splitR (splitL (splitL (splitL (splitR root))))))))) = true := by decide +kernel
theorem cov230_t_RLLLRLLR : cover4 230 true 42 (splitR (splitL (splitL (splitR (splitL (splitL (splitL (splitR root)))))))) = true :=
  cover4_step cov230_t_RLLLRLLRL cov230_t_RLLLRLLRR
theorem cov230_t_RLLLRLL : cover4 230 true 43 (splitL (splitL (splitR (splitL (splitL (splitL (splitR root))))))) = true :=
  cover4_step cov230_t_RLLLRLLL cov230_t_RLLLRLLR
theorem cov230_t_RLLLRLRLL : cover4 230 true 41 (splitL (splitL (splitR (splitL (splitR (splitL (splitL (splitL (splitR root))))))))) = true := by decide +kernel
theorem cov230_t_RLLLRLRLR : cover4 230 true 41 (splitR (splitL (splitR (splitL (splitR (splitL (splitL (splitL (splitR root))))))))) = true := by decide +kernel
theorem cov230_t_RLLLRLRL : cover4 230 true 42 (splitL (splitR (splitL (splitR (splitL (splitL (splitL (splitR root)))))))) = true :=
  cover4_step cov230_t_RLLLRLRLL cov230_t_RLLLRLRLR
theorem cov230_t_RLLLRLRR : cover4 230 true 42 (splitR (splitR (splitL (splitR (splitL (splitL (splitL (splitR root)))))))) = true := by decide +kernel
theorem cov230_t_RLLLRLR : cover4 230 true 43 (splitR (splitL (splitR (splitL (splitL (splitL (splitR root))))))) = true :=
  cover4_step cov230_t_RLLLRLRL cov230_t_RLLLRLRR
theorem cov230_t_RLLLRL : cover4 230 true 44 (splitL (splitR (splitL (splitL (splitL (splitR root)))))) = true :=
  cover4_step cov230_t_RLLLRLL cov230_t_RLLLRLR
theorem cov230_t_RLLLRRLLLLLLLLLLLL : cover4 230 true 32 (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitR (splitR (splitL (splitL (splitL (splitR root)))))))))))))))))) = true := by decide +kernel
theorem cov230_t_RLLLRRLLLLLLLLLLLR : cover4 230 true 32 (splitR (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitR (splitR (splitL (splitL (splitL (splitR root)))))))))))))))))) = true := by decide +kernel
theorem cov230_t_RLLLRRLLLLLLLLLLL : cover4 230 true 33 (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitR (splitR (splitL (splitL (splitL (splitR root))))))))))))))))) = true :=
  cover4_step cov230_t_RLLLRRLLLLLLLLLLLL cov230_t_RLLLRRLLLLLLLLLLLR
theorem cov230_t_RLLLRRLLLLLLLLLLRL : cover4 230 true 32 (splitL (splitR (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitR (splitR (splitL (splitL (splitL (splitR root)))))))))))))))))) = true := by decide +kernel
theorem cov230_t_RLLLRRLLLLLLLLLLRR : cover4 230 true 32 (splitR (splitR (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitR (splitR (splitL (splitL (splitL (splitR root)))))))))))))))))) = true := by decide +kernel
theorem cov230_t_RLLLRRLLLLLLLLLLR : cover4 230 true 33 (splitR (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitR (splitR (splitL (splitL (splitL (splitR root))))))))))))))))) = true :=
  cover4_step cov230_t_RLLLRRLLLLLLLLLLRL cov230_t_RLLLRRLLLLLLLLLLRR
theorem cov230_t_RLLLRRLLLLLLLLLL : cover4 230 true 34 (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitR (splitR (splitL (splitL (splitL (splitR root)))))))))))))))) = true :=
  cover4_step cov230_t_RLLLRRLLLLLLLLLLL cov230_t_RLLLRRLLLLLLLLLLR
theorem cov230_t_RLLLRRLLLLLLLLLR : cover4 230 true 34 (splitR (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitR (splitR (splitL (splitL (splitL (splitR root)))))))))))))))) = true := by decide +kernel
theorem cov230_t_RLLLRRLLLLLLLLL : cover4 230 true 35 (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitR (splitR (splitL (splitL (splitL (splitR root))))))))))))))) = true :=
  cover4_step cov230_t_RLLLRRLLLLLLLLLL cov230_t_RLLLRRLLLLLLLLLR
theorem cov230_t_RLLLRRLLLLLLLLR : cover4 230 true 35 (splitR (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitR (splitR (splitL (splitL (splitL (splitR root))))))))))))))) = true := by decide +kernel
theorem cov230_t_RLLLRRLLLLLLLL : cover4 230 true 36 (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitR (splitR (splitL (splitL (splitL (splitR root)))))))))))))) = true :=
  cover4_step cov230_t_RLLLRRLLLLLLLLL cov230_t_RLLLRRLLLLLLLLR
theorem cov230_t_RLLLRRLLLLLLLRLL : cover4 230 true 34 (splitL (splitL (splitR (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitR (splitR (splitL (splitL (splitL (splitR root)))))))))))))))) = true := by decide +kernel
theorem cov230_t_RLLLRRLLLLLLLRLR : cover4 230 true 34 (splitR (splitL (splitR (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitR (splitR (splitL (splitL (splitL (splitR root)))))))))))))))) = true := by decide +kernel
theorem cov230_t_RLLLRRLLLLLLLRL : cover4 230 true 35 (splitL (splitR (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitR (splitR (splitL (splitL (splitL (splitR root))))))))))))))) = true :=
  cover4_step cov230_t_RLLLRRLLLLLLLRLL cov230_t_RLLLRRLLLLLLLRLR
theorem cov230_t_RLLLRRLLLLLLLRR : cover4 230 true 35 (splitR (splitR (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitR (splitR (splitL (splitL (splitL (splitR root))))))))))))))) = true := by decide +kernel
theorem cov230_t_RLLLRRLLLLLLLR : cover4 230 true 36 (splitR (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitR (splitR (splitL (splitL (splitL (splitR root)))))))))))))) = true :=
  cover4_step cov230_t_RLLLRRLLLLLLLRL cov230_t_RLLLRRLLLLLLLRR
theorem cov230_t_RLLLRRLLLLLLL : cover4 230 true 37 (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitR (splitR (splitL (splitL (splitL (splitR root))))))))))))) = true :=
  cover4_step cov230_t_RLLLRRLLLLLLLL cov230_t_RLLLRRLLLLLLLR
theorem cov230_t_RLLLRRLLLLLLRLLLLL : cover4 230 true 32 (splitL (splitL (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitL (splitL (splitL (splitR (splitR (splitL (splitL (splitL (splitR root)))))))))))))))))) = true := by decide +kernel
theorem cov230_t_RLLLRRLLLLLLRLLLLR : cover4 230 true 32 (splitR (splitL (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitL (splitL (splitL (splitR (splitR (splitL (splitL (splitL (splitR root)))))))))))))))))) = true := by decide +kernel
theorem cov230_t_RLLLRRLLLLLLRLLLL : cover4 230 true 33 (splitL (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitL (splitL (splitL (splitR (splitR (splitL (splitL (splitL (splitR root))))))))))))))))) = true :=
  cover4_step cov230_t_RLLLRRLLLLLLRLLLLL cov230_t_RLLLRRLLLLLLRLLLLR
theorem cov230_t_RLLLRRLLLLLLRLLLRL : cover4 230 true 32 (splitL (splitR (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitL (splitL (splitL (splitR (splitR (splitL (splitL (splitL (splitR root)))))))))))))))))) = true := by decide +kernel
theorem cov230_t_RLLLRRLLLLLLRLLLRR : cover4 230 true 32 (splitR (splitR (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitL (splitL (splitL (splitR (splitR (splitL (splitL (splitL (splitR root)))))))))))))))))) = true := by decide +kernel
theorem cov230_t_RLLLRRLLLLLLRLLLR : cover4 230 true 33 (splitR (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitL (splitL (splitL (splitR (splitR (splitL (splitL (splitL (splitR root))))))))))))))))) = true :=
  cover4_step cov230_t_RLLLRRLLLLLLRLLLRL cov230_t_RLLLRRLLLLLLRLLLRR
theorem cov230_t_RLLLRRLLLLLLRLLL : cover4 230 true 34 (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitL (splitL (splitL (splitR (splitR (splitL (splitL (splitL (splitR root)))))))))))))))) = true :=
  cover4_step cov230_t_RLLLRRLLLLLLRLLLL cov230_t_RLLLRRLLLLLLRLLLR
theorem cov230_t_RLLLRRLLLLLLRLLR : cover4 230 true 34 (splitR (splitL (splitL (splitR (splitL (splitL (splitL (splitL (splitL (splitL (splitR (splitR (splitL (splitL (splitL (splitR root)))))))))))))))) = true := by decide +kernel
theorem cov230_t_RLLLRRLLLLLLRLL : cover4 230 true 35 (splitL (splitL (splitR (splitL (splitL (splitL (splitL (splitL (splitL (splitR (splitR (splitL (splitL (splitL (splitR root))))))))))))))) = true :=
  cover4_step cov230_t_RLLLRRLLLLLLRLLL cov230_t_RLLLRRLLLLLLRLLR
theorem cov230_t_RLLLRRLLLLLLRLR : cover4 230 true 35 (splitR (splitL (splitR (splitL (splitL (splitL (splitL (splitL (splitL (splitR (splitR (splitL (splitL (splitL (splitR root))))))))))))))) = true := by decide +kernel
theorem cov230_t_RLLLRRLLLLLLRL : cover4 230 true 36 (splitL (splitR (splitL (splitL (splitL (splitL (splitL (splitL (splitR (splitR (splitL (splitL (splitL (splitR root)))))))))))))) = true :=
  cover4_step cov230_t_RLLLRRLLLLLLRLL cov230_t_RLLLRRLLLLLLRLR
theorem cov230_t_RLLLRRLLLLLLRRLL : cover4 230 true 34 (splitL (splitL (splitR (splitR (splitL (splitL (splitL (splitL (splitL (splitL (splitR (splitR (splitL (splitL (splitL (splitR root)))))))))))))))) = true := by decide +kernel
theorem cov230_t_RLLLRRLLLLLLRRLR : cover4 230 true 34 (splitR (splitL (splitR (splitR (splitL (splitL (splitL (splitL (splitL (splitL (splitR (splitR (splitL (splitL (splitL (splitR root)))))))))))))))) = true := by decide +kernel
theorem cov230_t_RLLLRRLLLLLLRRL : cover4 230 true 35 (splitL (splitR (splitR (splitL (splitL (splitL (splitL (splitL (splitL (splitR (splitR (splitL (splitL (splitL (splitR root))))))))))))))) = true :=
  cover4_step cov230_t_RLLLRRLLLLLLRRLL cov230_t_RLLLRRLLLLLLRRLR
theorem cov230_t_RLLLRRLLLLLLRRR : cover4 230 true 35 (splitR (splitR (splitR (splitL (splitL (splitL (splitL (splitL (splitL (splitR (splitR (splitL (splitL (splitL (splitR root))))))))))))))) = true := by decide +kernel
theorem cov230_t_RLLLRRLLLLLLRR : cover4 230 true 36 (splitR (splitR (splitL (splitL (splitL (splitL (splitL (splitL (splitR (splitR (splitL (splitL (splitL (splitR root)))))))))))))) = true :=
  cover4_step cov230_t_RLLLRRLLLLLLRRL cov230_t_RLLLRRLLLLLLRRR
theorem cov230_t_RLLLRRLLLLLLR : cover4 230 true 37 (splitR (splitL (splitL (splitL (splitL (splitL (splitL (splitR (splitR (splitL (splitL (splitL (splitR root))))))))))))) = true :=
  cover4_step cov230_t_RLLLRRLLLLLLRL cov230_t_RLLLRRLLLLLLRR
theorem cov230_t_RLLLRRLLLLLL : cover4 230 true 38 (splitL (splitL (splitL (splitL (splitL (splitL (splitR (splitR (splitL (splitL (splitL (splitR root)))))))))))) = true :=
  cover4_step cov230_t_RLLLRRLLLLLLL cov230_t_RLLLRRLLLLLLR
theorem cov230_t_RLLLRRLLLLLR : cover4 230 true 38 (splitR (splitL (splitL (splitL (splitL (splitL (splitR (splitR (splitL (splitL (splitL (splitR root)))))))))))) = true := by decide +kernel
theorem cov230_t_RLLLRRLLLLL : cover4 230 true 39 (splitL (splitL (splitL (splitL (splitL (splitR (splitR (splitL (splitL (splitL (splitR root))))))))))) = true :=
  cover4_step cov230_t_RLLLRRLLLLLL cov230_t_RLLLRRLLLLLR
theorem cov230_t_RLLLRRLLLLRL : cover4 230 true 38 (splitL (splitR (splitL (splitL (splitL (splitL (splitR (splitR (splitL (splitL (splitL (splitR root)))))))))))) = true := by decide +kernel
theorem cov230_t_RLLLRRLLLLRR : cover4 230 true 38 (splitR (splitR (splitL (splitL (splitL (splitL (splitR (splitR (splitL (splitL (splitL (splitR root)))))))))))) = true := by decide +kernel
theorem cov230_t_RLLLRRLLLLR : cover4 230 true 39 (splitR (splitL (splitL (splitL (splitL (splitR (splitR (splitL (splitL (splitL (splitR root))))))))))) = true :=
  cover4_step cov230_t_RLLLRRLLLLRL cov230_t_RLLLRRLLLLRR
theorem cov230_t_RLLLRRLLLL : cover4 230 true 40 (splitL (splitL (splitL (splitL (splitR (splitR (splitL (splitL (splitL (splitR root)))))))))) = true :=
  cover4_step cov230_t_RLLLRRLLLLL cov230_t_RLLLRRLLLLR
theorem cov230_t_RLLLRRLLLRLLL : cover4 230 true 37 (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitR (splitR (splitL (splitL (splitL (splitR root))))))))))))) = true := by decide +kernel
theorem cov230_t_RLLLRRLLLRLLR : cover4 230 true 37 (splitR (splitL (splitL (splitR (splitL (splitL (splitL (splitR (splitR (splitL (splitL (splitL (splitR root))))))))))))) = true := by decide +kernel
theorem cov230_t_RLLLRRLLLRLL : cover4 230 true 38 (splitL (splitL (splitR (splitL (splitL (splitL (splitR (splitR (splitL (splitL (splitL (splitR root)))))))))))) = true :=
  cover4_step cov230_t_RLLLRRLLLRLLL cov230_t_RLLLRRLLLRLLR
theorem cov230_t_RLLLRRLLLRLR : cover4 230 true 38 (splitR (splitL (splitR (splitL (splitL (splitL (splitR (splitR (splitL (splitL (splitL (splitR root)))))))))))) = true := by decide +kernel
theorem cov230_t_RLLLRRLLLRL : cover4 230 true 39 (splitL (splitR (splitL (splitL (splitL (splitR (splitR (splitL (splitL (splitL (splitR root))))))))))) = true :=
  cover4_step cov230_t_RLLLRRLLLRLL cov230_t_RLLLRRLLLRLR
theorem cov230_t_RLLLRRLLLRR : cover4 230 true 39 (splitR (splitR (splitL (splitL (splitL (splitR (splitR (splitL (splitL (splitL (splitR root))))))))))) = true := by decide +kernel
theorem cov230_t_RLLLRRLLLR : cover4 230 true 40 (splitR (splitL (splitL (splitL (splitR (splitR (splitL (splitL (splitL (splitR root)))))))))) = true :=
  cover4_step cov230_t_RLLLRRLLLRL cov230_t_RLLLRRLLLRR
theorem cov230_t_RLLLRRLLL : cover4 230 true 41 (splitL (splitL (splitL (splitR (splitR (splitL (splitL (splitL (splitR root))))))))) = true :=
  cover4_step cov230_t_RLLLRRLLLL cov230_t_RLLLRRLLLR
theorem cov230_t_RLLLRRLLRLLLLLLLLLL : cover4 230 true 31 (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitR (splitL (splitL (splitR (splitR (splitL (splitL (splitL (splitR root))))))))))))))))))) = true := by decide +kernel
theorem cov230_t_RLLLRRLLRLLLLLLLLLR : cover4 230 true 31 (splitR (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitR (splitL (splitL (splitR (splitR (splitL (splitL (splitL (splitR root))))))))))))))))))) = true := by decide +kernel
theorem cov230_t_RLLLRRLLRLLLLLLLLL : cover4 230 true 32 (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitR (splitL (splitL (splitR (splitR (splitL (splitL (splitL (splitR root)))))))))))))))))) = true :=
  cover4_step cov230_t_RLLLRRLLRLLLLLLLLLL cov230_t_RLLLRRLLRLLLLLLLLLR
theorem cov230_t_RLLLRRLLRLLLLLLLLR : cover4 230 true 32 (splitR (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitR (splitL (splitL (splitR (splitR (splitL (splitL (splitL (splitR root)))))))))))))))))) = true := by decide +kernel
theorem cov230_t_RLLLRRLLRLLLLLLLL : cover4 230 true 33 (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitR (splitL (splitL (splitR (splitR (splitL (splitL (splitL (splitR root))))))))))))))))) = true :=
  cover4_step cov230_t_RLLLRRLLRLLLLLLLLL cov230_t_RLLLRRLLRLLLLLLLLR
theorem cov230_t_RLLLRRLLRLLLLLLLRLLL : cover4 230 true 30 (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitR (splitL (splitL (splitR (splitR (splitL (splitL (splitL (splitR root)))))))))))))))))))) = true := by decide +kernel
theorem cov230_t_RLLLRRLLRLLLLLLLRLLR : cover4 230 true 30 (splitR (splitL (splitL (splitR (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitR (splitL (splitL (splitR (splitR (splitL (splitL (splitL (splitR root)))))))))))))))))))) = true := by decide +kernel
theorem cov230_t_RLLLRRLLRLLLLLLLRLL : cover4 230 true 31 (splitL (splitL (splitR (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitR (splitL (splitL (splitR (splitR (splitL (splitL (splitL (splitR root))))))))))))))))))) = true :=
  cover4_step cov230_t_RLLLRRLLRLLLLLLLRLLL cov230_t_RLLLRRLLRLLLLLLLRLLR
theorem cov230_t_RLLLRRLLRLLLLLLLRLR : cover4 230 true 31 (splitR (splitL (splitR (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitR (splitL (splitL (splitR (splitR (splitL (splitL (splitL (splitR root))))))))))))))))))) = true := by decide +kernel
theorem cov230_t_RLLLRRLLRLLLLLLLRL : cover4 230 true 32 (splitL (splitR (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitR (splitL (splitL (splitR (splitR (splitL (splitL (splitL (splitR root)))))))))))))))))) = true :=
  cover4_step cov230_t_RLLLRRLLRLLLLLLLRLL cov230_t_RLLLRRLLRLLLLLLLRLR
theorem cov230_t_RLLLRRLLRLLLLLLLRR : cover4 230 true 32 (splitR (splitR (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitR (splitL (splitL (splitR (splitR (splitL (splitL (splitL (splitR root)))))))))))))))))) = true := by decide +kernel
theorem cov230_t_RLLLRRLLRLLLLLLLR : cover4 230 true 33 (splitR (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitR (splitL (splitL (splitR (splitR (splitL (splitL (splitL (splitR root))))))))))))))))) = true :=
  cover4_step cov230_t_RLLLRRLLRLLLLLLLRL cov230_t_RLLLRRLLRLLLLLLLRR
theorem cov230_t_RLLLRRLLRLLLLLLL : cover4 230 true 34 (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitR (splitL (splitL (splitR (splitR (splitL (splitL (splitL (splitR root)))))))))))))))) = true :=
  cover4_step cov230_t_RLLLRRLLRLLLLLLLL cov230_t_RLLLRRLLRLLLLLLLR
theorem cov230_t_RLLLRRLLRLLLLLLR : cover4 230 true 34 (splitR (splitL (splitL (splitL (splitL (splitL (splitL (splitR (splitL (splitL (splitR (splitR (splitL (splitL (splitL (splitR root)))))))))))))))) = true := by decide +kernel
theorem cov230_t_RLLLRRLLRLLLLLL : cover4 230 true 35 (splitL (splitL (splitL (splitL (splitL (splitL (splitR (splitL (splitL (splitR (splitR (splitL (splitL (splitL (splitR root))))))))))))))) = true :=
  cover4_step cov230_t_RLLLRRLLRLLLLLLL cov230_t_RLLLRRLLRLLLLLLR
theorem cov230_t_RLLLRRLLRLLLLLR : cover4 230 true 35 (splitR (splitL (splitL (splitL (splitL (splitL (splitR (splitL (splitL (splitR (splitR (splitL (splitL (splitL (splitR root))))))))))))))) = true := by decide +kernel
theorem cov230_t_RLLLRRLLRLLLLL : cover4 230 true 36 (splitL (splitL (splitL (splitL (splitL (splitR (splitL (splitL (splitR (splitR (splitL (splitL (splitL (splitR root)))))))))))))) = true :=
  cover4_step cov230_t_RLLLRRLLRLLLLLL cov230_t_RLLLRRLLRLLLLLR
theorem cov230_t_RLLLRRLLRLLLLRLLL : cover4 230 true 33 (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitL (splitR (splitL (splitL (splitR (splitR (splitL (splitL (splitL (splitR root))))))))))))))))) = true := by decide +kernel
theorem cov230_t_RLLLRRLLRLLLLRLLR : cover4 230 true 33 (splitR (splitL (splitL (splitR (splitL (splitL (splitL (splitL (splitR (splitL (splitL (splitR (splitR (splitL (splitL (splitL (splitR root))))))))))))))))) = true := by decide +kernel
theorem cov230_t_RLLLRRLLRLLLLRLL : cover4 230 true 34 (splitL (splitL (splitR (splitL (splitL (splitL (splitL (splitR (splitL (splitL (splitR (splitR (splitL (splitL (splitL (splitR root)))))))))))))))) = true :=
  cover4_step cov230_t_RLLLRRLLRLLLLRLLL cov230_t_RLLLRRLLRLLLLRLLR
theorem cov230_t_RLLLRRLLRLLLLRLR : cover4 230 true 34 (splitR (splitL (splitR (splitL (splitL (splitL (splitL (splitR (splitL (splitL (splitR (splitR (splitL (splitL (splitL (splitR root)))))))))))))))) = true := by decide +kernel
theorem cov230_t_RLLLRRLLRLLLLRL : cover4 230 true 35 (splitL (splitR (splitL (splitL (splitL (splitL (splitR (splitL (splitL (splitR (splitR (splitL (splitL (splitL (splitR root))))))))))))))) = true :=
  cover4_step cov230_t_RLLLRRLLRLLLLRLL cov230_t_RLLLRRLLRLLLLRLR
theorem cov230_t_RLLLRRLLRLLLLRR : cover4 230 true 35 (splitR (splitR (splitL (splitL (splitL (splitL (splitR (splitL (splitL (splitR (splitR (splitL (splitL (splitL (splitR root))))))))))))))) = true := by decide +kernel
theorem cov230_t_RLLLRRLLRLLLLR : cover4 230 true 36 (splitR (splitL (splitL (splitL (splitL (splitR (splitL (splitL (splitR (splitR (splitL (splitL (splitL (splitR root)))))))))))))) = true :=
  cover4_step cov230_t_RLLLRRLLRLLLLRL cov230_t_RLLLRRLLRLLLLRR
theorem cov230_t_RLLLRRLLRLLLL : cover4 230 true 37 (splitL (splitL (splitL (splitL (splitR (splitL (splitL (splitR (splitR (splitL (splitL (splitL (splitR root))))))))))))) = true :=
  cover4_step cov230_t_RLLLRRLLRLLLLL cov230_t_RLLLRRLLRLLLLR
theorem cov230_t_RLLLRRLLRLLLRLLLLLLLL : cover4 230 true 29 (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitR (splitL (splitL (splitR (splitR (splitL (splitL (splitL (splitR root))))))))))))))))))))) = true := by decide +kernel
theorem cov230_t_RLLLRRLLRLLLRLLLLLLLR : cover4 230 true 29 (splitR (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitR (splitL (splitL (splitR (splitR (splitL (splitL (splitL (splitR root))))))))))))))))))))) = true := by decide +kernel
theorem cov230_t_RLLLRRLLRLLLRLLLLLLL : cover4 230 true 30 (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitR (splitL (splitL (splitR (splitR (splitL (splitL (splitL (splitR root)))))))))))))))))))) = true :=
  cover4_step cov230_t_RLLLRRLLRLLLRLLLLLLLL cov230_t_RLLLRRLLRLLLRLLLLLLLR
theorem cov230_t_RLLLRRLLRLLLRLLLLLLR : cover4 230 true 30 (splitR (splitL (splitL (splitL (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitR (splitL (splitL (splitR (splitR (splitL (splitL (splitL (splitR root)))))))))))))))))))) = true := by decide +kernel
theorem cov230_t_RLLLRRLLRLLLRLLLLLL : cover4 230 true 31 (splitL (splitL (splitL (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitR (splitL (splitL (splitR (splitR (splitL (splitL (splitL (splitR root))))))))))))))))))) = true :=
  cover4_step cov230_t_RLLLRRLLRLLLRLLLLLLL cov230_t_RLLLRRLLRLLLRLLLLLLR
theorem cov230_t_RLLLRRLLRLLLRLLLLLR : cover4 230 true 31 (splitR (splitL (splitL (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitR (splitL (splitL (splitR (splitR (splitL (splitL (splitL (splitR root))))))))))))))))))) = true := by decide +kernel
theorem cov230_t_RLLLRRLLRLLLRLLLLL : cover4 230 true 32 (splitL (splitL (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitR (splitL (splitL (splitR (splitR (splitL (splitL (splitL (splitR root)))))))))))))))))) = true :=
  cover4_step cov230_t_RLLLRRLLRLLLRLLLLLL cov230_t_RLLLRRLLRLLLRLLLLLR
theorem cov230_t_RLLLRRLLRLLLRLLLLR : cover4 230 true 32 (splitR (splitL (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitR (splitL (splitL (splitR (splitR (splitL (splitL (splitL (splitR root)))))))))))))))))) = true := by decide +kernel
theorem cov230_t_RLLLRRLLRLLLRLLLL : cover4 230 true 33 (splitL (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitR (splitL (splitL (splitR (splitR (splitL (splitL (splitL (splitR root))))))))))))))))) = true :=
  cover4_step cov230_t_RLLLRRLLRLLLRLLLLL cov230_t_RLLLRRLLRLLLRLLLLR
theorem cov230_t_RLLLRRLLRLLLRLLLRLLLL : cover4 230 true 29 (splitL (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitR (splitL (splitL (splitR (splitR (splitL (splitL (splitL (splitR root))))))))))))))))))))) = true := by decide +kernel
theorem cov230_t_RLLLRRLLRLLLRLLLRLLLR : cover4 230 true 29 (splitR (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitR (splitL (splitL (splitR (splitR (splitL (splitL (splitL (splitR root))))))))))))))))))))) = true := by decide +kernel
theorem cov230_t_RLLLRRLLRLLLRLLLRLLL : cover4 230 true 30 (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitR (splitL (splitL (splitR (splitR (splitL (splitL (splitL (splitR root)))))))))))))))))))) = true :=
  cover4_step cov230_t_RLLLRRLLRLLLRLLLRLLLL cov230_t_RLLLRRLLRLLLRLLLRLLLR
theorem cov230_t_RLLLRRLLRLLLRLLLRLLR : cover4 230 true 30 (splitR (splitL (splitL (splitR (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitR (splitL (splitL (splitR (splitR (splitL (splitL (splitL (splitR root)))))))))))))))))))) = true := by decide +kernel
theorem cov230_t_RLLLRRLLRLLLRLLLRLL : cover4 230 true 31 (splitL (splitL (splitR (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitR (splitL (splitL (splitR (splitR (splitL (splitL (splitL (splitR root))))))))))))))))))) = true :=
  cover4_step cov230_t_RLLLRRLLRLLLRLLLRLLL cov230_t_RLLLRRLLRLLLRLLLRLLR
theorem cov230_t_RLLLRRLLRLLLRLLLRLR : cover4 230 true 31 (splitR (splitL (splitR (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitR (splitL (splitL (splitR (splitR (splitL (splitL (splitL (splitR root))))))))))))))))))) = true := by decide +kernel
theorem cov230_t_RLLLRRLLRLLLRLLLRL : cover4 230 true 32 (splitL (splitR (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitR (splitL (splitL (splitR (splitR (splitL (splitL (splitL (splitR root)))))))))))))))))) = true :=
  cover4_step cov230_t_RLLLRRLLRLLLRLLLRLL cov230_t_RLLLRRLLRLLLRLLLRLR
theorem cov230_t_RLLLRRLLRLLLRLLLRRL : cover4 230 true 31 (splitL (splitR (splitR (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitR (splitL (splitL (splitR (splitR (splitL (splitL (splitL (splitR root))))))))))))))))))) = true := by decide +kernel
theorem cov230_t_RLLLRRLLRLLLRLLLRRR : cover4 230 true 31 (splitR (splitR (splitR (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitR (splitL (splitL (splitR (splitR (splitL (splitL (splitL (splitR root))))))))))))))))))) = true := by decide +kernel
theorem cov230_t_RLLLRRLLRLLLRLLLRR : cover4 230 true 32 (splitR (splitR (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitR (splitL (splitL (splitR (splitR (splitL (splitL (splitL (splitR root)))))))))))))))))) = true :=
  cover4_step cov230_t_RLLLRRLLRLLLRLLLRRL cov230_t_RLLLRRLLRLLLRLLLRRR
theorem cov230_t_RLLLRRLLRLLLRLLLR : cover4 230 true 33 (splitR (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitR (splitL (splitL (splitR (splitR (splitL (splitL (splitL (splitR root))))))))))))))))) = true :=
  cover4_step cov230_t_RLLLRRLLRLLLRLLLRL cov230_t_RLLLRRLLRLLLRLLLRR
theorem cov230_t_RLLLRRLLRLLLRLLL : cover4 230 true 34 (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitR (splitL (splitL (splitR (splitR (splitL (splitL (splitL (splitR root)))))))))))))))) = true :=
  cover4_step cov230_t_RLLLRRLLRLLLRLLLL cov230_t_RLLLRRLLRLLLRLLLR
theorem cov230_t_RLLLRRLLRLLLRLLR : cover4 230 true 34 (splitR (splitL (splitL (splitR (splitL (splitL (splitL (splitR (splitL (splitL (splitR (splitR (splitL (splitL (splitL (splitR root)))))))))))))))) = true := by decide +kernel
theorem cov230_t_RLLLRRLLRLLLRLL : cover4 230 true 35 (splitL (splitL (splitR (splitL (splitL (splitL (splitR (splitL (splitL (splitR (splitR (splitL (splitL (splitL (splitR root))))))))))))))) = true :=
  cover4_step cov230_t_RLLLRRLLRLLLRLLL cov230_t_RLLLRRLLRLLLRLLR
theorem cov230_t_RLLLRRLLRLLLRLR : cover4 230 true 35 (splitR (splitL (splitR (splitL (splitL (splitL (splitR (splitL (splitL (splitR (splitR (splitL (splitL (splitL (splitR root))))))))))))))) = true := by decide +kernel
theorem cov230_t_RLLLRRLLRLLLRL : cover4 230 true 36 (splitL (splitR (splitL (splitL (splitL (splitR (splitL (splitL (splitR (splitR (splitL (splitL (splitL (splitR root)))))))))))))) = true :=
  cover4_step cov230_t_RLLLRRLLRLLLRLL cov230_t_RLLLRRLLRLLLRLR
theorem cov230_t_RLLLRRLLRLLLRRLLL : cover4 230 true 33 (splitL (splitL (splitL (splitR (splitR (splitL (splitL (splitL (splitR (splitL (splitL (splitR (splitR (splitL (splitL (splitL (splitR root))))))))))))))))) = true := by decide +kernel
theorem cov230_t_RLLLRRLLRLLLRRLLR : cover4 230 true 33 (splitR (splitL (splitL (splitR (splitR (splitL (splitL (splitL (splitR (splitL (splitL (splitR (splitR (splitL (splitL (splitL (splitR root))))))))))))))))) = true := by decide +kernel
theorem cov230_t_RLLLRRLLRLLLRRLL : cover4 230 true 34 (splitL (splitL (splitR (splitR (splitL (splitL (splitL (splitR (splitL (splitL (splitR (splitR (splitL (splitL (splitL (splitR root)))))))))))))))) = true :=
  cover4_step cov230_t_RLLLRRLLRLLLRRLLL cov230_t_RLLLRRLLRLLLRRLLR
theorem cov230_t_RLLLRRLLRLLLRRLR : cover4 230 true 34 (splitR (splitL (splitR (splitR (splitL (splitL (splitL (splitR (splitL (splitL (splitR (splitR (splitL (splitL (splitL (splitR root)))))))))))))))) = true := by decide +kernel
theorem cov230_t_RLLLRRLLRLLLRRL : cover4 230 true 35 (splitL (splitR (splitR (splitL (splitL (splitL (splitR (splitL (splitL (splitR (splitR (splitL (splitL (splitL (splitR root))))))))))))))) = true :=
  cover4_step cov230_t_RLLLRRLLRLLLRRLL cov230_t_RLLLRRLLRLLLRRLR
theorem cov230_t_RLLLRRLLRLLLRRR : cover4 230 true 35 (splitR (splitR (splitR (splitL (splitL (splitL (splitR (splitL (splitL (splitR (splitR (splitL (splitL (splitL (splitR root))))))))))))))) = true := by decide +kernel
theorem cov230_t_RLLLRRLLRLLLRR : cover4 230 true 36 (splitR (splitR (splitL (splitL (splitL (splitR (splitL (splitL (splitR (splitR (splitL (splitL (splitL (splitR root)))))))))))))) = true :=
  cover4_step cov230_t_RLLLRRLLRLLLRRL cov230_t_RLLLRRLLRLLLRRR
theorem cov230_t_RLLLRRLLRLLLR : cover4 230 true 37 (splitR (splitL (splitL (splitL (splitR (splitL (splitL (splitR (splitR (splitL (splitL (splitL (splitR root))))))))))))) = true :=
  cover4_step cov230_t_RLLLRRLLRLLLRL cov230_t_RLLLRRLLRLLLRR
theorem cov230_t_RLLLRRLLRLLL : cover4 230 true 38 (splitL (splitL (splitL (splitR (splitL (splitL (splitR (splitR (splitL (splitL (splitL (splitR root)))))))))))) = true :=
  cover4_step cov230_t_RLLLRRLLRLLLL cov230_t_RLLLRRLLRLLLR
theorem cov230_t_RLLLRRLLRLLR : cover4 230 true 38 (splitR (splitL (splitL (splitR (splitL (splitL (splitR (splitR (splitL (splitL (splitL (splitR root)))))))))))) = true := by decide +kernel
theorem cov230_t_RLLLRRLLRLL : cover4 230 true 39 (splitL (splitL (splitR (splitL (splitL (splitR (splitR (splitL (splitL (splitL (splitR root))))))))))) = true :=
  cover4_step cov230_t_RLLLRRLLRLLL cov230_t_RLLLRRLLRLLR
theorem cov230_t_RLLLRRLLRLRLL : cover4 230 true 37 (splitL (splitL (splitR (splitL (splitR (splitL (splitL (splitR (splitR (splitL (splitL (splitL (splitR root))))))))))))) = true := by decide +kernel
theorem cov230_t_RLLLRRLLRLRLR : cover4 230 true 37 (splitR (splitL (splitR (splitL (splitR (splitL (splitL (splitR (splitR (splitL (splitL (splitL (splitR root))))))))))))) = true := by decide +kernel
theorem cov230_t_RLLLRRLLRLRL : cover4 230 true 38 (splitL (splitR (splitL (splitR (splitL (splitL (splitR (splitR (splitL (splitL (splitL (splitR root)))))))))))) = true :=
  cover4_step cov230_t_RLLLRRLLRLRLL cov230_t_RLLLRRLLRLRLR
theorem cov230_t_RLLLRRLLRLRR : cover4 230 true 38 (splitR (splitR (splitL (splitR (splitL (splitL (splitR (splitR (splitL (splitL (splitL (splitR root)))))))))))) = true := by decide +kernel
theorem cov230_t_RLLLRRLLRLR : cover4 230 true 39 (splitR (splitL (splitR (splitL (splitL (splitR (splitR (splitL (splitL (splitL (splitR root))))))))))) = true :=
  cover4_step cov230_t_RLLLRRLLRLRL cov230_t_RLLLRRLLRLRR
theorem cov230_t_RLLLRRLLRL : cover4 230 true 40 (splitL (splitR (splitL (splitL (splitR (splitR (splitL (splitL (splitL (splitR root)))))))))) = true :=
  cover4_step cov230_t_RLLLRRLLRLL cov230_t_RLLLRRLLRLR
theorem cov230_t_RLLLRRLLRRLLL : cover4 230 true 37 (splitL (splitL (splitL (splitR (splitR (splitL (splitL (splitR (splitR (splitL (splitL (splitL (splitR root))))))))))))) = true := by decide +kernel
theorem cov230_t_RLLLRRLLRRLLR : cover4 230 true 37 (splitR (splitL (splitL (splitR (splitR (splitL (splitL (splitR (splitR (splitL (splitL (splitL (splitR root))))))))))))) = true := by decide +kernel
theorem cov230_t_RLLLRRLLRRLL : cover4 230 true 38 (splitL (splitL (splitR (splitR (splitL (splitL (splitR (splitR (splitL (splitL (splitL (splitR root)))))))))))) = true :=
  cover4_step cov230_t_RLLLRRLLRRLLL cov230_t_RLLLRRLLRRLLR
theorem cov230_t_RLLLRRLLRRLR : cover4 230 true 38 (splitR (splitL (splitR (splitR (splitL (splitL (splitR (splitR (splitL (splitL (splitL (splitR root)))))))))))) = true := by decide +kernel
theorem cov230_t_RLLLRRLLRRL : cover4 230 true 39 (splitL (splitR (splitR (splitL (splitL (splitR (splitR (splitL (splitL (splitL (splitR root))))))))))) = true :=
  cover4_step cov230_t_RLLLRRLLRRLL cov230_t_RLLLRRLLRRLR
theorem cov230_t_RLLLRRLLRRR : cover4 230 true 39 (splitR (splitR (splitR (splitL (splitL (splitR (splitR (splitL (splitL (splitL (splitR root))))))))))) = true := by decide +kernel
theorem cov230_t_RLLLRRLLRR : cover4 230 true 40 (splitR (splitR (splitL (splitL (splitR (splitR (splitL (splitL (splitL (splitR root)))))))))) = true :=
  cover4_step cov230_t_RLLLRRLLRRL cov230_t_RLLLRRLLRRR
theorem cov230_t_RLLLRRLLR : cover4 230 true 41 (splitR (splitL (splitL (splitR (splitR (splitL (splitL (splitL (splitR root))))))))) = true :=
  cover4_step cov230_t_RLLLRRLLRL cov230_t_RLLLRRLLRR
theorem cov230_t_RLLLRRLL : cover4 230 true 42 (splitL (splitL (splitR (splitR (splitL (splitL (splitL (splitR root)))))))) = true :=
  cover4_step cov230_t_RLLLRRLLL cov230_t_RLLLRRLLR
theorem cov230_t_RLLLRRLRL : cover4 230 true 41 (splitL (splitR (splitL (splitR (splitR (splitL (splitL (splitL (splitR root))))))))) = true := by decide +kernel
theorem cov230_t_RLLLRRLRR : cover4 230 true 41 (splitR (splitR (splitL (splitR (splitR (splitL (splitL (splitL (splitR root))))))))) = true := by decide +kernel
theorem cov230_t_RLLLRRLR : cover4 230 true 42 (splitR (splitL (splitR (splitR (splitL (splitL (splitL (splitR root)))))))) = true :=
  cover4_step cov230_t_RLLLRRLRL cov230_t_RLLLRRLRR
theorem cov230_t_RLLLRRL : cover4 230 true 43 (splitL (splitR (splitR (splitL (splitL (splitL (splitR root))))))) = true :=
  cover4_step cov230_t_RLLLRRLL cov230_t_RLLLRRLR
theorem cov230_t_RLLLRRRLL : cover4 230 true 41 (splitL (splitL (splitR (splitR (splitR (splitL (splitL (splitL (splitR root))))))))) = true := by decide +kernel
theorem cov230_t_RLLLRRRLR : cover4 230 true 41 (splitR (splitL (splitR (splitR (splitR (splitL (splitL (splitL (splitR root))))))))) = true := by decide +kernel
theorem cov230_t_RLLLRRRL : cover4 230 true 42 (splitL (splitR (splitR (splitR (splitL (splitL (splitL (splitR root)))))))) = true :=
  cover4_step cov230_t_RLLLRRRLL cov230_t_RLLLRRRLR
theorem cov230_t_RLLLRRRR : cover4 230 true 42 (splitR (splitR (splitR (splitR (splitL (splitL (splitL (splitR root)))))))) = true := by decide +kernel
theorem cov230_t_RLLLRRR : cover4 230 true 43 (splitR (splitR (splitR (splitL (splitL (splitL (splitR root))))))) = true :=
  cover4_step cov230_t_RLLLRRRL cov230_t_RLLLRRRR
theorem cov230_t_RLLLRR : cover4 230 true 44 (splitR (splitR (splitL (splitL (splitL (splitR root)))))) = true :=
  cover4_step cov230_t_RLLLRRL cov230_t_RLLLRRR
theorem cov230_t_RLLLR : cover4 230 true 45 (splitR (splitL (splitL (splitL (splitR root))))) = true :=
  cover4_step cov230_t_RLLLRL cov230_t_RLLLRR
theorem cov230_t_RLLL : cover4 230 true 46 (splitL (splitL (splitL (splitR root)))) = true :=
  cover4_step cov230_t_RLLLL cov230_t_RLLLR
theorem cov230_t_RLLRLL : cover4 230 true 44 (splitL (splitL (splitR (splitL (splitL (splitR root)))))) = true := by decide +kernel
theorem cov230_t_RLLRLR : cover4 230 true 44 (splitR (splitL (splitR (splitL (splitL (splitR root)))))) = true := by decide +kernel
theorem cov230_t_RLLRL : cover4 230 true 45 (splitL (splitR (splitL (splitL (splitR root))))) = true :=
  cover4_step cov230_t_RLLRLL cov230_t_RLLRLR
theorem cov230_t_RLLRRL : cover4 230 true 44 (splitL (splitR (splitR (splitL (splitL (splitR root)))))) = true := by decide +kernel
theorem cov230_t_RLLRRR : cover4 230 true 44 (splitR (splitR (splitR (splitL (splitL (splitR root)))))) = true := by decide +kernel
theorem cov230_t_RLLRR : cover4 230 true 45 (splitR (splitR (splitL (splitL (splitR root))))) = true :=
  cover4_step cov230_t_RLLRRL cov230_t_RLLRRR
theorem cov230_t_RLLR : cover4 230 true 46 (splitR (splitL (splitL (splitR root)))) = true :=
  cover4_step cov230_t_RLLRL cov230_t_RLLRR
theorem cov230_t_RLL : cover4 230 true 47 (splitL (splitL (splitR root))) = true :=
  cover4_step cov230_t_RLLL cov230_t_RLLR
theorem cov230_t_RLRLL : cover4 230 true 45 (splitL (splitL (splitR (splitL (splitR root))))) = true := by decide +kernel
theorem cov230_t_RLRLR : cover4 230 true 45 (splitR (splitL (splitR (splitL (splitR root))))) = true := by decide +kernel
theorem cov230_t_RLRL : cover4 230 true 46 (splitL (splitR (splitL (splitR root)))) = true :=
  cover4_step cov230_t_RLRLL cov230_t_RLRLR
theorem cov230_t_RLRR : cover4 230 true 46 (splitR (splitR (splitL (splitR root)))) = true := by decide +kernel
theorem cov230_t_RLR : cover4 230 true 47 (splitR (splitL (splitR root))) = true :=
  cover4_step cov230_t_RLRL cov230_t_RLRR
theorem cov230_t_RL : cover4 230 true 48 (splitL (splitR root)) = true :=
  cover4_step cov230_t_RLL cov230_t_RLR
theorem cov230_t_RRLLLLLLL : cover4 230 true 41 (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitR (splitR root))))))))) = true := by decide +kernel
theorem cov230_t_RRLLLLLLR : cover4 230 true 41 (splitR (splitL (splitL (splitL (splitL (splitL (splitL (splitR (splitR root))))))))) = true := by decide +kernel
theorem cov230_t_RRLLLLLL : cover4 230 true 42 (splitL (splitL (splitL (splitL (splitL (splitL (splitR (splitR root)))))))) = true :=
  cover4_step cov230_t_RRLLLLLLL cov230_t_RRLLLLLLR
theorem cov230_t_RRLLLLLR : cover4 230 true 42 (splitR (splitL (splitL (splitL (splitL (splitL (splitR (splitR root)))))))) = true := by decide +kernel
theorem cov230_t_RRLLLLL : cover4 230 true 43 (splitL (splitL (splitL (splitL (splitL (splitR (splitR root))))))) = true :=
  cover4_step cov230_t_RRLLLLLL cov230_t_RRLLLLLR
theorem cov230_t_RRLLLLR : cover4 230 true 43 (splitR (splitL (splitL (splitL (splitL (splitR (splitR root))))))) = true := by decide +kernel
theorem cov230_t_RRLLLL : cover4 230 true 44 (splitL (splitL (splitL (splitL (splitR (splitR root)))))) = true :=
  cover4_step cov230_t_RRLLLLL cov230_t_RRLLLLR
theorem cov230_t_RRLLLR : cover4 230 true 44 (splitR (splitL (splitL (splitL (splitR (splitR root)))))) = true := by decide +kernel
theorem cov230_t_RRLLL : cover4 230 true 45 (splitL (splitL (splitL (splitR (splitR root))))) = true :=
  cover4_step cov230_t_RRLLLL cov230_t_RRLLLR
theorem cov230_t_RRLLRLLLL : cover4 230 true 41 (splitL (splitL (splitL (splitL (splitR (splitL (splitL (splitR (splitR root))))))))) = true := by decide +kernel
theorem cov230_t_RRLLRLLLR : cover4 230 true 41 (splitR (splitL (splitL (splitL (splitR (splitL (splitL (splitR (splitR root))))))))) = true := by decide +kernel
theorem cov230_t_RRLLRLLL : cover4 230 true 42 (splitL (splitL (splitL (splitR (splitL (splitL (splitR (splitR root)))))))) = true :=
  cover4_step cov230_t_RRLLRLLLL cov230_t_RRLLRLLLR
theorem cov230_t_RRLLRLLR : cover4 230 true 42 (splitR (splitL (splitL (splitR (splitL (splitL (splitR (splitR root)))))))) = true := by decide +kernel
theorem cov230_t_RRLLRLL : cover4 230 true 43 (splitL (splitL (splitR (splitL (splitL (splitR (splitR root))))))) = true :=
  cover4_step cov230_t_RRLLRLLL cov230_t_RRLLRLLR
theorem cov230_t_RRLLRLR : cover4 230 true 43 (splitR (splitL (splitR (splitL (splitL (splitR (splitR root))))))) = true := by decide +kernel
theorem cov230_t_RRLLRL : cover4 230 true 44 (splitL (splitR (splitL (splitL (splitR (splitR root)))))) = true :=
  cover4_step cov230_t_RRLLRLL cov230_t_RRLLRLR
theorem cov230_t_RRLLRR : cover4 230 true 44 (splitR (splitR (splitL (splitL (splitR (splitR root)))))) = true := by decide +kernel
theorem cov230_t_RRLLR : cover4 230 true 45 (splitR (splitL (splitL (splitR (splitR root))))) = true :=
  cover4_step cov230_t_RRLLRL cov230_t_RRLLRR
theorem cov230_t_RRLL : cover4 230 true 46 (splitL (splitL (splitR (splitR root)))) = true :=
  cover4_step cov230_t_RRLLL cov230_t_RRLLR
theorem cov230_t_RRLR : cover4 230 true 46 (splitR (splitL (splitR (splitR root)))) = true := by decide +kernel
theorem cov230_t_RRL : cover4 230 true 47 (splitL (splitR (splitR root))) = true :=
  cover4_step cov230_t_RRLL cov230_t_RRLR
theorem cov230_t_RRRL : cover4 230 true 46 (splitL (splitR (splitR (splitR root)))) = true := by decide +kernel
theorem cov230_t_RRRR : cover4 230 true 46 (splitR (splitR (splitR (splitR root)))) = true := by decide +kernel
theorem cov230_t_RRR : cover4 230 true 47 (splitR (splitR (splitR root))) = true :=
  cover4_step cov230_t_RRRL cov230_t_RRRR
theorem cov230_t_RR : cover4 230 true 48 (splitR (splitR root)) = true :=
  cover4_step cov230_t_RRL cov230_t_RRR
theorem cov230_t_R : cover4 230 true 49 (splitR root) = true :=
  cover4_step cov230_t_RL cov230_t_RR
theorem cov230_t_root : cover4 230 true 50 root = true :=
  cover4_step cov230_t_L cov230_t_R
theorem cov230_f_LLLLLLLLLLL : cover4 230 false 39 (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL root))))))))))) = true := by decide +kernel
theorem cov230_f_LLLLLLLLLLR : cover4 230 false 39 (splitR (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL root))))))))))) = true := by decide +kernel
theorem cov230_f_LLLLLLLLLL : cover4 230 false 40 (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL root)))))))))) = true :=
  cover4_step cov230_f_LLLLLLLLLLL cov230_f_LLLLLLLLLLR
theorem cov230_f_LLLLLLLLLRLLLL : cover4 230 false 36 (splitL (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL root)))))))))))))) = true := by decide +kernel
theorem cov230_f_LLLLLLLLLRLLLR : cover4 230 false 36 (splitR (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL root)))))))))))))) = true := by decide +kernel
theorem cov230_f_LLLLLLLLLRLLL : cover4 230 false 37 (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL root))))))))))))) = true :=
  cover4_step cov230_f_LLLLLLLLLRLLLL cov230_f_LLLLLLLLLRLLLR
theorem cov230_f_LLLLLLLLLRLLRL : cover4 230 false 36 (splitL (splitR (splitL (splitL (splitR (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL root)))))))))))))) = true := by decide +kernel
theorem cov230_f_LLLLLLLLLRLLRR : cover4 230 false 36 (splitR (splitR (splitL (splitL (splitR (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL root)))))))))))))) = true := by decide +kernel
theorem cov230_f_LLLLLLLLLRLLR : cover4 230 false 37 (splitR (splitL (splitL (splitR (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL root))))))))))))) = true :=
  cover4_step cov230_f_LLLLLLLLLRLLRL cov230_f_LLLLLLLLLRLLRR
theorem cov230_f_LLLLLLLLLRLL : cover4 230 false 38 (splitL (splitL (splitR (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL root)))))))))))) = true :=
  cover4_step cov230_f_LLLLLLLLLRLLL cov230_f_LLLLLLLLLRLLR
theorem cov230_f_LLLLLLLLLRLR : cover4 230 false 38 (splitR (splitL (splitR (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL root)))))))))))) = true := by decide +kernel
theorem cov230_f_LLLLLLLLLRL : cover4 230 false 39 (splitL (splitR (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL root))))))))))) = true :=
  cover4_step cov230_f_LLLLLLLLLRLL cov230_f_LLLLLLLLLRLR
theorem cov230_f_LLLLLLLLLRR : cover4 230 false 39 (splitR (splitR (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL root))))))))))) = true := by decide +kernel
theorem cov230_f_LLLLLLLLLR : cover4 230 false 40 (splitR (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL root)))))))))) = true :=
  cover4_step cov230_f_LLLLLLLLLRL cov230_f_LLLLLLLLLRR
theorem cov230_f_LLLLLLLLL : cover4 230 false 41 (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL root))))))))) = true :=
  cover4_step cov230_f_LLLLLLLLLL cov230_f_LLLLLLLLLR
theorem cov230_f_LLLLLLLLRLL : cover4 230 false 39 (splitL (splitL (splitR (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL root))))))))))) = true := by decide +kernel
theorem cov230_f_LLLLLLLLRLR : cover4 230 false 39 (splitR (splitL (splitR (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL root))))))))))) = true := by decide +kernel
theorem cov230_f_LLLLLLLLRL : cover4 230 false 40 (splitL (splitR (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL root)))))))))) = true :=
  cover4_step cov230_f_LLLLLLLLRLL cov230_f_LLLLLLLLRLR
theorem cov230_f_LLLLLLLLRRLLL : cover4 230 false 37 (splitL (splitL (splitL (splitR (splitR (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL root))))))))))))) = true := by decide +kernel
theorem cov230_f_LLLLLLLLRRLLR : cover4 230 false 37 (splitR (splitL (splitL (splitR (splitR (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL root))))))))))))) = true := by decide +kernel
theorem cov230_f_LLLLLLLLRRLL : cover4 230 false 38 (splitL (splitL (splitR (splitR (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL root)))))))))))) = true :=
  cover4_step cov230_f_LLLLLLLLRRLLL cov230_f_LLLLLLLLRRLLR
theorem cov230_f_LLLLLLLLRRLR : cover4 230 false 38 (splitR (splitL (splitR (splitR (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL root)))))))))))) = true := by decide +kernel
theorem cov230_f_LLLLLLLLRRL : cover4 230 false 39 (splitL (splitR (splitR (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL root))))))))))) = true :=
  cover4_step cov230_f_LLLLLLLLRRLL cov230_f_LLLLLLLLRRLR
theorem cov230_f_LLLLLLLLRRR : cover4 230 false 39 (splitR (splitR (splitR (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL root))))))))))) = true := by decide +kernel
theorem cov230_f_LLLLLLLLRR : cover4 230 false 40 (splitR (splitR (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL root)))))))))) = true :=
  cover4_step cov230_f_LLLLLLLLRRL cov230_f_LLLLLLLLRRR
theorem cov230_f_LLLLLLLLR : cover4 230 false 41 (splitR (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL root))))))))) = true :=
  cover4_step cov230_f_LLLLLLLLRL cov230_f_LLLLLLLLRR
theorem cov230_f_LLLLLLLL : cover4 230 false 42 (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL root)))))))) = true :=
  cover4_step cov230_f_LLLLLLLLL cov230_f_LLLLLLLLR
theorem cov230_f_LLLLLLLR : cover4 230 false 42 (splitR (splitL (splitL (splitL (splitL (splitL (splitL (splitL root)))))))) = true := by decide +kernel
theorem cov230_f_LLLLLLL : cover4 230 false 43 (splitL (splitL (splitL (splitL (splitL (splitL (splitL root))))))) = true :=
  cover4_step cov230_f_LLLLLLLL cov230_f_LLLLLLLR
theorem cov230_f_LLLLLLR : cover4 230 false 43 (splitR (splitL (splitL (splitL (splitL (splitL (splitL root))))))) = true := by decide +kernel
theorem cov230_f_LLLLLL : cover4 230 false 44 (splitL (splitL (splitL (splitL (splitL (splitL root)))))) = true :=
  cover4_step cov230_f_LLLLLLL cov230_f_LLLLLLR
theorem cov230_f_LLLLLRLLLLLLLL : cover4 230 false 36 (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitL (splitL root)))))))))))))) = true := by decide +kernel
theorem cov230_f_LLLLLRLLLLLLLR : cover4 230 false 36 (splitR (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitL (splitL root)))))))))))))) = true := by decide +kernel
theorem cov230_f_LLLLLRLLLLLLL : cover4 230 false 37 (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitL (splitL root))))))))))))) = true :=
  cover4_step cov230_f_LLLLLRLLLLLLLL cov230_f_LLLLLRLLLLLLLR
theorem cov230_f_LLLLLRLLLLLLR : cover4 230 false 37 (splitR (splitL (splitL (splitL (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitL (splitL root))))))))))))) = true := by decide +kernel
theorem cov230_f_LLLLLRLLLLLL : cover4 230 false 38 (splitL (splitL (splitL (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitL (splitL root)))))))))))) = true :=
  cover4_step cov230_f_LLLLLRLLLLLLL cov230_f_LLLLLRLLLLLLR
theorem cov230_f_LLLLLRLLLLLR : cover4 230 false 38 (splitR (splitL (splitL (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitL (splitL root)))))))))))) = true := by decide +kernel
theorem cov230_f_LLLLLRLLLLL : cover4 230 false 39 (splitL (splitL (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitL (splitL root))))))))))) = true :=
  cover4_step cov230_f_LLLLLRLLLLLL cov230_f_LLLLLRLLLLLR
theorem cov230_f_LLLLLRLLLLR : cover4 230 false 39 (splitR (splitL (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitL (splitL root))))))))))) = true := by decide +kernel
theorem cov230_f_LLLLLRLLLL : cover4 230 false 40 (splitL (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitL (splitL root)))))))))) = true :=
  cover4_step cov230_f_LLLLLRLLLLL cov230_f_LLLLLRLLLLR
theorem cov230_f_LLLLLRLLLRLLL : cover4 230 false 37 (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitL (splitL root))))))))))))) = true := by decide +kernel
theorem cov230_f_LLLLLRLLLRLLR : cover4 230 false 37 (splitR (splitL (splitL (splitR (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitL (splitL root))))))))))))) = true := by decide +kernel
theorem cov230_f_LLLLLRLLLRLL : cover4 230 false 38 (splitL (splitL (splitR (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitL (splitL root)))))))))))) = true :=
  cover4_step cov230_f_LLLLLRLLLRLLL cov230_f_LLLLLRLLLRLLR
theorem cov230_f_LLLLLRLLLRLR : cover4 230 false 38 (splitR (splitL (splitR (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitL (splitL root)))))))))))) = true := by decide +kernel
theorem cov230_f_LLLLLRLLLRL : cover4 230 false 39 (splitL (splitR (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitL (splitL root))))))))))) = true :=
  cover4_step cov230_f_LLLLLRLLLRLL cov230_f_LLLLLRLLLRLR
theorem cov230_f_LLLLLRLLLRR : cover4 230 false 39 (splitR (splitR (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitL (splitL root))))))))))) = true := by decide +kernel
theorem cov230_f_LLLLLRLLLR : cover4 230 false 40 (splitR (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitL (splitL root)))))))))) = true :=
  cover4_step cov230_f_LLLLLRLLLRL cov230_f_LLLLLRLLLRR
theorem cov230_f_LLLLLRLLL : cover4 230 false 41 (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitL (splitL root))))))))) = true :=
  cover4_step cov230_f_LLLLLRLLLL cov230_f_LLLLLRLLLR
theorem cov230_f_LLLLLRLLRLLL : cover4 230 false 38 (splitL (splitL (splitL (splitR (splitL (splitL (splitR (splitL (splitL (splitL (splitL (splitL root)))))))))))) = true := by decide +kernel
theorem cov230_f_LLLLLRLLRLLR : cover4 230 false 38 (splitR (splitL (splitL (splitR (splitL (splitL (splitR (splitL (splitL (splitL (splitL (splitL root)))))))))))) = true := by decide +kernel
theorem cov230_f_LLLLLRLLRLL : cover4 230 false 39 (splitL (splitL (splitR (splitL (splitL (splitR (splitL (splitL (splitL (splitL (splitL root))))))))))) = true :=
  cover4_step cov230_f_LLLLLRLLRLLL cov230_f_LLLLLRLLRLLR
theorem cov230_f_LLLLLRLLRLR : cover4 230 false 39 (splitR (splitL (splitR (splitL (splitL (splitR (splitL (splitL (splitL (splitL (splitL root))))))))))) = true := by decide +kernel
theorem cov230_f_LLLLLRLLRL : cover4 230 false 40 (splitL (splitR (splitL (splitL (splitR (splitL (splitL (splitL (splitL (splitL root)))))))))) = true :=
  cover4_step cov230_f_LLLLLRLLRLL cov230_f_LLLLLRLLRLR
theorem cov230_f_LLLLLRLLRR : cover4 230 false 40 (splitR (splitR (splitL (splitL (splitR (splitL (splitL (splitL (splitL (splitL root)))))))))) = true := by decide +kernel
theorem cov230_f_LLLLLRLLR : cover4 230 false 41 (splitR (splitL (splitL (splitR (splitL (splitL (splitL (splitL (splitL root))))))))) = true :=
  cover4_step cov230_f_LLLLLRLLRL cov230_f_LLLLLRLLRR
theorem cov230_f_LLLLLRLL : cover4 230 false 42 (splitL (splitL (splitR (splitL (splitL (splitL (splitL (splitL root)))))))) = true :=
  cover4_step cov230_f_LLLLLRLLL cov230_f_LLLLLRLLR
theorem cov230_f_LLLLLRLR : cover4 230 false 42 (splitR (splitL (splitR (splitL (splitL (splitL (splitL (splitL root)))))))) = true := by decide +kernel
theorem cov230_f_LLLLLRL : cover4 230 false 43 (splitL (splitR (splitL (splitL (splitL (splitL (splitL root))))))) = true :=
  cover4_step cov230_f_LLLLLRLL cov230_f_LLLLLRLR
theorem cov230_f_LLLLLRR : cover4 230 false 43 (splitR (splitR (splitL (splitL (splitL (splitL (splitL root))))))) = true := by decide +kernel
theorem cov230_f_LLLLLR : cover4 230 false 44 (splitR (splitL (splitL (splitL (splitL (splitL root)))))) = true :=
  cover4_step cov230_f_LLLLLRL cov230_f_LLLLLRR
theorem cov230_f_LLLLL : cover4 230 false 45 (splitL (splitL (splitL (splitL (splitL root))))) = true :=
  cover4_step cov230_f_LLLLLL cov230_f_LLLLLR
theorem cov230_f_LLLLRLLLLLL : cover4 230 false 39 (splitL (splitL (splitL (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitL root))))))))))) = true := by decide +kernel
theorem cov230_f_LLLLRLLLLLR : cover4 230 false 39 (splitR (splitL (splitL (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitL root))))))))))) = true := by decide +kernel
theorem cov230_f_LLLLRLLLLL : cover4 230 false 40 (splitL (splitL (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitL root)))))))))) = true :=
  cover4_step cov230_f_LLLLRLLLLLL cov230_f_LLLLRLLLLLR
theorem cov230_f_LLLLRLLLLRLL : cover4 230 false 38 (splitL (splitL (splitR (splitL (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitL root)))))))))))) = true := by decide +kernel
theorem cov230_f_LLLLRLLLLRLR : cover4 230 false 38 (splitR (splitL (splitR (splitL (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitL root)))))))))))) = true := by decide +kernel
theorem cov230_f_LLLLRLLLLRL : cover4 230 false 39 (splitL (splitR (splitL (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitL root))))))))))) = true :=
  cover4_step cov230_f_LLLLRLLLLRLL cov230_f_LLLLRLLLLRLR
theorem cov230_f_LLLLRLLLLRR : cover4 230 false 39 (splitR (splitR (splitL (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitL root))))))))))) = true := by decide +kernel
theorem cov230_f_LLLLRLLLLR : cover4 230 false 40 (splitR (splitL (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitL root)))))))))) = true :=
  cover4_step cov230_f_LLLLRLLLLRL cov230_f_LLLLRLLLLRR
theorem cov230_f_LLLLRLLLL : cover4 230 false 41 (splitL (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitL root))))))))) = true :=
  cover4_step cov230_f_LLLLRLLLLL cov230_f_LLLLRLLLLR
theorem cov230_f_LLLLRLLLRLL : cover4 230 false 39 (splitL (splitL (splitR (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitL root))))))))))) = true := by decide +kernel
theorem cov230_f_LLLLRLLLRLR : cover4 230 false 39 (splitR (splitL (splitR (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitL root))))))))))) = true := by decide +kernel
theorem cov230_f_LLLLRLLLRL : cover4 230 false 40 (splitL (splitR (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitL root)))))))))) = true :=
  cover4_step cov230_f_LLLLRLLLRLL cov230_f_LLLLRLLLRLR
theorem cov230_f_LLLLRLLLRRL : cover4 230 false 39 (splitL (splitR (splitR (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitL root))))))))))) = true := by decide +kernel
theorem cov230_f_LLLLRLLLRRR : cover4 230 false 39 (splitR (splitR (splitR (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitL root))))))))))) = true := by decide +kernel
theorem cov230_f_LLLLRLLLRR : cover4 230 false 40 (splitR (splitR (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitL root)))))))))) = true :=
  cover4_step cov230_f_LLLLRLLLRRL cov230_f_LLLLRLLLRRR
theorem cov230_f_LLLLRLLLR : cover4 230 false 41 (splitR (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitL root))))))))) = true :=
  cover4_step cov230_f_LLLLRLLLRL cov230_f_LLLLRLLLRR
theorem cov230_f_LLLLRLLL : cover4 230 false 42 (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitL root)))))))) = true :=
  cover4_step cov230_f_LLLLRLLLL cov230_f_LLLLRLLLR
theorem cov230_f_LLLLRLLR : cover4 230 false 42 (splitR (splitL (splitL (splitR (splitL (splitL (splitL (splitL root)))))))) = true := by decide +kernel
theorem cov230_f_LLLLRLL : cover4 230 false 43 (splitL (splitL (splitR (splitL (splitL (splitL (splitL root))))))) = true :=
  cover4_step cov230_f_LLLLRLLL cov230_f_LLLLRLLR
theorem cov230_f_LLLLRLR : cover4 230 false 43 (splitR (splitL (splitR (splitL (splitL (splitL (splitL root))))))) = true := by decide +kernel
theorem cov230_f_LLLLRL : cover4 230 false 44 (splitL (splitR (splitL (splitL (splitL (splitL root)))))) = true :=
  cover4_step cov230_f_LLLLRLL cov230_f_LLLLRLR
theorem cov230_f_LLLLRRLLLL : cover4 230 false 40 (splitL (splitL (splitL (splitL (splitR (splitR (splitL (splitL (splitL (splitL root)))))))))) = true := by decide +kernel
theorem cov230_f_LLLLRRLLLR : cover4 230 false 40 (splitR (splitL (splitL (splitL (splitR (splitR (splitL (splitL (splitL (splitL root)))))))))) = true := by decide +kernel
theorem cov230_f_LLLLRRLLL : cover4 230 false 41 (splitL (splitL (splitL (splitR (splitR (splitL (splitL (splitL (splitL root))))))))) = true :=
  cover4_step cov230_f_LLLLRRLLLL cov230_f_LLLLRRLLLR
theorem cov230_f_LLLLRRLLR : cover4 230 false 41 (splitR (splitL (splitL (splitR (splitR (splitL (splitL (splitL (splitL root))))))))) = true := by decide +kernel
theorem cov230_f_LLLLRRLL : cover4 230 false 42 (splitL (splitL (splitR (splitR (splitL (splitL (splitL (splitL root)))))))) = true :=
  cover4_step cov230_f_LLLLRRLLL cov230_f_LLLLRRLLR
theorem cov230_f_LLLLRRLR : cover4 230 false 42 (splitR (splitL (splitR (splitR (splitL (splitL (splitL (splitL root)))))))) = true := by decide +kernel
theorem cov230_f_LLLLRRL : cover4 230 false 43 (splitL (splitR (splitR (splitL (splitL (splitL (splitL root))))))) = true :=
  cover4_step cov230_f_LLLLRRLL cov230_f_LLLLRRLR
theorem cov230_f_LLLLRRR : cover4 230 false 43 (splitR (splitR (splitR (splitL (splitL (splitL (splitL root))))))) = true := by decide +kernel
theorem cov230_f_LLLLRR : cover4 230 false 44 (splitR (splitR (splitL (splitL (splitL (splitL root)))))) = true :=
  cover4_step cov230_f_LLLLRRL cov230_f_LLLLRRR
theorem cov230_f_LLLLR : cover4 230 false 45 (splitR (splitL (splitL (splitL (splitL root))))) = true :=
  cover4_step cov230_f_LLLLRL cov230_f_LLLLRR
theorem cov230_f_LLLL : cover4 230 false 46 (splitL (splitL (splitL (splitL root)))) = true :=
  cover4_step cov230_f_LLLLL cov230_f_LLLLR
theorem cov230_f_LLLR : cover4 230 false 46 (splitR (splitL (splitL (splitL root)))) = true := by decide +kernel
theorem cov230_f_LLL : cover4 230 false 47 (splitL (splitL (splitL root))) = true :=
  cover4_step cov230_f_LLLL cov230_f_LLLR
theorem cov230_f_LLRLL : cover4 230 false 45 (splitL (splitL (splitR (splitL (splitL root))))) = true := by decide +kernel
theorem cov230_f_LLRLR : cover4 230 false 45 (splitR (splitL (splitR (splitL (splitL root))))) = true := by decide +kernel
theorem cov230_f_LLRL : cover4 230 false 46 (splitL (splitR (splitL (splitL root)))) = true :=
  cover4_step cov230_f_LLRLL cov230_f_LLRLR
theorem cov230_f_LLRR : cover4 230 false 46 (splitR (splitR (splitL (splitL root)))) = true := by decide +kernel
theorem cov230_f_LLR : cover4 230 false 47 (splitR (splitL (splitL root))) = true :=
  cover4_step cov230_f_LLRL cov230_f_LLRR
theorem cov230_f_LL : cover4 230 false 48 (splitL (splitL root)) = true :=
  cover4_step cov230_f_LLL cov230_f_LLR
theorem cov230_f_LRLLLLLLLLL : cover4 230 false 39 (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitR (splitL root))))))))))) = true := by decide +kernel
theorem cov230_f_LRLLLLLLLLR : cover4 230 false 39 (splitR (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitR (splitL root))))))))))) = true := by decide +kernel
theorem cov230_f_LRLLLLLLLL : cover4 230 false 40 (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitR (splitL root)))))))))) = true :=
  cover4_step cov230_f_LRLLLLLLLLL cov230_f_LRLLLLLLLLR
theorem cov230_f_LRLLLLLLLR : cover4 230 false 40 (splitR (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitR (splitL root)))))))))) = true := by decide +kernel
theorem cov230_f_LRLLLLLLL : cover4 230 false 41 (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitR (splitL root))))))))) = true :=
  cover4_step cov230_f_LRLLLLLLLL cov230_f_LRLLLLLLLR
theorem cov230_f_LRLLLLLLR : cover4 230 false 41 (splitR (splitL (splitL (splitL (splitL (splitL (splitL (splitR (splitL root))))))))) = true := by decide +kernel
theorem cov230_f_LRLLLLLL : cover4 230 false 42 (splitL (splitL (splitL (splitL (splitL (splitL (splitR (splitL root)))))))) = true :=
  cover4_step cov230_f_LRLLLLLLL cov230_f_LRLLLLLLR
theorem cov230_f_LRLLLLLR : cover4 230 false 42 (splitR (splitL (splitL (splitL (splitL (splitL (splitR (splitL root)))))))) = true := by decide +kernel
theorem cov230_f_LRLLLLL : cover4 230 false 43 (splitL (splitL (splitL (splitL (splitL (splitR (splitL root))))))) = true :=
  cover4_step cov230_f_LRLLLLLL cov230_f_LRLLLLLR
theorem cov230_f_LRLLLLR : cover4 230 false 43 (splitR (splitL (splitL (splitL (splitL (splitR (splitL root))))))) = true := by decide +kernel
theorem cov230_f_LRLLLL : cover4 230 false 44 (splitL (splitL (splitL (splitL (splitR (splitL root)))))) = true :=
  cover4_step cov230_f_LRLLLLL cov230_f_LRLLLLR
theorem cov230_f_LRLLLRL : cover4 230 false 43 (splitL (splitR (splitL (splitL (splitL (splitR (splitL root))))))) = true := by decide +kernel
theorem cov230_f_LRLLLRR : cover4 230 false 43 (splitR (splitR (splitL (splitL (splitL (splitR (splitL root))))))) = true := by decide +kernel
theorem cov230_f_LRLLLR : cover4 230 false 44 (splitR (splitL (splitL (splitL (splitR (splitL root)))))) = true :=
  cover4_step cov230_f_LRLLLRL cov230_f_LRLLLRR
theorem cov230_f_LRLLL : cover4 230 false 45 (splitL (splitL (splitL (splitR (splitL root))))) = true :=
  cover4_step cov230_f_LRLLLL cov230_f_LRLLLR
theorem cov230_f_LRLLRLL : cover4 230 false 43 (splitL (splitL (splitR (splitL (splitL (splitR (splitL root))))))) = true := by decide +kernel
theorem cov230_f_LRLLRLR : cover4 230 false 43 (splitR (splitL (splitR (splitL (splitL (splitR (splitL root))))))) = true := by decide +kernel
theorem cov230_f_LRLLRL : cover4 230 false 44 (splitL (splitR (splitL (splitL (splitR (splitL root)))))) = true :=
  cover4_step cov230_f_LRLLRLL cov230_f_LRLLRLR
theorem cov230_f_LRLLRR : cover4 230 false 44 (splitR (splitR (splitL (splitL (splitR (splitL root)))))) = true := by decide +kernel
theorem cov230_f_LRLLR : cover4 230 false 45 (splitR (splitL (splitL (splitR (splitL root))))) = true :=
  cover4_step cov230_f_LRLLRL cov230_f_LRLLRR
theorem cov230_f_LRLL : cover4 230 false 46 (splitL (splitL (splitR (splitL root)))) = true :=
  cover4_step cov230_f_LRLLL cov230_f_LRLLR
theorem cov230_f_LRLR : cover4 230 false 46 (splitR (splitL (splitR (splitL root)))) = true := by decide +kernel
theorem cov230_f_LRL : cover4 230 false 47 (splitL (splitR (splitL root))) = true :=
  cover4_step cov230_f_LRLL cov230_f_LRLR
theorem cov230_f_LRRLL : cover4 230 false 45 (splitL (splitL (splitR (splitR (splitL root))))) = true := by decide +kernel
theorem cov230_f_LRRLR : cover4 230 false 45 (splitR (splitL (splitR (splitR (splitL root))))) = true := by decide +kernel
theorem cov230_f_LRRL : cover4 230 false 46 (splitL (splitR (splitR (splitL root)))) = true :=
  cover4_step cov230_f_LRRLL cov230_f_LRRLR
theorem cov230_f_LRRR : cover4 230 false 46 (splitR (splitR (splitR (splitL root)))) = true := by decide +kernel
theorem cov230_f_LRR : cover4 230 false 47 (splitR (splitR (splitL root))) = true :=
  cover4_step cov230_f_LRRL cov230_f_LRRR
theorem cov230_f_LR : cover4 230 false 48 (splitR (splitL root)) = true :=
  cover4_step cov230_f_LRL cov230_f_LRR
theorem cov230_f_L : cover4 230 false 49 (splitL root) = true :=
  cover4_step cov230_f_LL cov230_f_LR
theorem cov230_f_RLLLLLLLLL : cover4 230 false 40 (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitR root)))))))))) = true := by decide +kernel
theorem cov230_f_RLLLLLLLLR : cover4 230 false 40 (splitR (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitR root)))))))))) = true := by decide +kernel
theorem cov230_f_RLLLLLLLL : cover4 230 false 41 (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitR root))))))))) = true :=
  cover4_step cov230_f_RLLLLLLLLL cov230_f_RLLLLLLLLR
theorem cov230_f_RLLLLLLLRL : cover4 230 false 40 (splitL (splitR (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitR root)))))))))) = true := by decide +kernel
theorem cov230_f_RLLLLLLLRR : cover4 230 false 40 (splitR (splitR (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitR root)))))))))) = true := by decide +kernel
theorem cov230_f_RLLLLLLLR : cover4 230 false 41 (splitR (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitR root))))))))) = true :=
  cover4_step cov230_f_RLLLLLLLRL cov230_f_RLLLLLLLRR
theorem cov230_f_RLLLLLLL : cover4 230 false 42 (splitL (splitL (splitL (splitL (splitL (splitL (splitL (splitR root)))))))) = true :=
  cover4_step cov230_f_RLLLLLLLL cov230_f_RLLLLLLLR
theorem cov230_f_RLLLLLLR : cover4 230 false 42 (splitR (splitL (splitL (splitL (splitL (splitL (splitL (splitR root)))))))) = true := by decide +kernel
theorem cov230_f_RLLLLLL : cover4 230 false 43 (splitL (splitL (splitL (splitL (splitL (splitL (splitR root))))))) = true :=
  cover4_step cov230_f_RLLLLLLL cov230_f_RLLLLLLR
theorem cov230_f_RLLLLLR : cover4 230 false 43 (splitR (splitL (splitL (splitL (splitL (splitL (splitR root))))))) = true := by decide +kernel
theorem cov230_f_RLLLLL : cover4 230 false 44 (splitL (splitL (splitL (splitL (splitL (splitR root)))))) = true :=
  cover4_step cov230_f_RLLLLLL cov230_f_RLLLLLR
theorem cov230_f_RLLLLRLL : cover4 230 false 42 (splitL (splitL (splitR (splitL (splitL (splitL (splitL (splitR root)))))))) = true := by decide +kernel
theorem cov230_f_RLLLLRLR : cover4 230 false 42 (splitR (splitL (splitR (splitL (splitL (splitL (splitL (splitR root)))))))) = true := by decide +kernel
theorem cov230_f_RLLLLRL : cover4 230 false 43 (splitL (splitR (splitL (splitL (splitL (splitL (splitR root))))))) = true :=
  cover4_step cov230_f_RLLLLRLL cov230_f_RLLLLRLR
theorem cov230_f_RLLLLRR : cover4 230 false 43 (splitR (splitR (splitL (splitL (splitL (splitL (splitR root))))))) = true := by decide +kernel
theorem cov230_f_RLLLLR : cover4 230 false 44 (splitR (splitL (splitL (splitL (splitL (splitR root)))))) = true :=
  cover4_step cov230_f_RLLLLRL cov230_f_RLLLLRR
theorem cov230_f_RLLLL : cover4 230 false 45 (splitL (splitL (splitL (splitL (splitR root))))) = true :=
  cover4_step cov230_f_RLLLLL cov230_f_RLLLLR
theorem cov230_f_RLLLRLLLL : cover4 230 false 41 (splitL (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitR root))))))))) = true := by decide +kernel
theorem cov230_f_RLLLRLLLR : cover4 230 false 41 (splitR (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitR root))))))))) = true := by decide +kernel
theorem cov230_f_RLLLRLLL : cover4 230 false 42 (splitL (splitL (splitL (splitR (splitL (splitL (splitL (splitR root)))))))) = true :=
  cover4_step cov230_f_RLLLRLLLL cov230_f_RLLLRLLLR
theorem cov230_f_RLLLRLLR : cover4 230 false 42 (splitR (splitL (splitL (splitR (splitL (splitL (splitL (splitR root)))))))) = true := by decide +kernel
theorem cov230_f_RLLLRLL : cover4 230 false 43 (splitL (splitL (splitR (splitL (splitL (splitL (splitR root))))))) = true :=
  cover4_step cov230_f_RLLLRLLL cov230_f_RLLLRLLR
theorem cov230_f_RLLLRLR : cover4 230 false 43 (splitR (splitL (splitR (splitL (splitL (splitL (splitR root))))))) = true := by decide +kernel
theorem cov230_f_RLLLRL : cover4 230 false 44 (splitL (splitR (splitL (splitL (splitL (splitR root)))))) = true :=
  cover4_step cov230_f_RLLLRLL cov230_f_RLLLRLR
theorem cov230_f_RLLLRR : cover4 230 false 44 (splitR (splitR (splitL (splitL (splitL (splitR root)))))) = true := by decide +kernel
theorem cov230_f_RLLLR : cover4 230 false 45 (splitR (splitL (splitL (splitL (splitR root))))) = true :=
  cover4_step cov230_f_RLLLRL cov230_f_RLLLRR
theorem cov230_f_RLLL : cover4 230 false 46 (splitL (splitL (splitL (splitR root)))) = true :=
  cover4_step cov230_f_RLLLL cov230_f_RLLLR
theorem cov230_f_RLLR : cover4 230 false 46 (splitR (splitL (splitL (splitR root)))) = true := by decide +kernel
theorem cov230_f_RLL : cover4 230 false 47 (splitL (splitL (splitR root))) = true :=
  cover4_step cov230_f_RLLL cov230_f_RLLR
theorem cov230_f_RLR : cover4 230 false 47 (splitR (splitL (splitR root))) = true := by decide +kernel
theorem cov230_f_RL : cover4 230 false 48 (splitL (splitR root)) = true :=
  cover4_step cov230_f_RLL cov230_f_RLR
theorem cov230_f_RRLLL : cover4 230 false 45 (splitL (splitL (splitL (splitR (splitR root))))) = true := by decide +kernel
theorem cov230_f_RRLLR : cover4 230 false 45 (splitR (splitL (splitL (splitR (splitR root))))) = true := by decide +kernel
theorem cov230_f_RRLL : cover4 230 false 46 (splitL (splitL (splitR (splitR root)))) = true :=
  cover4_step cov230_f_RRLLL cov230_f_RRLLR
theorem cov230_f_RRLR : cover4 230 false 46 (splitR (splitL (splitR (splitR root)))) = true := by decide +kernel
theorem cov230_f_RRL : cover4 230 false 47 (splitL (splitR (splitR root))) = true :=
  cover4_step cov230_f_RRLL cov230_f_RRLR
theorem cov230_f_RRR : cover4 230 false 47 (splitR (splitR (splitR root))) = true := by decide +kernel
theorem cov230_f_RR : cover4 230 false 48 (splitR (splitR root)) = true :=
  cover4_step cov230_f_RRL cov230_f_RRR
theorem cov230_f_R : cover4 230 false 49 (splitR root) = true :=
  cover4_step cov230_f_RL cov230_f_RR
theorem cov230_f_root : cover4 230 false 50 root = true :=
  cover4_step cov230_f_L cov230_f_R

theorem cover4_root_230 : cover4 230 true 50 root = true ∧ cover4 230 false 50 root = true :=
  ⟨cov230_t_root, cov230_f_root⟩

theorem certFor4_230 : CertFor4 230 qFull := by
  have h := certFor4_of_cover (K := 230) (by norm_num) 50 cover4_root_230
  have e : ((230 : ℚ) : ℝ) = 230 := by norm_num
  rw [e] at h
  exact h

end LowDensityLib.Cert

#print axioms LowDensityLib.Cert.certFor4_230
