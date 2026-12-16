/-
Verified interval-arithmetic certificate (step S19): proof of `Cert.CertBasic3000`.

A computable checker over `ℚ` (`checkBox`, `cover`) mirrors an exploratory interval-arithmetic script (mode `basic`,
K₀ = 3000) with one-sided rational bounds; `cover_sound` proves it sound, and `cover_root`
evaluates it on the root box IN THE KERNEL (`decide +kernel`; no `native_decide`, no extra
axioms).  The bisection uses 319 + 85 = 404 terminal boxes.
-/
import LowDensity.CertStatement

namespace LowDensity.Cert

structure Box where
  ul : ℚ
  uh : ℚ
  tl : ℚ
  th : ℚ
  wl : ℚ
  wh : ℚ
  zl : ℚ
  zh : ℚ

def slopeHi (ul wl yl : ℚ) : ℚ := 1 + (1 - wl - 2 * ul) / (yl - ul)
def icptHi (ul wh yh vh : ℚ) : ℚ := vh - ul * (1 + (1 - wh - 2 * ul) / (yh - ul))
def icptOK (ul uh wh yh : ℚ) : Bool :=
  decide (0 ≤ yh * (yh + 1 - wh) - 3 * ul * yh - 3 * uh * (yh - ul))
def stepHi (g bg d0 n : ℚ) : ℚ := g * n + bg / d0
def dnQ (q : ℚ) : ℚ := 8 - 8 * (q * q) + q * q * (q * q)
def kcQ (q : ℚ) : ℚ := 8 / (q * q * (q * q)) - 8 / (q * q) + 1
def pos0 (a : ℚ) : ℚ := if 0 ≤ a then a else 0

def fin3 (W H den K clo nhi nlo : ℚ) : Bool :=
  decide (0 < W) && decide (W < H) && decide (0 < den) && decide (0 < K) && decide (nlo ≤ 1) &&
  decide (H * (nhi + (1 - nlo) / (K * K)) <
    1 + pos0 ((1 - 8 * ((1 - clo) * (1 - clo)) / den) * H - W) *
        pos0 ((1 - 8 * ((1 - clo) * (1 - clo)) / den) * H - W) / (W * (H - W)))

def fin2 (W H clo sh nhi nlo : ℚ) : Bool :=
  fin3 W H (dnQ (1 - 1 / sh)) (kcQ (1 - 1 / sh)) clo nhi nlo

def fin1 (g bg d0 e0 clo sh nhi nlo : ℚ) : Bool :=
  fin2 (stepHi g bg d0 (stepHi g bg d0 e0))
    (stepHi g bg d0 (stepHi g bg d0 (stepHi g bg d0 (stepHi g bg d0 1)))) clo sh nhi nlo

def fin0 (xh jh cLh cJh d0 clo sh nhi nlo : ℚ) : Bool :=
  decide (0 ≤ cLh) && decide (0 ≤ cJh) &&
  fin1 (xh * jh) (xh * cJh + cLh) d0 (xh * xh + (xh + 1) * cLh / d0) clo sh nhi nlo

/-- main check on a clamped box, `(yl, yh)`, `(vl, vh)` the enclosures of `y`, `v`. -/
def mainCheck (ul uh tl th wl wh zl zh yl yh vl vh : ℚ) : Bool :=
  decide (0 ≤ ul) && decide (uh < 1) && decide (1 ≤ tl) && decide (wh < 1) && decide (0 < zl) &&
  decide (0 ≤ wl) &&
  (decide (zl * tl > (2 + th - wl - 3 * ul) * (2 + th - wl - 3 * ul)) ||
   (decide (0 ≤ yl - 3 * uh) &&
    decide (0 ≤ (yl - 3 * uh) * vl * zl + 2 * (vl * vl) - uh * (vh - 1 + wh)) &&
    icptOK ul uh wh yh && icptOK ul uh wh vh &&
    (decide (1 < ((yl - 3 * uh) * vl * zl + 2 * (vl * vl) - uh * (vh - 1 + wh)) /
        ((2 + th - wl - 3 * ul) * (2 + th - wl - 3 * ul))) ||
     fin0 (slopeHi ul wl yl) (slopeHi ul wl vl) (icptHi ul wh yh vh) (icptHi ul wh vh yh)
      (yl * zl) (((yl - 3 * uh) * vl * zl + 2 * (vl * vl) - uh * (vh - 1 + wh)) /
        ((2 + th - wl - 3 * ul) * (2 + th - wl - 3 * ul))) (2 + th - wl - 3 * ul)
      (yh * zh / (3000 * (1 - wh))) (yl * zl / (3000 * (1 - wl))))))

def checkC (side : Bool) (ul uh tl th wl wh zl zh : ℚ) : Bool :=
  decide (wh < wl) || decide (zh < zl) ||
  (if side then mainCheck ul uh tl th wl wh zl zh tl th 1 1
   else mainCheck ul uh tl th wl wh zl zh 1 1 tl th)

def checkBox (side : Bool) (b : Box) : Bool :=
  checkC side b.ul b.uh b.tl b.th b.wl (if b.wh ≤ 1 - 4 * b.ul then b.wh else 1 - 4 * b.ul)
    (if 2 - b.uh ≤ b.zl then b.zl else 2 - b.uh) b.zh

def splitL (b : Box) : Box :=
  let du := (b.uh - b.ul) * 7
  let dt := (b.th - b.tl) * 2
  let dw := (b.wh - b.wl) * 2
  let dz := (b.zh - b.zl) / 4
  if dt ≤ du ∧ dw ≤ du ∧ dz ≤ du then { b with uh := (b.ul + b.uh) / 2 }
  else if dw ≤ dt ∧ dz ≤ dt then { b with th := (b.tl + b.th) / 2 }
  else if dz ≤ dw then { b with wh := (b.wl + b.wh) / 2 }
  else { b with zh := (b.zl + b.zh) / 2 }

def splitR (b : Box) : Box :=
  let du := (b.uh - b.ul) * 7
  let dt := (b.th - b.tl) * 2
  let dw := (b.wh - b.wl) * 2
  let dz := (b.zh - b.zl) / 4
  if dt ≤ du ∧ dw ≤ du ∧ dz ≤ du then { b with ul := (b.ul + b.uh) / 2 }
  else if dw ≤ dt ∧ dz ≤ dt then { b with tl := (b.tl + b.th) / 2 }
  else if dz ≤ dw then { b with wl := (b.wl + b.wh) / 2 }
  else { b with zl := (b.zl + b.zh) / 2 }

def cover (side : Bool) : ℕ → Box → Bool
  | 0, b => checkBox side b
  | n + 1, b => checkBox side b || (cover side n (splitL b) && cover side n (splitR b))

def leaves (side : Bool) : ℕ → Box → ℕ
  | 0, _ => 1
  | n + 1, b => if checkBox side b then 1 else leaves side n (splitL b) + leaves side n (splitR b)

def root : Box := ⟨0, 1/4, 1, 2, 0, 2/3, 7/4, 9⟩

/-! ## Real-number lemmas -/

theorem div_mono {a a' b b' : ℝ} (ha : a ≤ a') (ha' : 0 ≤ a') (hb' : 0 < b') (hb : b' ≤ b) :
    a / b ≤ a' / b' := by
  have hb0 : 0 < b := lt_of_lt_of_le hb' hb
  rw [div_le_div_iff₀ hb0 hb']
  nlinarith [mul_nonneg ha' (sub_nonneg.2 hb), mul_le_mul_of_nonneg_right ha hb'.le]

theorem slope_le {u w y ul wl yl : ℝ} (hul : ul ≤ u) (hwl : wl ≤ w) (hyl : yl ≤ y)
    (hw0 : 0 ≤ w) (hy1 : 1 ≤ yl) (hu : u < yl) (hρ : 0 ≤ 1 - w - 2 * u) :
    slope u w y ≤ 1 + (1 - wl - 2 * ul) / (yl - ul) := by
  unfold slope rho
  have h1 : 0 < y - u := by linarith
  have h2 : 0 < yl - ul := by linarith
  have : (1 - w - 2 * u) / (y - u) ≤ (1 - wl - 2 * ul) / (yl - ul) := by
    rw [div_le_div_iff₀ h1 h2]
    nlinarith [mul_nonneg (sub_nonneg.2 hwl) h1.le,
      mul_nonneg (by linarith : 0 ≤ 1 - w - 2 * ul) (sub_nonneg.2 hyl),
      mul_nonneg (sub_nonneg.2 hul) (by linarith : 0 ≤ 2 * yl - 1 + w)]
  linarith

theorem one_le_slope {u w y : ℝ} (hu : u < y) (hρ : 0 ≤ 1 - w - 2 * u) : 1 ≤ slope u w y := by
  unfold slope rho
  have : 0 ≤ (1 - w - 2 * u) / (y - u) := div_nonneg hρ (by linarith)
  linarith

theorem icpt_le {u w y v ul uh wh yh vh : ℝ} (hul : ul ≤ u) (huh : u ≤ uh) (hwh : w ≤ wh)
    (hyh : y ≤ yh) (hvh : v ≤ vh) (hu0 : 0 < u) (hu : u < y) (hρ : 0 ≤ 1 - w - 2 * u)
    (hE : 0 ≤ yh * (yh + 1 - wh) - 3 * ul * yh - 3 * uh * (yh - ul)) :
    icpt u w y v ≤ vh - ul * (1 + (1 - wh - 2 * ul) / (yh - ul)) := by
  unfold icpt slope rho
  have h1 : 0 < y - u := by linarith
  have h2 : 0 < yh - u := by linarith
  have h3 : 0 < yh - ul := by linarith
  have ha : (1 - w - 2 * u) / (yh - u) ≤ (1 - w - 2 * u) / (y - u) :=
    div_le_div_of_nonneg_left hρ h1 (by linarith)
  have hb : (1 - wh - 2 * u) / (yh - u) ≤ (1 - w - 2 * u) / (yh - u) :=
    div_le_div_of_nonneg_right (by linarith) h2.le
  have e1 : u * (1 + (1 - wh - 2 * u) / (yh - u)) = u * (yh + 1 - wh - 3 * u) / (yh - u) := by
    field_simp; ring
  have e2 : ul * (1 + (1 - wh - 2 * ul) / (yh - ul)) = ul * (yh + 1 - wh - 3 * ul) / (yh - ul) := by
    field_simp; ring
  have hEu : 0 ≤ yh * (yh + 1 - wh - 3 * u - 3 * ul) + 3 * u * ul := by
    nlinarith [mul_nonneg (sub_nonneg.2 huh) h3.le]
  have hc : ul * (1 + (1 - wh - 2 * ul) / (yh - ul)) ≤ u * (1 + (1 - wh - 2 * u) / (yh - u)) := by
    rw [e1, e2, div_le_div_iff₀ h3 h2]
    nlinarith [mul_nonneg (sub_nonneg.2 hul) hEu]
  have hd : u * (1 + (1 - wh - 2 * u) / (yh - u)) ≤ u * (1 + (1 - w - 2 * u) / (y - u)) :=
    mul_le_mul_of_nonneg_left (by linarith) hu0.le
  linarith

theorem q4_cheb4 {q : ℝ} (hq : 0 < q) : q ^ 4 * cheb4 q = 8 - 8 * q ^ 2 + q ^ 4 := by
  unfold cheb4; field_simp

theorem dn_le {q qh : ℝ} (hq : 0 < q) (hqh : q ≤ qh) (h1 : qh ≤ 1) :
    8 - 8 * (qh * qh) + qh * qh * (qh * qh) ≤ q ^ 4 * cheb4 q := by
  rw [q4_cheb4 hq]
  have h2 : q * q ≤ qh * qh := mul_self_le_mul_self hq.le hqh
  have h3 : qh * qh ≤ 1 := by nlinarith
  nlinarith [mul_nonneg (sub_nonneg.2 h2) (by linarith : 0 ≤ 8 - q * q - qh * qh)]

theorem kc_le {q qh : ℝ} (hq : 0 < q) (hqh : q ≤ qh) (h1 : qh ≤ 1) :
    8 / (qh * qh * (qh * qh)) - 8 / (qh * qh) + 1 ≤ cheb4 q := by
  unfold cheb4
  have hqh0 : 0 < qh := lt_of_lt_of_le hq hqh
  have hb1 : 1 ≤ 1 / (qh * qh) := by
    rw [le_div_iff₀ (by positivity)]; nlinarith
  have hab : 1 / (qh * qh) ≤ 1 / (q * q) :=
    div_le_div_of_nonneg_left (by norm_num) (by positivity) (mul_self_le_mul_self hq.le hqh)
  have e1 : 8 / (qh * qh * (qh * qh)) = 8 * (1 / (qh * qh)) * (1 / (qh * qh)) := by
    field_simp
  have e2 : 8 / (qh * qh) = 8 * (1 / (qh * qh)) := by ring
  have e3 : 8 / q ^ 4 = 8 * (1 / (q * q)) * (1 / (q * q)) := by field_simp
  have e4 : 8 / q ^ 2 = 8 * (1 / (q * q)) := by field_simp
  rw [e1, e2, e3, e4]
  nlinarith [mul_nonneg (sub_nonneg.2 hab)
    (by linarith : 0 ≤ 1 / (q * q) + 1 / (qh * qh) - 1)]

/-- one affine step. -/
noncomputable def stp (g b D n : ℝ) : ℝ := g * n + b / D

theorem stp_le {g bG D0 n gq bq d0 nq : ℝ} (hg0 : 0 ≤ g) (hg : g ≤ gq) (hb : bG ≤ bq)
    (hb0 : 0 ≤ bq) (hd0 : 0 < d0) (hd : d0 ≤ D0) (hn : n ≤ nq) (hn0 : 0 ≤ nq) :
    stp g bG D0 n ≤ stp gq bq d0 nq ∧ 0 ≤ stp gq bq d0 nq := by
  unfold stp
  have h1 : bG / D0 ≤ bq / d0 := div_mono hb hb0 hd0 hd
  have h2 : g * n ≤ gq * nq := by
    nlinarith [mul_le_mul_of_nonneg_left hn hg0, mul_le_mul_of_nonneg_right hg hn0]
  have h3 : 0 ≤ bq / d0 := div_nonneg hb0 hd0.le
  have h4 : 0 ≤ gq * nq := mul_nonneg (hg0.trans hg) hn0
  exact ⟨by linarith, by linarith⟩

theorem stepHi_cast (g b d n : ℚ) : ((stepHi g b d n : ℚ) : ℝ) = stp g b d n := by
  unfold stepHi stp; push_cast; rfl

theorem pos0_cast (a : ℚ) : ((pos0 a : ℚ) : ℝ) = max 0 (a : ℝ) := by
  unfold pos0
  split_ifs with h
  · rw [max_eq_right (by exact_mod_cast h)]
  · rw [max_eq_left (by exact_mod_cast (not_le.1 h).le)]; simp

/-! ## Soundness of the stages -/

/-- the conclusion, for abstract values. -/
def Concl (eW eH n q c : ℝ) : Prop :=
  ∃ W H : ℝ, eW ≤ W ∧ eH ≤ H ∧ 0 < W ∧ W < H ∧
    H * (n + (1 - n) / cheb4 q ^ 2) <
      1 + (max 0 (innerMass q c * H - W)) ^ 2 / (W * (H - W))

theorem fin3_sound {W H den K clo nhi nlo : ℚ} (h : fin3 W H den K clo nhi nlo = true)
    {eW eH n c q : ℝ} (heW : eW ≤ W) (heH : eH ≤ H) (hn1 : (nlo : ℝ) ≤ n) (hn2 : n ≤ nhi)
    (hc1 : (clo : ℝ) ≤ c) (hc2 : c ≤ 1) (hden : (den : ℝ) ≤ q ^ 4 * cheb4 q)
    (hK : (K : ℝ) ≤ cheb4 q) : Concl eW eH n q c := by
  simp only [fin3, Bool.and_eq_true, decide_eq_true_eq] at h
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
  have hv : 1 - 8 * ((1 - (clo : ℝ)) * (1 - clo)) / den ≤ innerMass q c := by
    unfold innerMass
    have hsq := mul_self_le_mul_self (sub_nonneg.2 hc2) (by linarith : 1 - c ≤ 1 - (clo : ℝ))
    have : 8 / (q ^ 4 * cheb4 q) * (1 - c) ^ 2 ≤ 8 * ((1 - (clo : ℝ)) * (1 - clo)) / den := by
      rw [div_mul_eq_mul_div]
      exact div_mono (by nlinarith) (by nlinarith) hden0' hden
    linarith
  have hm : max 0 ((1 - 8 * ((1 - (clo : ℝ)) * (1 - clo)) / den) * H - W) ≤
      max 0 (innerMass q c * H - W) :=
    max_le_max le_rfl (sub_le_sub_right (mul_le_mul_of_nonneg_right hv hH.le) _)
  have hm0 : 0 ≤ max 0 ((1 - 8 * ((1 - (clo : ℝ)) * (1 - clo)) / den) * H - W) := le_max_left _ _
  have hsq : max 0 ((1 - 8 * ((1 - (clo : ℝ)) * (1 - clo)) / den) * H - W) *
      max 0 ((1 - 8 * ((1 - (clo : ℝ)) * (1 - clo)) / den) * H - W) ≤
      (max 0 (innerMass q c * H - W)) ^ 2 := by
    rw [sq]; exact mul_self_le_mul_self hm0 hm
  have hpos : 0 < (W : ℝ) * (H - W) := mul_pos hW' (by linarith)
  have h1 := div_le_div_of_nonneg_right hsq hpos.le
  have h2 := mul_le_mul_of_nonneg_left hrhs hH.le
  linarith

theorem fin2_sound {W H clo sh nhi nlo : ℚ} (h : fin2 W H clo sh nhi nlo = true)
    {eW eH n c σ : ℝ} (heW : eW ≤ W) (heH : eH ≤ H) (hn1 : (nlo : ℝ) ≤ n) (hn2 : n ≤ nhi)
    (hc1 : (clo : ℝ) ≤ c) (hc2 : c ≤ 1) (hσ1 : 1 < σ) (hσ : σ ≤ sh) :
    Concl eW eH n (1 - 1 / σ) c := by
  have hσ0 : 0 < σ := by linarith
  have hsh0 : (0 : ℝ) < sh := by linarith
  have hq0 : 0 < 1 - 1 / σ := by
    have : 1 / σ < 1 := by rw [div_lt_one hσ0]; exact hσ1
    linarith
  have hqh : 1 - 1 / σ ≤ 1 - 1 / (sh : ℝ) := by
    have : 1 / (sh : ℝ) ≤ 1 / σ := div_le_div_of_nonneg_left (by norm_num) hσ0 hσ
    linarith
  have hq1 : 1 - 1 / (sh : ℝ) ≤ 1 := by
    have : 0 ≤ 1 / (sh : ℝ) := by positivity
    linarith
  refine fin3_sound h heW heH hn1 hn2 hc1 hc2 ?_ ?_
  · unfold dnQ; push_cast; exact dn_le hq0 hqh hq1
  · unfold kcQ; push_cast; exact kc_le hq0 hqh hq1

theorem fin0_sound {xh jh cLh cJh d0 clo sh nhi nlo : ℚ}
    (h : fin0 xh jh cLh cJh d0 clo sh nhi nlo = true)
    {x j cL cJ D0 c σ n : ℝ} (hx1 : 1 ≤ x) (hx : x ≤ xh) (hj1 : 1 ≤ j) (hj : j ≤ jh)
    (hcL : cL ≤ cLh) (hcJ : cJ ≤ cJh) (hd0 : (0 : ℝ) < d0) (hD : (d0 : ℝ) ≤ D0)
    (hn1 : (nlo : ℝ) ≤ n) (hn2 : n ≤ nhi)
    (hc1 : (clo : ℝ) ≤ c) (hc2 : c ≤ 1) (hσ1 : 1 < σ) (hσ : σ ≤ sh) :
    Concl (stp (x * j) (x * cJ + cL) D0 (stp (x * j) (x * cJ + cL) D0
        (x ^ 2 + (x + 1) * cL / D0)))
      (stp (x * j) (x * cJ + cL) D0 (stp (x * j) (x * cJ + cL) D0
        (stp (x * j) (x * cJ + cL) D0 (stp (x * j) (x * cJ + cL) D0 1))))
      n (1 - 1 / σ) c := by
  simp only [fin0, fin1, Bool.and_eq_true, decide_eq_true_eq] at h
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
  refine fin2_sound h ?_ ?_ hn1 hn2 hc1 hc2 hσ1 hσ
  · simp only [stepHi_cast]; exact s2.1
  · simp only [stepHi_cast]; push_cast; exact t4.1

/-- `Refutes` with `(y, v)` explicit. -/
def RefG (u t w z y v : ℝ) : Prop :=
  Concl (stp (slope u w y * slope u w v) (slope u w y * icpt u w v y + icpt u w y v) (y * z)
      (stp (slope u w y * slope u w v) (slope u w y * icpt u w v y + icpt u w y v) (y * z)
        (slope u w y ^ 2 + (slope u w y + 1) * icpt u w y v / (y * z))))
    (stp (slope u w y * slope u w v) (slope u w y * icpt u w v y + icpt u w y v) (y * z)
      (stp (slope u w y * slope u w v) (slope u w y * icpt u w v y + icpt u w y v) (y * z)
        (stp (slope u w y * slope u w v) (slope u w y * icpt u w v y + icpt u w y v) (y * z)
          (stp (slope u w y * slope u w v) (slope u w y * icpt u w v y + icpt u w y v) (y * z)
            1))))
    (y * z / (3000 * (1 - w))) (1 - 1 / sig u t w)
    (((y - 3 * u) * v * z + 2 * v ^ 2 - u * (v - 1 + w)) / sig u t w ^ 2)

theorem main_sound {ul uh tl th wl wh zl zh yl yh vl vh : ℚ}
    (h : mainCheck ul uh tl th wl wh zl zh yl yh vl vh = true) {u t w z y v : ℝ}
    (hD : Dom u t w z)
    (hu1 : (ul : ℝ) ≤ u) (hu2 : u ≤ uh) (ht1 : (tl : ℝ) ≤ t) (ht2 : t ≤ th)
    (hw1 : (wl : ℝ) ≤ w) (hw2 : w ≤ wh) (hz1 : (zl : ℝ) ≤ z) (hz2 : z ≤ zh)
    (hy1 : (yl : ℝ) ≤ y) (hy2 : y ≤ yh) (hv1 : (vl : ℝ) ≤ v) (hv2 : v ≤ vh)
    (hyl : (1 : ℝ) ≤ yl) (hvl : (1 : ℝ) ≤ vl)
    (hc : ((y - 3 * u) * v * z + 2 * v ^ 2 - u * (v - 1 + w)) / sig u t w ^ 2 ≤ 1) :
    RefG u t w z y v := by
  simp only [mainCheck, icptOK, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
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
  -- numerator of c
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
  have hn1 : ((yl * zl / (3000 * (1 - wl)) : ℚ) : ℝ) ≤ y * z / (3000 * (1 - w)) := by
    push_cast
    push_cast at hDD
    exact div_mono hDD (by positivity) (by linarith) (by linarith)
  have hn2 : y * z / (3000 * (1 - w)) ≤ ((yh * zh / (3000 * (1 - wh)) : ℚ) : ℝ) := by
    push_cast
    have : y * z ≤ (yh : ℝ) * zh := mul_le_mul hy2 hz2 hz0.le (by linarith)
    exact div_mono this (by nlinarith) (by linarith) (by linarith)
  exact fin0_sound h (one_le_slope hyu hρ) hxx (one_le_slope hvu hρ) hjj hcL hcJ hd0 hDD
    hn1 hn2 hclo hc hσ1 hσ

theorem refutes_true {u t w z : ℝ} (h : RefG u t w z t 1) :
    Refutes 3000 (qBasic u t w) true u t w z := h

theorem refutes_false {u t w z : ℝ} (h : RefG u t w z 1 t) :
    Refutes 3000 (qBasic u t w) false u t w z := h

def InBox (b : Box) (u t w z : ℝ) : Prop :=
  (b.ul : ℝ) ≤ u ∧ u ≤ b.uh ∧ (b.tl : ℝ) ≤ t ∧ t ≤ b.th ∧
  (b.wl : ℝ) ≤ w ∧ w ≤ b.wh ∧ (b.zl : ℝ) ≤ z ∧ z ≤ b.zh

theorem checkBox_sound {side : Bool} {b : Box} (h : checkBox side b = true) {u t w z : ℝ}
    (hb : InBox b u t w z) (hD : Dom u t w z) (hc : cLow side u t w z ≤ 1) :
    Refutes 3000 (qBasic u t w) side u t w z := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := hb
  have hw : w ≤ ((if b.wh ≤ 1 - 4 * b.ul then b.wh else 1 - 4 * b.ul : ℚ) : ℝ) := by
    split_ifs
    · exact h6
    · push_cast; linarith [hD.w_u]
  have hz : ((if 2 - b.uh ≤ b.zl then b.zl else 2 - b.uh : ℚ) : ℝ) ≤ z := by
    split_ifs
    · exact h7
    · push_cast; linarith [hD.z_ge]
  unfold checkBox at h
  generalize (if b.wh ≤ 1 - 4 * b.ul then b.wh else 1 - 4 * b.ul : ℚ) = wh at h hw
  generalize (if 2 - b.uh ≤ b.zl then b.zl else 2 - b.uh : ℚ) = zl at h hz
  simp only [checkC, Bool.or_eq_true, decide_eq_true_eq] at h
  rcases h with (h | h) | h
  · exfalso
    have : (wh : ℝ) < b.wl := by exact_mod_cast h
    linarith
  · exfalso
    have : (b.zh : ℝ) < zl := by exact_mod_cast h
    linarith
  have htl : (1 : ℝ) ≤ b.tl := by
    cases side <;>
    · simp only [mainCheck, Bool.and_eq_true, decide_eq_true_eq, ite_true, Bool.false_eq_true,
        ite_false] at h
      exact_mod_cast h.1.1.1.1.2
  cases side
  · simp only [Bool.false_eq_true, ite_false] at h
    apply refutes_false
    exact main_sound h hD h1 h2 h3 h4 h5 hw hz h8 (by simp) (by simp) h3 h4 (by simp) htl hc
  · simp only [ite_true] at h
    apply refutes_true
    exact main_sound h hD h1 h2 h3 h4 h5 hw hz h8 h3 h4 (by simp) (by simp) htl (by simp) hc

theorem split_cover {b : Box} {u t w z : ℝ} (hb : InBox b u t w z) :
    InBox (splitL b) u t w z ∨ InBox (splitR b) u t w z := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := hb
  simp only [splitL, splitR]
  split_ifs
  · rcases le_total u (((b.ul + b.uh) / 2 : ℚ) : ℝ) with h | h
    · exact Or.inl ⟨h1, h, h3, h4, h5, h6, h7, h8⟩
    · exact Or.inr ⟨h, h2, h3, h4, h5, h6, h7, h8⟩
  · rcases le_total t (((b.tl + b.th) / 2 : ℚ) : ℝ) with h | h
    · exact Or.inl ⟨h1, h2, h3, h, h5, h6, h7, h8⟩
    · exact Or.inr ⟨h1, h2, h, h4, h5, h6, h7, h8⟩
  · rcases le_total w (((b.wl + b.wh) / 2 : ℚ) : ℝ) with h | h
    · exact Or.inl ⟨h1, h2, h3, h4, h5, h, h7, h8⟩
    · exact Or.inr ⟨h1, h2, h3, h4, h, h6, h7, h8⟩
  · rcases le_total z (((b.zl + b.zh) / 2 : ℚ) : ℝ) with h | h
    · exact Or.inl ⟨h1, h2, h3, h4, h5, h6, h7, h⟩
    · exact Or.inr ⟨h1, h2, h3, h4, h5, h6, h, h8⟩

theorem cover_sound {side : Bool} : ∀ (n : ℕ) (b : Box), cover side n b = true →
    ∀ {u t w z : ℝ}, InBox b u t w z → Dom u t w z → cLow side u t w z ≤ 1 →
      Refutes 3000 (qBasic u t w) side u t w z
  | 0, b, h, u, t, w, z, hb, hD, hc => checkBox_sound h hb hD hc
  | n + 1, b, h, u, t, w, z, hb, hD, hc => by
    simp only [cover, Bool.or_eq_true, Bool.and_eq_true] at h
    rcases h with h | ⟨hl, hr⟩
    · exact checkBox_sound h hb hD hc
    · rcases split_cover hb with h' | h'
      · exact cover_sound n _ hl h' hD hc
      · exact cover_sound n _ hr h' hD hc

theorem root_mem {u t w z : ℝ} (hD : Dom u t w z) : InBox root u t w z := by
  obtain ⟨hu0, hu4, ht1, ht2, hw0, hw23, hwu, hzge, hzle⟩ := hD
  have hz9 : z ≤ 9 := by
    unfold sig at hzle
    have hs : (2 + t - w - 3 * u) ^ 2 ≤ (2 + t) ^ 2 := by
      apply pow_le_pow_left₀ <;> linarith
    nlinarith
  simp only [InBox, root]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num <;> linarith

/-- The certificate computation, evaluated by the kernel. -/
theorem cover_root : cover true 40 root = true ∧ cover false 40 root = true := by
  constructor <;> decide +kernel

theorem certBasic3000 : CertBasic3000 := by
  intro side u t w z hD hc
  cases side
  · exact cover_sound 40 root cover_root.2 (root_mem hD) hD hc
  · exact cover_sound 40 root cover_root.1 (root_mem hD) hD hc

end LowDensity.Cert

#print axioms LowDensity.Cert.certBasic3000
