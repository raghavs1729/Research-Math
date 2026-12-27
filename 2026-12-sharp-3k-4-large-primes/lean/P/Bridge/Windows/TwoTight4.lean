import P.Bridge.Windows.TwoTight3

/-!
# "At least two tight sides", `c < 1/2`: Steps 2–4 on the translated configuration

`TTData`: translated cores `X, Y` (tight, over `[0,1/2]`), `Z` (over `[0,c]`, `c < 1/2`), translated
traces, the forbidden point `q` (`t = θ q`), and the six avoidance relations
`q - (a + b) ∉ int (third)` (`a` in a trace, `b` in a core). Results: Step 1 for `X` and `Y`; the
comparison counts are exact; motions give dense projections of `int Y` on `(0,1/2)` and of `int Z` on
`(0,c)`; hence `q - K_X` misses the band over `(t, t+1/2)` and `q - K_Z` the band over `(t, t+1-c)`.
-/

open Set MeasureTheory Topology Filter
open scoped Pointwise

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace BridgePlan.Windows

local notation "𝕋" => UnitAddCircle

variable {F : FailSeq} {hG : GoodLimit F} {χ : ContinuousAddMonoidHom Amb 𝕋}

/-- The translated configuration with two tight sides. -/
structure TTData (hG : GoodLimit F) (χ : ContinuousAddMonoidHom Amb 𝕋) (X Y Z KX KY KZ : Set Amb)
    (uX uY uZ q : Amb) (c : ℝ) : Prop where
  surj : ∀ y : 𝕋, ∃ g ∈ hG.L.G, χ g = y
  XG : X ⊆ hG.L.G
  YG : Y ⊆ hG.L.G
  ZG : Z ⊆ hG.L.G
  Xcl : IsClosed X
  Ycl : IsClosed Y
  Zcl : IsClosed Z
  Xreg : X ⊆ closure (gint hG.L.G X)
  Yreg : Y ⊆ closure (gint hG.L.G Y)
  Zreg : Z ⊆ closure (gint hG.L.G Z)
  Xnull : (hG.L.μ : Measure Amb) (X \ gint hG.L.G X) = 0
  Ynull : (hG.L.μ : Measure Amb) (Y \ gint hG.L.G Y) = 0
  Znull : (hG.L.μ : Measure Amb) (Z \ gint hG.L.G Z) = 0
  Xmass : Measure.real (hG.L.μ : Measure Amb) X = 1 / 4
  Ymass : Measure.real (hG.L.μ : Measure Amb) Y = 1 / 4
  Zmass : Measure.real (hG.L.μ : Measure Amb) Z = 1 / 4
  XK : X ⊆ KX
  YK : Y ⊆ KY
  ZK : Z ⊆ KZ
  Xband : ∀ x ∈ X, theta χ x ∈ Icc 0 (1 / 2)
  Yband : ∀ x ∈ Y, theta χ x ∈ Icc 0 (1 / 2)
  Zband : ∀ x ∈ Z, theta χ x ∈ Icc 0 c
  c0 : 0 ≤ c
  c2 : c < 1 / 2
  X0 : (0 : Amb) ∈ X
  Y0 : (0 : Amb) ∈ Y
  Z0 : (0 : Amb) ∈ Z
  uXX : uX ∈ X
  uXθ : theta χ uX = 1 / 2
  uYY : uY ∈ Y
  uYθ : theta χ uY = 1 / 2
  uZZ : uZ ∈ Z
  uZθ : theta χ uZ = c
  qG : q ∈ hG.L.G
  TXY : ∀ a ∈ KX, ∀ b ∈ Y, q - (a + b) ∉ gint hG.L.G Z
  TYX : ∀ a ∈ KY, ∀ b ∈ X, q - (a + b) ∉ gint hG.L.G Z
  TZY : ∀ a ∈ KZ, ∀ b ∈ Y, q - (a + b) ∉ gint hG.L.G X

namespace TTData

variable {X Y Z KX KY KZ : Set Amb} {uX uY uZ q : Amb} {c : ℝ}
  (D : TTData hG χ X Y Z KX KY KZ uX uY uZ q c)
include D

lemma gXb : gint hG.L.G X ⊆ theta χ ⁻¹' Ioo 0 (1 / 2) := gint_band' D.surj le_rfl D.Xband
lemma gYb : gint hG.L.G Y ⊆ theta χ ⁻¹' Ioo 0 (1 / 2) := gint_band' D.surj le_rfl D.Yband

lemma gZm : Measure.real (hG.L.μ : Measure Amb) (gint hG.L.G Z) = 1 / 4 := by
  have h := hm_gint hG (χ := χ) D.Zcl.measurableSet D.Znull univ
  unfold hm at h; simp only [preimage_univ, univ_inter] at h
  rw [h, D.Zmass]

/-- Step 1 for `X` and `Y`. -/
lemma step1 : theta χ q ≤ c ∧
    (∀ p ∈ hG.L.G, theta χ p ∈ Icc (theta χ q) (theta χ q + 1 / 2 - c) → p ∈ X) ∧
    (∀ p ∈ hG.L.G, theta χ p ∈ Icc (theta χ q) (theta χ q + 1 / 2 - c) → p ∈ Y) := by
  have sm : ∀ {R : Set Amb}, (0 : Amb) ∈ R → R ⊆ closure (gint hG.L.G R) →
      gint hG.L.G R ⊆ theta χ ⁻¹' Ioo 0 (1 / 2) → ∀ ε > 0, ∃ y ∈ R, theta χ y ∈ Ioo 0 ε :=
    fun h0 hcl hb ε hε => by
      obtain ⟨y, hy, hyθ⟩ := small_int D.surj h0 hcl hb hε; exact ⟨y, gint_subset hy, hyθ⟩
  have bg : ∀ {R : Set Amb} {u : Amb}, u ∈ R → theta χ u = 1 / 2 → R ⊆ closure (gint hG.L.G R) →
      gint hG.L.G R ⊆ theta χ ⁻¹' Ioo 0 (1 / 2) →
      ∀ ε > 0, ∃ y ∈ R, theta χ y ∈ Ioo (1 / 2 - ε) (1 / 2) :=
    fun hu huθ hcl hb ε hε => by
      obtain ⟨y, hy, hyθ⟩ := near_half hG D.surj hu huθ hcl hb hε; exact ⟨y, gint_subset hy, hyθ⟩
  obtain ⟨htc, hX⟩ := step1_tt hG D.surj D.XG D.Xcl D.Xmass D.Xband D.Y0 D.uYY (D.YG D.uYY) D.uYθ
    (sm D.Y0 D.Yreg D.gYb) (bg D.uYY D.uYθ D.Yreg D.gYb) D.YG D.Zcl D.gZm D.Zband D.c0 D.c2 D.qG
    (fun a ha b hb => D.TXY a (D.XK ha) b hb)
  obtain ⟨-, hY⟩ := step1_tt hG D.surj D.YG D.Ycl D.Ymass D.Yband D.X0 D.uXX (D.XG D.uXX) D.uXθ
    (sm D.X0 D.Xreg D.gXb) (bg D.uXX D.uXθ D.Xreg D.gXb) D.XG D.Zcl D.gZm D.Zband D.c0 D.c2 D.qG
    (fun a ha b hb => D.TYX a (D.YK ha) b hb)
  exact ⟨htc, hX, hY⟩

lemma c4 : 1 / 4 ≤ c := by
  have h1 : Measure.real (hG.L.μ : Measure Amb) Z ≤ Measure.real (hG.L.μ : Measure Amb) (theta χ ⁻¹' Icc 0 c) :=
    measureReal_mono (fun x hx => D.Zband x hx) (measure_ne_top _ _)
  rw [measureReal_theta_Icc hG D.surj le_rfl (by linarith [D.c2]), D.Zmass, sub_zero] at h1
  rcases le_total c 0 with h | h
  · rw [max_eq_right h] at h1; linarith
  · rw [max_eq_left h] at h1; exact h1

lemma θq2 : theta χ q < 1 / 2 := lt_of_le_of_lt D.step1.1 D.c2

lemma θqu {u : Amb} (hu : theta χ u = 1 / 2) : theta χ (q - u) = theta χ q + 1 / 2 := by
  rcases theta_sub' (χ := χ) q u with ⟨h, e⟩ | ⟨h, e⟩
  · rw [hu] at h; linarith [D.θq2]
  · rw [e, hu]; ring

/-- The masses of a tight set with full middle band. -/
lemma tight_masses {P : Set Amb} (hPcl : IsClosed P) (hPm : Measure.real (hG.L.μ : Measure Amb) P = 1 / 4)
    (hPb : ∀ x ∈ P, theta χ x ∈ Icc 0 (1 / 2))
    (hmid : ∀ p ∈ hG.L.G, theta χ p ∈ Icc (theta χ q) (theta χ q + 1 / 2 - c) → p ∈ P) :
    hm hG χ P (Icc 0 (theta χ q)) + hm hG χ P (Icc (theta χ q + 1 / 2 - c) (1 / 2)) = c - 1 / 4 := by
  set t := theta χ q
  have ht0 := theta_nonneg χ q
  have htc := D.step1.1
  have hc2 := D.c2
  have htot : hm hG χ P (Icc 0 (1 / 2)) = 1 / 4 := by
    unfold hm; rw [inter_eq_right.2 (fun x hx => hPb x hx), hPm]
  have s1 := hm_Icc_split hG D.surj P hPcl.measurableSet (a := 0) (b := t) (c := 1 / 2) ht0 (by linarith)
  have s2 := hm_Icc_split hG D.surj P hPcl.measurableSet (a := t) (b := t + 1 / 2 - c) (c := 1 / 2)
    (by linarith) (by linarith)
  have hmid' : hm hG χ P (Icc t (t + 1 / 2 - c)) = 1 / 2 - c := by
    apply le_antisymm
    · have := hm_le_len' hG D.surj P (a := t) (b := t + 1 / 2 - c) ht0 (by linarith) (by linarith)
      linarith
    · have h1 := measureReal_theta_Icc hG D.surj (a := t) (b := t + 1 / 2 - c) ht0 (by linarith)
      rw [max_eq_left (by linarith)] at h1
      have h2 : Measure.real (hG.L.μ : Measure Amb) (theta χ ⁻¹' Icc t (t + 1 / 2 - c) ∩ hG.L.G) ≤
          hm hG χ P (Icc t (t + 1 / 2 - c)) :=
        measureReal_mono (fun x hx => ⟨hx.1, hmid x hx.2 hx.1⟩) (measure_ne_top _ _)
      rw [measureReal_def, measure_inter_G hG, ← measureReal_def, h1] at h2
      linarith
  linarith

/-- **The comparison counts are exact.** -/
lemma counts :
    hm hG χ Y (Icc 0 (theta χ q)) + hm hG χ (gint hG.L.G Z) (Icc 0 (theta χ q)) = theta χ q ∧
    hm hG χ Y (Icc (theta χ q + 1 / 2 - c) (1 / 2)) + hm hG χ (gint hG.L.G Z) (Icc (theta χ q) c) =
      c - theta χ q ∧
    hm hG χ Z (Icc 0 (theta χ q)) + hm hG χ (gint hG.L.G X) (Icc 0 (theta χ q)) = theta χ q ∧
    hm hG χ Z (Icc (theta χ q) c) + hm hG χ (gint hG.L.G X) (Icc (theta χ q + 1 / 2 - c) (1 / 2)) =
      c - theta χ q := by
  set t := theta χ q with ht
  have ht0 := theta_nonneg χ q
  obtain ⟨htc, hXm, hYm⟩ := D.step1
  have hc2 := D.c2
  have huX := D.θqu D.uXθ
  have huY := D.θqu D.uYθ
  have hqXG : q - uX ∈ hG.L.G := hG.L.G.sub_mem D.qG (D.XG D.uXX)
  have hqYG : q - uY ∈ hG.L.G := hG.L.G.sub_mem D.qG (D.YG D.uYY)
  -- the four inequalities
  have l1 := exact_le hG D.surj D.Ycl.measurableSet D.qG (P₂ := Z) (a := 0) (b := t) le_rfl ht0 le_rfl
    (fun y hy => by simpa using D.TYX y (D.YK hy) 0 D.X0)
  rw [sub_self, sub_zero] at l1
  have u1 := exact_le hG D.surj D.Ycl.measurableSet hqXG (P₂ := Z) (a := t + 1 / 2 - c) (b := 1 / 2)
    (by linarith) (by linarith) (by rw [huX]; linarith)
    (fun y hy => by rw [sub_sub, add_comm uX y]; exact D.TYX y (D.YK hy) uX D.uXX)
  rw [huX, show t + 1 / 2 - 1 / 2 = t by ring, show t + 1 / 2 - (t + 1 / 2 - c) = c by ring] at u1
  have l2 := exact_le hG D.surj D.Zcl.measurableSet D.qG (P₂ := X) (a := 0) (b := t) le_rfl ht0 le_rfl
    (fun z hz => by simpa using D.TZY z (D.ZK hz) 0 D.Y0)
  rw [sub_self, sub_zero] at l2
  have u2 := exact_le hG D.surj D.Zcl.measurableSet hqYG (P₂ := X) (a := t) (b := c)
    ht0 htc (by rw [huY]; linarith)
    (fun z hz => by rw [sub_sub, add_comm uY z]; exact D.TZY z (D.ZK hz) uY D.uYY)
  rw [huY, show t + 1 / 2 - c = t + 1 / 2 - c by ring, show t + 1 / 2 - t = 1 / 2 by ring] at u2
  -- totals
  have mY := D.tight_masses D.Ycl D.Ymass D.Yband hYm
  have mX := D.tight_masses D.Xcl D.Xmass D.Xband hXm
  have gX1 := hm_gint hG (χ := χ) D.Xcl.measurableSet D.Xnull (Icc 0 t)
  have gX2 := hm_gint hG (χ := χ) D.Xcl.measurableSet D.Xnull (Icc (t + 1 / 2 - c) (1 / 2))
  have hZt : hm hG χ (gint hG.L.G Z) (Icc 0 c) = 1 / 4 := by
    rw [hm_gint hG D.Zcl.measurableSet D.Znull]
    unfold hm; rw [inter_eq_right.2 (fun x hx => D.Zband x hx), D.Zmass]
  have hZt' : hm hG χ Z (Icc 0 c) = 1 / 4 := by
    unfold hm; rw [inter_eq_right.2 (fun x hx => D.Zband x hx), D.Zmass]
  have sZ := hm_Icc_split hG D.surj (gint hG.L.G Z) (measurableSet_gint hG.L.closed)
    (a := 0) (b := t) (c := c) ht0 htc
  have sZ' := hm_Icc_split hG D.surj Z D.Zcl.measurableSet (a := 0) (b := t) (c := c) ht0 htc
  refine ⟨by linarith, by linarith, by linarith, by linarith⟩

omit D in
/-- A point of `P` over an open interval gives an interior point over it. -/
lemma int_near {P : Set Amb} (hPcl : P ⊆ closure (gint hG.L.G P)) {p : Amb} (hp : p ∈ P)
    {α β : ℝ} (hα : 0 ≤ α) (hβ : β ≤ 1) (hpθ : theta χ p ∈ Ioo α β) :
    ∃ y ∈ gint hG.L.G P, theta χ y ∈ Ioo α β := by
  have hV : IsOpen (theta χ ⁻¹' Ioo α β) := isOpen_theta_preimage χ
    (fun s (hs : s ∈ Ioo α β) => ⟨by linarith [hs.1], by linarith [hs.2]⟩) isOpen_Ioo
  obtain ⟨y, hyV, hy⟩ := mem_closure_iff.1 (hPcl hp) _ hV hpθ
  exact ⟨y, hy, hyV⟩

/-- Motions: multiples of a point of small phase stay in a set with an additive motion. -/
lemma motion_up {P : Set Amb} {y : Amb} (hyG : y ∈ hG.L.G) {w t : ℝ} (hw : theta χ y = w) (hw0 : 0 < w)
    (ht1 : t ≤ 1) (h0 : (0 : Amb) ∈ P)
    (hstep : ∀ z ∈ P, theta χ (z + y) ∈ Ioo 0 t → z + y ∈ P) :
    ∀ n : ℕ, n * w < t → n • y ∈ P ∧ theta χ (n • y) = n * w := by
  intro n
  induction n with
  | zero => intro _; simp [h0, theta_zero]
  | succ n ih =>
    intro hn
    have hn' : (n : ℝ) * w < t := by push_cast at hn; linarith
    obtain ⟨hP, hθ⟩ := ih hn'
    have hθ' : theta χ (n • y + y) = (n + 1) * w := by
      rw [theta_add χ (by rw [hθ, hw]; push_cast at hn; linarith), hθ, hw]; ring
    rw [succ_nsmul]
    refine ⟨hstep _ hP ⟨by rw [hθ']; positivity, by rw [hθ']; push_cast at hn; linarith⟩, ?_⟩
    rw [hθ']; push_cast; ring

omit D in
lemma motion_down {P : Set Amb} {g u : Amb} {w t c' : ℝ} (hw : theta χ g = w) (hw0 : 0 < w)
    (hu : u ∈ P) (huθ : theta χ u = c') (ht0 : 0 ≤ t)
    (hstep : ∀ z ∈ P, theta χ z ≤ c' → theta χ (z - g) ∈ Ioo t c' → z - g ∈ P) :
    ∀ n : ℕ, t < c' - n * w → u - n • g ∈ P ∧ theta χ (u - n • g) = c' - n * w := by
  intro n
  induction n with
  | zero => intro _; simp [hu, huθ]
  | succ n ih =>
    intro hn
    have hn' : t < c' - n * w := by push_cast at hn; linarith
    obtain ⟨hP, hθ⟩ := ih hn'
    have hθ' : theta χ (u - n • g - g) = c' - (n + 1) * w := by
      rw [theta_sub χ (by rw [hθ, hw]; push_cast at hn; linarith), hθ, hw]; ring
    have he : u - (n + 1) • g = u - n • g - g := by rw [succ_nsmul]; abel
    rw [he]
    refine ⟨hstep _ hP (by rw [hθ]; nlinarith) ⟨by rw [hθ']; push_cast at hn; linarith,
      by rw [hθ']; nlinarith⟩, ?_⟩
    rw [hθ']; push_cast; ring

/-- **Dense projection of `int Z`** on `(0,c)`. -/
lemma densZ {α β : ℝ} (hα : 0 ≤ α) (hαβ : α < β) (hβ : β ≤ c) :
    ∃ z ∈ gint hG.L.G Z, theta χ z ∈ Ioo α β := by
  set t := theta χ q with ht
  have ht0 := theta_nonneg χ q
  obtain ⟨htc, hXm, hYm⟩ := D.step1
  have hc2 := D.c2
  obtain ⟨eYl, eYu, eZl, eZu⟩ := D.counts
  suffices h : ∃ z ∈ Z, theta χ z ∈ Ioo α β by
    obtain ⟨z, hz, hzθ⟩ := h
    exact int_near D.Zreg hz hα (by linarith) hzθ
  by_cases hαt : α < t
  · -- lower part: motions by small points of `Y`
    set β' := min β t
    have hβ' : α < β' := lt_min hαβ hαt
    obtain ⟨y, hy, hyθ⟩ := small_int D.surj D.Y0 D.Yreg D.gYb (ε := β' - α) (by linarith)
    have hyY := gint_subset hy
    have hfill := exact_fill hG D.surj D.Zcl D.Xcl D.qG (a := 0) (b := t) le_rfl (by linarith) le_rfl
      (fun z hz => by simpa using D.TZY z (D.ZK hz) 0 D.Y0) (by rw [sub_self, sub_zero]; linarith)
    have hmo := D.motion_up (P := Z) (D.YG hyY) rfl hyθ.1 (by linarith) D.Z0
      (fun z hz hzθ => hfill _ (hG.L.G.add_mem (D.ZG hz) (D.YG hyY)) hzθ (D.TZY z (D.ZK hz) y hyY))
    set w := theta χ y
    set n := ⌊α / w⌋₊ + 1
    have hn1 : α < n * w := by
      have := Nat.lt_floor_add_one (α / w)
      rw [div_lt_iff₀ hyθ.1] at this; push_cast [n]; linarith
    have hn2 : (n : ℝ) * w < β' := by
      have := Nat.floor_le (div_nonneg hα hyθ.1.le)
      rw [le_div_iff₀ hyθ.1] at this; push_cast [n]
      have : β' - α > w := hyθ.2; nlinarith
    obtain ⟨hz, hzθ⟩ := hmo n (lt_of_lt_of_le hn2 (min_le_right _ _))
    exact ⟨_, hz, by rw [hzθ]; exact ⟨hn1, lt_of_lt_of_le hn2 (min_le_left _ _)⟩⟩
  · -- upper part: motions down from `u_Z`
    push_neg at hαt
    obtain ⟨y', hy', hy'θ⟩ := near_half hG D.surj D.uYY D.uYθ D.Yreg D.gYb (ε := β - α) (by linarith)
    have hy'Y := gint_subset hy'
    set g' := uY - y'
    have hg'θ : theta χ g' = 1 / 2 - theta χ y' := by
      rw [theta_sub χ (by rw [D.uYθ]; exact hy'θ.2.le), D.uYθ]
    have hqY := D.θqu D.uYθ
    have hfill := exact_fill hG D.surj D.Zcl D.Xcl (hG.L.G.sub_mem D.qG (D.YG D.uYY)) (a := t) (b := c)
      ht0 (by linarith) (by rw [hqY]; linarith)
      (fun z hz => by rw [sub_sub, add_comm uY z]; exact D.TZY z (D.ZK hz) uY D.uYY)
      (by rw [hqY, show t + 1 / 2 - t = 1 / 2 by ring]; linarith)
    have hmo := motion_down (P := Z) hg'θ (by linarith [hy'θ.2]) D.uZZ D.uZθ ht0
      (fun z hz _ hzθ => hfill _ (hG.L.G.sub_mem (D.ZG hz)
        (hG.L.G.sub_mem (D.YG D.uYY) (D.YG hy'Y))) hzθ (by
          rw [show q - uY - (z - g') = q - (z + y') by simp only [g']; abel]
          exact D.TZY z (D.ZK hz) y' hy'Y))
    set w := 1 / 2 - theta χ y' with hwdef
    have hw0 : 0 < w := by linarith [hy'θ.2]
    have hwl : w < β - α := by linarith [hy'θ.1]
    set n := ⌊(c - β) / w⌋₊ + 1
    have hn1 : c - β < n * w := by
      have := Nat.lt_floor_add_one ((c - β) / w)
      rw [div_lt_iff₀ hw0] at this; push_cast [n]; linarith
    have hn2 : (n : ℝ) * w < c - α := by
      have := Nat.floor_le (div_nonneg (by linarith : (0:ℝ) ≤ c - β) hw0.le)
      rw [le_div_iff₀ hw0] at this; push_cast [n]; nlinarith
    obtain ⟨hz, hzθ⟩ := hmo n (by linarith)
    exact ⟨_, hz, by rw [hzθ]; exact ⟨by linarith, by linarith⟩⟩

/-- **Dense projection of `int Y`** on `(0,1/2)`. -/
lemma densY {α β : ℝ} (hα : 0 ≤ α) (hαβ : α < β) (hβ : β ≤ 1 / 2) :
    ∃ y ∈ gint hG.L.G Y, theta χ y ∈ Ioo α β := by
  set t := theta χ q with ht
  have ht0 := theta_nonneg χ q
  obtain ⟨htc, hXm, hYm⟩ := D.step1
  have hc2 := D.c2
  obtain ⟨eYl, eYu, eZl, eZu⟩ := D.counts
  suffices h : ∃ y ∈ Y, theta χ y ∈ Ioo α β by
    obtain ⟨y, hy, hyθ⟩ := h
    exact int_near D.Yreg hy hα (by linarith) hyθ
  by_cases hαt : α < t
  · set β' := min β t
    have hβ' : α < β' := lt_min hαβ hαt
    obtain ⟨x, hx, hxθ⟩ := small_int D.surj D.X0 D.Xreg D.gXb (ε := β' - α) (by linarith)
    have hxX := gint_subset hx
    have hfill := exact_fill hG D.surj D.Ycl D.Zcl D.qG (a := 0) (b := t) le_rfl (by linarith) le_rfl
      (fun y hy => by simpa using D.TYX y (D.YK hy) 0 D.X0) (by rw [sub_self, sub_zero]; linarith)
    have hmo := D.motion_up (P := Y) (D.XG hxX) rfl hxθ.1 (by linarith) D.Y0
      (fun y hy hyθ => hfill _ (hG.L.G.add_mem (D.YG hy) (D.XG hxX)) hyθ (D.TYX y (D.YK hy) x hxX))
    set w := theta χ x
    set n := ⌊α / w⌋₊ + 1
    have hn1 : α < n * w := by
      have := Nat.lt_floor_add_one (α / w)
      rw [div_lt_iff₀ hxθ.1] at this; push_cast [n]; linarith
    have hn2 : (n : ℝ) * w < β' := by
      have := Nat.floor_le (div_nonneg hα hxθ.1.le)
      rw [le_div_iff₀ hxθ.1] at this; push_cast [n]
      have : β' - α > w := hxθ.2; nlinarith
    obtain ⟨hy, hyθ⟩ := hmo n (lt_of_lt_of_le hn2 (min_le_right _ _))
    exact ⟨_, hy, by rw [hyθ]; exact ⟨hn1, lt_of_lt_of_le hn2 (min_le_left _ _)⟩⟩
  push_neg at hαt
  by_cases hβm : β ≤ t + 1 / 2 - c
  · -- the full middle band
    obtain ⟨p, hp, hpθ⟩ := D.surj ((((α + β) / 2 : ℝ) : ℝ) : 𝕋)
    have hpθ' : theta χ p = (α + β) / 2 := theta_eq_of_chi χ (by linarith) (by linarith) hpθ
    exact ⟨p, hYm p hp (by rw [hpθ']; exact ⟨by linarith, by linarith⟩), by
      rw [hpθ']; exact ⟨by linarith, by linarith⟩⟩
  · -- upper part: motions down from `u_Y`
    push_neg at hβm
    set α' := max α (t + 1 / 2 - c)
    have hα' : α' < β := max_lt hαβ hβm
    have hα'1 := le_max_left α (t + 1 / 2 - c)
    have hα'2 := le_max_right α (t + 1 / 2 - c)
    obtain ⟨x', hx', hx'θ⟩ := near_half hG D.surj D.uXX D.uXθ D.Xreg D.gXb (ε := β - α') (by linarith)
    have hx'X := gint_subset hx'
    set g' := uX - x'
    have hg'θ : theta χ g' = 1 / 2 - theta χ x' := by
      rw [theta_sub χ (by rw [D.uXθ]; exact hx'θ.2.le), D.uXθ]
    have hqX := D.θqu D.uXθ
    have hfill := exact_fill hG D.surj D.Ycl D.Zcl (hG.L.G.sub_mem D.qG (D.XG D.uXX))
      (a := t + 1 / 2 - c) (b := 1 / 2) (by linarith) (by linarith) (by rw [hqX]; linarith)
      (fun y hy => by rw [sub_sub, add_comm uX y]; exact D.TYX y (D.YK hy) uX D.uXX)
      (by rw [hqX, show t + 1 / 2 - 1 / 2 = t by ring, show t + 1 / 2 - (t + 1 / 2 - c) = c by ring];
          linarith)
    have hmo := motion_down (P := Y) hg'θ (by linarith [hx'θ.2]) D.uYY D.uYθ (t := t + 1 / 2 - c)
      (by linarith)
      (fun y hy _ hyθ => hfill _ (hG.L.G.sub_mem (D.YG hy)
        (hG.L.G.sub_mem (D.XG D.uXX) (D.XG hx'X))) hyθ (by
          rw [show q - uX - (y - g') = q - (y + x') by simp only [g']; abel]
          exact D.TYX y (D.YK hy) x' hx'X))
    set w := 1 / 2 - theta χ x' with hwdef
    have hw0 : 0 < w := by linarith [hx'θ.2]
    have hwl : w < β - α' := by linarith [hx'θ.1]
    set n := ⌊(1 / 2 - β) / w⌋₊ + 1
    have hn1 : 1 / 2 - β < n * w := by
      have := Nat.lt_floor_add_one ((1 / 2 - β) / w)
      rw [div_lt_iff₀ hw0] at this; push_cast [n]; linarith
    have hn2 : (n : ℝ) * w < 1 / 2 - α' := by
      have := Nat.floor_le (div_nonneg (by linarith : (0:ℝ) ≤ 1 / 2 - β) hw0.le)
      rw [le_div_iff₀ hw0] at this; push_cast [n]; nlinarith
    obtain ⟨hy, hyθ⟩ := hmo n (by linarith)
    exact ⟨_, hy, by rw [hyθ]; exact ⟨by linarith, by linarith⟩⟩

/-- **Window of `K_X`**: `q - K_X` misses the band over `(t, t + 1/2)`. -/
lemma winX {κ : Amb} (hκ : κ ∈ KX) (hκG : κ ∈ hG.L.G) :
    theta χ (q - κ) ∉ Ioo (theta χ q) (theta χ q + 1 / 2) := by
  set t := theta χ q
  have ht0 := theta_nonneg χ q
  have hc4 := D.c4
  obtain ⟨htc, hXm, hYm⟩ := D.step1
  have hc2 := D.c2
  intro hφ
  set φ := theta χ (q - κ)
  obtain ⟨z, hz, hzθ⟩ := D.densZ (α := max 0 (φ - t - 1 / 2 + c)) (β := min (φ - t) c)
    (le_max_left _ _) (by apply max_lt <;> apply lt_min <;> linarith [hφ.1, hφ.2]) (min_le_right _ _)
  have hz1 := lt_of_le_of_lt (le_max_left _ _) hzθ.1
  have hz2 := lt_of_le_of_lt (le_max_right _ _) hzθ.1
  have hz3 := lt_of_lt_of_le hzθ.2 (min_le_left _ _)
  have hy : q - κ - z ∈ Y := by
    apply hYm _ (hG.L.G.sub_mem (hG.L.G.sub_mem D.qG hκG) (gint_subset_G hz))
    rw [theta_sub χ (by linarith)]; exact ⟨by linarith, by linarith⟩
  apply D.TXY κ hκ _ hy
  rw [show q - (κ + (q - κ - z)) = z by abel]; exact hz

/-- **Window of `K_Z`**: `q - K_Z` misses the band over `(t, t + 1 - c)`. -/
lemma winZ {κ : Amb} (hκ : κ ∈ KZ) (hκG : κ ∈ hG.L.G) :
    theta χ (q - κ) ∉ Ioo (theta χ q) (theta χ q + 1 - c) := by
  set t := theta χ q
  have ht0 := theta_nonneg χ q
  have hc4 := D.c4
  obtain ⟨htc, hXm, hYm⟩ := D.step1
  have hc2 := D.c2
  intro hφ
  set φ := theta χ (q - κ)
  obtain ⟨y, hy, hyθ⟩ := D.densY (α := max 0 (φ - t - 1 / 2 + c)) (β := min (φ - t) (1 / 2))
    (le_max_left _ _) (by apply max_lt <;> apply lt_min <;> linarith [hφ.1, hφ.2]) (min_le_right _ _)
  have hy1 := lt_of_le_of_lt (le_max_left _ _) hyθ.1
  have hy2 := lt_of_le_of_lt (le_max_right _ _) hyθ.1
  have hy3 := lt_of_lt_of_le hyθ.2 (min_le_left _ _)
  have hx : q - κ - y ∈ gint hG.L.G X := by
    apply gint_of_band (P := X) (a := t) (b := t + 1 / 2 - c) (theta_nonneg χ q) (by linarith) hXm
      _ (hG.L.G.sub_mem (hG.L.G.sub_mem D.qG hκG) (gint_subset_G hy))
    rw [theta_sub χ (by linarith)]; exact ⟨by linarith, by linarith⟩
  apply D.TZY κ hκ _ (gint_subset hy)
  rw [show q - (κ + y) = q - κ - y by abel]; exact hx

end TTData

end BridgePlan.Windows
