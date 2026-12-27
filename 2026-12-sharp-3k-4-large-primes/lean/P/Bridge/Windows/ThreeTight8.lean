import P.Bridge.Windows.ThreeTight7

/-!
# Three tight cores: slices of the lower part (w5 Steps 7–8, first half)

For `t = θq ≤ 1/2` (`masses_low`, `low_iff'`, `lower_eq'`, `motion_low'`: the lower-part facts of
ThreeTight1–2 for `t ≤ 1/2`). With a constant lower profile (`Lc`): every phase of `(0,t)` is attained
by `X` (`phase_mem`); slice masses `ϑ(g) = haarH H (fibre H g X)` are nondecreasing in the phase
(`slice_mono`) and hence equal to `1/2` at every phase of `(0,t)` (`slice_half`, by `cmp_ge`/`cmp_le`).
-/

open Set MeasureTheory Topology Filter
open scoped Pointwise ENNReal

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace BridgePlan.Windows

local notation "𝕋" => UnitAddCircle

variable {F : FailSeq} {hG : GoodLimit F} {χ : ContinuousAddMonoidHom Amb 𝕋}

attribute [local instance] compact_kerIn

lemma volume_lt_top_of_sub {E : Set ℝ} (hE01 : E ⊆ Ico 0 1) : volume E < ⊤ :=
  (measure_mono hE01).trans_lt (by simp)

/-- Lower comparison, real form. -/
lemma cmp_ge_real (hsurj : ∀ y : 𝕋, ∃ g ∈ hG.L.G, χ g = y) {A : Set Amb} (hA : MeasurableSet A)
    {E : Set ℝ} (hE : MeasurableSet E) (hE01 : E ⊆ Ico 0 1) {r : ℝ} (hr : 0 ≤ r)
    (hc : ∀ g ∈ hG.L.G, theta χ g ∈ E →
      ENNReal.ofReal r ≤ haarH (kerIn hG.L.G χ) (fibre (kerIn hG.L.G χ) g A)) :
    r * volume.real E ≤ Measure.real (hG.L.μ : Measure Amb) (A ∩ theta χ ⁻¹' E) := by
  have h := cmp_ge hA hE hc
  rw [measure_theta hG hsurj hE, inter_eq_left.2 hE01] at h
  have := ENNReal.toReal_mono (measure_ne_top _ _) h
  rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal hr] at this

/-- Upper comparison, real form. -/
lemma cmp_le_real (hsurj : ∀ y : 𝕋, ∃ g ∈ hG.L.G, χ g = y) {A : Set Amb} (hA : MeasurableSet A)
    {E : Set ℝ} (hE : MeasurableSet E) (hE01 : E ⊆ Ico 0 1) {r : ℝ} (hr : 0 ≤ r)
    (hc : ∀ g ∈ hG.L.G, theta χ g ∈ E →
      haarH (kerIn hG.L.G χ) (fibre (kerIn hG.L.G χ) g A) ≤ ENNReal.ofReal r) :
    Measure.real (hG.L.μ : Measure Amb) (A ∩ theta χ ⁻¹' E) ≤ r * volume.real E := by
  have h := cmp_le hA hE hc
  rw [measure_theta hG hsurj hE, inter_eq_left.2 hE01] at h
  have := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    (volume_lt_top_of_sub hE01).ne) h
  rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal hr] at this

/-- Points of `G` with equal phases differ by an element of `H`. -/
lemma mem_kerIn_of_theta {a b : Amb} (ha : a ∈ hG.L.G) (hb : b ∈ hG.L.G) (h : theta χ a = theta χ b) :
    a - b ∈ kerIn hG.L.G χ := by
  refine ⟨hG.L.G.sub_mem ha hb, ?_⟩
  show χ (a - b) = 0
  rw [map_sub, chi_eq_theta χ a, chi_eq_theta χ b, h, sub_self]

namespace T3Data

variable {X Y Z KX KY KZ : Set Amb} {uX uY uZ q : Amb}
  (D : T3Data hG χ X Y Z KX KY KZ uX uY uZ q)
include D

lemma masses_low (ht : theta χ q ≤ 1 / 2) :
    hm hG χ X (Icc 0 (theta χ q)) = theta χ q / 2 ∧ hm hG χ Y (Icc 0 (theta χ q)) = theta χ q / 2 ∧
    hm hG χ Z (Icc 0 (theta χ q)) = theta χ q / 2 := by
  rcases ht.lt_or_eq with ht' | ht'
  · obtain ⟨a, b, c, -⟩ := D.masses_int ht'
    exact ⟨a, b, c⟩
  · have h0 := theta_nonneg χ q
    have sX := D.split_mass D.Xcl D.Xmass D.Xband h0 ht
    have sY := D.split_mass D.Ycl D.Ymass D.Yband h0 ht
    have sZ := D.split_mass D.Zcl D.Zmass D.Zband h0 ht
    rw [ht', Icc_self, hm_singleton hG D.surj] at sX sY sZ
    rw [ht']
    refine ⟨by linarith, by linarith, by linarith⟩

lemma low_iff' {P₁ P₂ : Set Amb} (hP₁ : IsClosed P₁) (hP₂ : IsClosed P₂)
    (hm₁ : hm hG χ P₁ (Icc 0 (theta χ q)) = theta χ q / 2)
    (hm₂ : hm hG χ P₂ (Icc 0 (theta χ q)) = theta χ q / 2)
    (hn₂ : (hG.L.μ : Measure Amb) (P₂ \ gint hG.L.G P₂) = 0)
    (hav : ∀ x ∈ P₁, q - x ∉ gint hG.L.G P₂) :
    ∀ p ∈ hG.L.G, theta χ p ∈ Ioo 0 (theta χ q) → (p ∈ P₁ ↔ q - p ∉ gint hG.L.G P₂) := by
  intro p hp hpθ
  refine ⟨fun h => hav p h, fun h => ?_⟩
  refine exact_fill hG D.surj hP₁ hP₂ D.qG (a := 0) (b := theta χ q) le_rfl
    (lt_trans hpθ.1 hpθ.2) le_rfl hav ?_ p hp hpθ h
  rw [sub_self, sub_zero, hm_gint hG hP₂.measurableSet hn₂, hm₁, hm₂]; ring

lemma lower_eq' (ht : theta χ q ≤ 1 / 2) :
    ∀ p ∈ hG.L.G, theta χ p ∈ Ioo 0 (theta χ q) → (p ∈ X ↔ p ∈ Y) ∧ (p ∈ Y ↔ p ∈ Z) := by
  obtain ⟨mX, mY, mZ⟩ := D.masses_low ht
  intro p hp hpθ
  have hXZ := D.low_iff' D.Xcl D.Zcl mX mZ D.Znull
    (fun x hx => by simpa using D.TXY x (D.XK hx) 0 D.Y0) p hp hpθ
  have hYZ := D.low_iff' D.Ycl D.Zcl mY mZ D.Znull
    (fun x hx => by simpa using D.TYX x (D.YK hx) 0 D.X0) p hp hpθ
  have hYX := D.low_iff' D.Ycl D.Xcl mY mX D.Xnull
    (fun x hx => by simpa using D.TYZ x (D.YK hx) 0 D.Z0) p hp hpθ
  have hZX := D.low_iff' D.Zcl D.Xcl mZ mX D.Xnull
    (fun x hx => by simpa using D.TZY x (D.ZK hx) 0 D.Y0) p hp hpθ
  exact ⟨hXZ.trans hYZ.symm, hYX.trans hZX.symm⟩

lemma motion_low' (ht : theta χ q ≤ 1 / 2) {p y : Amb} (hp : p ∈ X) (hy : y ∈ Y)
    (hθ : theta χ (p + y) ∈ Ioo 0 (theta χ q)) : p + y ∈ X := by
  obtain ⟨mX, -, mZ⟩ := D.masses_low ht
  exact (D.low_iff' D.Xcl D.Zcl mX mZ D.Znull
    (fun x hx => by simpa using D.TXY x (D.XK hx) 0 D.Y0) (p + y)
    (hG.L.G.add_mem (D.XG hp) (D.YG hy)) hθ).2 (D.TXY p (D.XK hp) y hy)

/-- With a constant lower profile, every phase of `(0,t)` is attained by `X`. -/
lemma phase_mem (hLc : D.Lc) {w : ℝ} (hw : w ∈ Ioo 0 (theta χ q)) : ∃ x ∈ X, theta χ x = w := by
  have hcpt : IsClosed (χ '' X) := (D.Xcl.isCompact.image χ.continuous).isClosed
  have hmem : ((w : ℝ) : 𝕋) ∈ χ '' X := by
    by_contra hnot
    have hU : IsOpen (((↑) : ℝ → 𝕋) ⁻¹' (χ '' X)ᶜ) :=
      hcpt.isOpen_compl.preimage (AddCircle.continuous_mk' 1)
    obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 hU w hnot
    set δ' := min δ (min w (theta χ q - w)) / 2 with hδ'
    have hm0 : 0 < min δ (min w (theta χ q - w)) :=
      lt_min hδ (lt_min hw.1 (by linarith [hw.2]))
    have hδ'0 : 0 < δ' := by positivity
    have hδ'1 : δ' < δ := by have := min_le_left δ (min w (theta χ q - w)); linarith
    have hδ'2 : δ' < w := by
      have := min_le_right δ (min w (theta χ q - w)); have := min_le_left w (theta χ q - w); linarith
    have hδ'3 : δ' < theta χ q - w := by
      have := min_le_right δ (min w (theta χ q - w)); have := min_le_right w (theta χ q - w); linarith
    have hempty : theta χ ⁻¹' Icc (w - δ') (w + δ') ∩ X = ∅ := by
      ext x
      simp only [mem_inter_iff, mem_preimage, mem_empty_iff_false, iff_false, not_and]
      intro hxθ hx
      have hb : theta χ x ∈ Metric.ball w δ := by
        rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith [hxθ.1, hxθ.2]
      apply hball hb
      exact ⟨x, hx, (chi_eq_theta χ x)⟩
    have h1 := hLc (w - δ') (w + δ') (by linarith) (by linarith) (by linarith)
    unfold hm at h1
    rw [hempty, measureReal_empty] at h1
    linarith
  obtain ⟨x, hx, hχx⟩ := hmem
  exact ⟨x, hx, theta_eq_of_chi χ hw.1.le (by linarith [hw.2, theta_lt_one χ q]) hχx⟩

/-- **Slice masses are nondecreasing** over `(0,t)`. -/
lemma slice_mono (ht : theta χ q ≤ 1 / 2) (hLc : D.Lc) {g g' : Amb} (hg : g ∈ hG.L.G)
    (hg' : g' ∈ hG.L.G) (h0 : 0 < theta χ g) (hle : theta χ g ≤ theta χ g') (h1 : theta χ g' < theta χ q) :
    haarH (kerIn hG.L.G χ) (fibre (kerIn hG.L.G χ) g X) ≤
      haarH (kerIn hG.L.G χ) (fibre (kerIn hG.L.G χ) g' X) := by
  set H := kerIn hG.L.G χ
  rcases hle.eq_or_lt with heq | hlt
  · have hk := mem_kerIn_of_theta hg' hg heq.symm
    have := fibre_translate g ⟨g' - g, hk⟩ X
    simp only [add_sub_cancel] at this
    rw [this]
  · obtain ⟨y, hyX, hyθ⟩ := D.phase_mem hLc (w := theta χ g' - theta χ g)
      ⟨by linarith, by linarith [theta_nonneg χ g]⟩
    have hyG := D.XG hyX
    have hyY : y ∈ Y := ((D.lower_eq' ht y hyG (by rw [hyθ]; constructor <;> linarith [theta_nonneg χ g])).1).1 hyX
    have hsub : fibre H g X ⊆ fibre H (g + y) X := by
      intro h hh
      have hh' : g + (h : Amb) ∈ X := hh
      have hθ : theta χ (g + (h : Amb) + y) = theta χ g' := by
        rw [theta_add χ (by rw [theta_add_ker hG χ h, hyθ]; linarith [theta_lt_one χ g']),
          theta_add_ker hG χ h, hyθ]; ring
      have := D.motion_low' ht hh' hyY (by rw [hθ]; exact ⟨by linarith, h1⟩)
      show g + y + (h : Amb) ∈ X
      rwa [show g + y + (h : Amb) = g + (h : Amb) + y by abel]
    have hgy : g + y ∈ hG.L.G := hG.L.G.add_mem hg hyG
    have hθgy : theta χ (g + y) = theta χ g' := by
      rw [theta_add χ (by rw [hyθ]; linarith [theta_lt_one χ g']), hyθ]; ring
    have hk := mem_kerIn_of_theta hg' hgy hθgy.symm
    have := fibre_translate (g + y) ⟨g' - (g + y), hk⟩ X
    simp only [add_sub_cancel] at this
    rw [this]
    exact measure_mono hsub

/-- **Slice masses are `1/2`** at every phase of `(0,t)`. -/
theorem slice_half (ht : theta χ q ≤ 1 / 2) (hLc : D.Lc) {g : Amb} (hg : g ∈ hG.L.G)
    (hθ : theta χ g ∈ Ioo 0 (theta χ q)) :
    haarH (kerIn hG.L.G χ) (fibre (kerIn hG.L.G χ) g X) = ENNReal.ofReal (1 / 2) := by
  set H := kerIn hG.L.G χ
  set t := theta χ q with htdef
  set s₀ := theta χ g with hs₀
  have hfin : haarH H (fibre H g X) ≠ ⊤ := measure_ne_top _ _
  set c := (haarH H (fibre H g X)).toReal with hc
  have hc0 : 0 ≤ c := ENNReal.toReal_nonneg
  have hcE : haarH H (fibre H g X) = ENNReal.ofReal c := (ENNReal.ofReal_toReal hfin).symm
  have hXm := D.Xcl.measurableSet
  rw [hcE]; congr 1
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · -- `c < 1/2`: compare on `(0, s₀]`
    have hcmp := cmp_le_real D.surj hXm measurableSet_Ioc
      (fun x hx => ⟨hx.1.le, by linarith [hx.2, hθ.2, theta_lt_one χ q]⟩) hc0
      (E := Ioc 0 s₀) (fun g' hg' hθ' => by
        rw [← hcE]; exact D.slice_mono ht hLc hg' hg hθ'.1 hθ'.2 hθ.2)
    have hL := hLc 0 s₀ le_rfl hθ.1.le hθ.2.le
    rw [← hm_Ioc_eq_Icc hG D.surj X hXm hθ.1.le] at hL
    unfold hm at hL
    rw [inter_comm] at hL
    rw [hL, Real.volume_real_Ioc_of_le hθ.1.le] at hcmp
    nlinarith [hθ.1]
  · -- `c > 1/2`: compare on `[s₀, t)`
    have hcmp := cmp_ge_real D.surj hXm measurableSet_Ico
      (fun x hx => ⟨by linarith [hx.1, hθ.1], by linarith [hx.2, theta_lt_one χ q]⟩) hc0
      (E := Ico s₀ t) (fun g' hg' hθ' => by
        rw [← hcE]; exact D.slice_mono ht hLc hg hg' hθ.1 hθ'.1 hθ'.2)
    have hL := hLc s₀ t hθ.1.le hθ.2.le le_rfl
    rw [← hm_Ico_eq_Icc hG D.surj X hXm hθ.2.le] at hL
    unfold hm at hL
    rw [inter_comm] at hL
    rw [hL, Real.volume_real_Ico_of_le hθ.2.le] at hcmp
    nlinarith [hθ.2]

end T3Data

end BridgePlan.Windows
