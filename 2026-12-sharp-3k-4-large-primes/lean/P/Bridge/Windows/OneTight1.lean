import P.Bridge.Windows.TwoBandMain

/-!
# w5 at four, "exactly one tight side": Step 3 on abstract data, cases (i) and (iii)

`OTData`: a tight set `X` over `[0,1/2]` (points `0`, `u` over the ends), `Y` over `[0,M]`
(`M < 1/2`, points `0`, `y_M`), and `0 ≤ a < b ≤ M` with the consequences of w5 Steps 1–2:
`[a,b]* ⊆ Y` (F1) and the edge identities (F2) `S ∩ (0,a)* ⊆ Y`, (F3) `S ∩ (1/2+b, 1/2+M)* ⊆ u + Y`,
`S = X + Y`. Helpers: `gint_band'` (interiors of sets over `[0,N]`, `N ≤ 1/2`), `gint_add_closed`
(interior plus closed lies in the sum of interiors), `small_int` (interior points of small positive
phase), `sum_gint_open`. Then w5 Step 3, case (i) (`l ∈ (a,M]`) and case (iii) (`l ∈ (M,1/2)`; the
latter makes `Y` a full band).
-/

open Set MeasureTheory Topology Filter
open scoped Pointwise

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace BridgePlan.Windows

local notation "𝕋" => UnitAddCircle
local notation "arc" => CirclePlan.arc 1

variable {F : FailSeq} {hG : GoodLimit F} {χ : ContinuousAddMonoidHom Amb 𝕋}

section Helpers

variable (hsurj : ∀ y : 𝕋, ∃ g ∈ hG.L.G, χ g = y)
include hsurj

lemma exists_near' {x : Amb} (hx : x ∈ hG.L.G) {U : Set Amb} (hU : IsOpen U) (hxU : x ∈ U) :
    ∀ᶠ s : ℝ in 𝓝 (theta χ x), ∃ y ∈ U ∩ hG.L.G, χ y = ((s : ℝ) : 𝕋) := by
  have h := chi_image_mem_nhds hG χ hsurj hx (hU.mem_nhds hxU)
  rw [chi_eq_theta χ x] at h
  have hc : Continuous (fun s : ℝ => ((s : ℝ) : 𝕋)) := AddCircle.continuous_mk' 1
  filter_upwards [hc.continuousAt.preimage_mem_nhds h] with s hs
  obtain ⟨y, hy, hys⟩ := hs
  exact ⟨y, hy, hys⟩

/-- Interior points of a set over `[0,N]` (`N ≤ 1/2`) lie over `(0,N)`. -/
lemma gint_band' {P : Set Amb} {N : ℝ} (hN : N ≤ 1 / 2) (hP : ∀ x ∈ P, theta χ x ∈ Icc 0 N) :
    gint hG.L.G P ⊆ theta χ ⁻¹' Ioo 0 N := by
  rintro x ⟨hxG, U, hU, hxU, hUP⟩
  obtain ⟨h0, h1⟩ := hP x (hUP ⟨hxU, hxG⟩)
  have hev := exists_near' hsurj hxG hU hxU
  refine ⟨lt_of_le_of_ne h0 fun h => ?_, lt_of_le_of_ne h1 fun h => ?_⟩
  · rw [← h] at hev
    have hev' : ∀ᶠ s : ℝ in 𝓝 (0:ℝ), (∃ y ∈ U ∩ hG.L.G, χ y = ((s : ℝ) : 𝕋)) ∧ (-1/4 : ℝ) < s :=
      hev.and (lt_mem_nhds (show (-1/4 : ℝ) < 0 by norm_num))
    obtain ⟨s, hs, ⟨y, hy, hys⟩, hs'⟩ := hev'.exists_lt
    have : theta χ y = s + 1 := by
      apply theta_eq_of_chi χ (by linarith) (by linarith)
      rw [hys]; simp
    have := (hP y (hUP hy)).2
    linarith
  · rw [h] at hev
    have hev' : ∀ᶠ s : ℝ in 𝓝 N, (∃ y ∈ U ∩ hG.L.G, χ y = ((s : ℝ) : 𝕋)) ∧ s < N + 1/4 :=
      hev.and (gt_mem_nhds (show N < N + 1/4 by linarith))
    obtain ⟨s, hs, ⟨y, hy, hys⟩, hs'⟩ := hev'.exists_gt
    have : theta χ y = s := theta_eq_of_chi χ (by linarith) (by linarith) hys
    have := (hP y (hUP hy)).2
    linarith

omit hsurj in
/-- Interior plus closed lies in the sum of the interiors. -/
lemma gint_add_closed {A B : Set Amb} (hBG : B ⊆ hG.L.G) (hBcl : B ⊆ closure (gint hG.L.G B)) :
    gint hG.L.G A + B ⊆ gint hG.L.G A + gint hG.L.G B := by
  rintro _ ⟨a, ⟨haG, U, hU, haU, hUA⟩, b, hb, rfl⟩
  have hV : IsOpen ((fun y => a + b - y) ⁻¹' U) := hU.preimage (continuous_const.sub continuous_id)
  obtain ⟨b', hb'V, hb'⟩ := mem_closure_iff.1 (hBcl hb) _ hV (by simpa using haU)
  have hzG : a + b ∈ hG.L.G := hG.L.G.add_mem haG (hBG hb)
  refine ⟨a + b - b', ⟨hG.L.G.sub_mem hzG (gint_subset_G hb'), U, hU, hb'V, hUA⟩, b', hb', by abel⟩

omit hsurj in
lemma closed_add_gint {A B : Set Amb} (hAG : A ⊆ hG.L.G) (hAcl : A ⊆ closure (gint hG.L.G A)) :
    A + gint hG.L.G B ⊆ gint hG.L.G A + gint hG.L.G B := by
  rw [add_comm A, add_comm (gint hG.L.G A)]; exact gint_add_closed hAG hAcl

/-- Interior points of small positive phase. -/
lemma small_int {X : Set Amb} (h0 : (0 : Amb) ∈ X) (hXcl : X ⊆ closure (gint hG.L.G X))
    (hband : gint hG.L.G X ⊆ theta χ ⁻¹' Ioo 0 (1 / 2)) {ε : ℝ} (hε : 0 < ε) :
    ∃ x ∈ gint hG.L.G X, theta χ x ∈ Ioo 0 ε := by
  set ε' := min ε (1 / 4)
  have hε' : 0 < ε' := lt_min hε (by norm_num)
  have hV : IsOpen (χ ⁻¹' (((↑) : ℝ → 𝕋) '' Ioo (-ε') ε')) :=
    (QuotientAddGroup.isOpenMap_coe _ isOpen_Ioo).preimage χ.continuous
  have h0V : (0 : Amb) ∈ χ ⁻¹' (((↑) : ℝ → 𝕋) '' Ioo (-ε') ε') :=
    ⟨0, ⟨by linarith, hε'⟩, by simp⟩
  obtain ⟨x, ⟨s, hs, hsx⟩, hx⟩ := mem_closure_iff.1 (hXcl h0) _ hV h0V
  have hxb := hband hx
  have h1 := min_le_left ε (1 / 4)
  have h2 := min_le_right ε (1 / 4)
  by_cases hs0 : 0 ≤ s
  · have : theta χ x = s := theta_eq_of_chi χ hs0 (by linarith [hs.2]) hsx.symm
    exact ⟨x, hx, hxb.1, by rw [this]; linarith [hs.2]⟩
  · push_neg at hs0
    have : theta χ x = s + 1 := by
      apply theta_eq_of_chi χ (by linarith [hs.1]) (by linarith)
      rw [← hsx, coe_add_one']
    exfalso; have := hxb.2; linarith [hs.1]

omit hsurj in
lemma sum_gint_open (A B : Set Amb) :
    ∃ W : Set Amb, IsOpen W ∧ gint hG.L.G A + gint hG.L.G B = (hG.L.G : Set Amb) ∩ W := by
  obtain ⟨W, hW, hWe⟩ := gint_eq (hG.L.G : Set Amb) B
  refine ⟨⋃ a ∈ gint hG.L.G A, (fun z => z - a) ⁻¹' W, isOpen_biUnion fun a _ =>
    hW.preimage (continuous_id.sub continuous_const), ?_⟩
  ext z; constructor
  · rintro ⟨a, ha, b, hb, rfl⟩
    refine ⟨hG.L.G.add_mem (gint_subset_G ha) (gint_subset_G hb), mem_iUnion₂.2 ⟨a, ha, ?_⟩⟩
    have : b ∈ (hG.L.G : Set Amb) ∩ W := hWe ▸ hb
    simpa using this.2
  · rintro ⟨hzG, hz⟩
    obtain ⟨a, ha, hza⟩ := mem_iUnion₂.1 hz
    have hb : z - a ∈ gint hG.L.G B := by
      rw [hWe]; exact ⟨hG.L.G.sub_mem hzG (gint_subset_G ha), hza⟩
    exact ⟨a, ha, z - a, hb, by abel⟩

end Helpers

/-- Data of w5 Step 3 in the case of exactly one tight side. -/
structure OTData (hG : GoodLimit F) (χ : ContinuousAddMonoidHom Amb 𝕋) (X Y : Set Amb)
    (u yM : Amb) (M a b : ℝ) : Prop where
  surj : ∀ y : 𝕋, ∃ g ∈ hG.L.G, χ g = y
  XG : X ⊆ hG.L.G
  YG : Y ⊆ hG.L.G
  Xcl : IsClosed X
  Ycl : IsClosed Y
  Xreg : X ⊆ closure (gint hG.L.G X)
  Yreg : Y ⊆ closure (gint hG.L.G Y)
  Xnull : (hG.L.μ : Measure Amb) (X \ gint hG.L.G X) = 0
  Ynull : (hG.L.μ : Measure Amb) (Y \ gint hG.L.G Y) = 0
  Xmass : Measure.real (hG.L.μ : Measure Amb) X = 1 / 4
  Ymass : Measure.real (hG.L.μ : Measure Amb) Y = 1 / 4
  Xband : ∀ x ∈ X, theta χ x ∈ Icc 0 (1 / 2)
  Yband : ∀ y ∈ Y, theta χ y ∈ Icc 0 M
  X0 : (0 : Amb) ∈ X
  Y0 : (0 : Amb) ∈ Y
  uX : u ∈ X
  uθ : theta χ u = 1 / 2
  yMY : yM ∈ Y
  yMθ : theta χ yM = M
  M2 : M < 1 / 2
  a0 : 0 ≤ a
  ab : a < b
  bM : b ≤ M
  F1 : ∀ p ∈ hG.L.G, theta χ p ∈ Icc a b → p ∈ Y
  F2 : ∀ s ∈ X + Y, theta χ s ∈ Ioo 0 a → s ∈ Y
  F3 : ∀ s ∈ X + Y, theta χ s ∈ Ioo (1 / 2 + b) (1 / 2 + M) → s - u ∈ Y

/-- `Y` is the full closed band over `[0,M]`. -/
def FullY (hG : GoodLimit F) (χ : ContinuousAddMonoidHom Amb 𝕋) (Y : Set Amb) (M : ℝ) : Prop :=
  ∀ p ∈ hG.L.G, theta χ p ∈ Icc 0 M → p ∈ Y

namespace OTData

variable {X Y : Set Amb} {u yM : Amb} {M a b : ℝ} (D : OTData hG χ X Y u yM M a b)
include D

lemma uG : u ∈ hG.L.G := D.XG D.uX
lemma yMG : yM ∈ hG.L.G := D.YG D.yMY
lemma M0 : 0 < M := lt_of_le_of_lt D.a0 D.ab |>.trans_le D.bM

lemma gX : gint hG.L.G X ⊆ theta χ ⁻¹' Ioo 0 (1 / 2) := gint_band' D.surj le_rfl D.Xband
lemma gY : gint hG.L.G Y ⊆ theta χ ⁻¹' Ioo 0 M := gint_band' D.surj D.M2.le D.Yband

lemma O_band : gint hG.L.G X + gint hG.L.G Y ⊆ theta χ ⁻¹' Ioo 0 (1 / 2 + M) := by
  rintro _ ⟨x, hx, y, hy, rfl⟩
  have h1 := D.gX hx; have h2 := D.gY hy
  simp only [mem_preimage, mem_Ioo] at h1 h2 ⊢
  rw [theta_add χ (by linarith [D.M2])]; constructor <;> linarith

lemma hX_total : hm hG χ Xᶜ (Icc 0 (1 / 2)) = 1 / 4 := by
  rw [hm_compl_total hG D.surj D.Xcl.measurableSet (by norm_num) (by norm_num) D.Xband, D.Xmass]
  norm_num

lemma hY_total : hm hG χ Yᶜ (Icc 0 M) = M - 1 / 4 := by
  rw [hm_compl_total hG D.surj D.Ycl.measurableSet D.M0.le (by linarith [D.M2]) D.Yband, D.Ymass]

/-- **Step 3, case (iii)**: a missed point over `(M, 1/2)` makes `Y` a full band. -/
theorem case_iii {h : Amb} (hh : h ∈ hG.L.G) (hhO : h ∉ gint hG.L.G X + gint hG.L.G Y)
    (hl : theta χ h ∈ Ioo M (1 / 2)) : FullY hG χ Y M := by
  set l := theta χ h with hl_def
  have hM2 := D.M2
  have hM0 := D.M0
  -- the holes of `X` are over `[l - M, l]`
  have t1 := test_band hG D.surj D.Xcl.measurableSet D.Ycl.measurableSet D.Xreg D.Ynull hh hhO
    (a := l - M) (b := l) (by linarith [hl.1]) (by linarith) le_rfl
  rw [show l - l = 0 by ring, show l - (l - M) = M by ring, D.hY_total] at t1
  have hXt := D.hX_total
  have s1 := hm_Icc_split hG D.surj Xᶜ D.Xcl.measurableSet.compl (a := 0) (b := l - M) (c := 1 / 2)
    (by linarith [hl.1]) (by linarith [hl.2])
  have s2 := hm_Icc_split hG D.surj Xᶜ D.Xcl.measurableSet.compl (a := l - M) (b := l) (c := 1 / 2)
    (by linarith) (by linarith [hl.2])
  have hω := (measureReal_nonneg : 0 ≤ Measure.real (hG.L.μ : Measure Amb)
    (theta χ ⁻¹' Icc (l - M) l ∩ Xᶜ ∩ (fun x => h - x) ⁻¹' Yᶜ))
  have n1 := hm_nonneg hG (χ := χ) Xᶜ (Icc 0 (l - M))
  have n2 := hm_nonneg hG (χ := χ) Xᶜ (Icc l (1 / 2))
  have z1 : hm hG χ Xᶜ (Icc 0 (l - M)) = 0 := by linarith
  have z2 : hm hG χ Xᶜ (Icc l (1 / 2)) = 0 := by linarith
  have bandX : ∀ {c d : ℝ}, 0 ≤ c → c < d → d < 1 → hm hG χ Xᶜ (Icc c d) = 0 →
      ∀ x ∈ hG.L.G, theta χ x ∈ Icc c d → x ∈ X := by
    intro c d hc hcd hd hz
    apply closed_band_of_null hG D.surj D.Xcl hc hcd hd.le
    unfold hm at hz
    rw [measureReal_eq_zero_iff] at hz
    exact measure_mono_null (show theta χ ⁻¹' Ioo c d \ X ⊆ theta χ ⁻¹' Icc c d ∩ Xᶜ from
      fun x hx => ⟨Ioo_subset_Icc_self hx.1, hx.2⟩) hz
  have hX1 := bandX le_rfl (by linarith [hl.1]) (by linarith [hl.1, hl.2]) z1
  have hX2 := bandX (by linarith [hl.1]) hl.2 (by norm_num) z2
  set ε := l - M with hεdef
  have hε : 0 < ε := by linarith [hl.1]
  set ε' := 1 / 2 - l with hε'def
  have hε' : 0 < ε' := by linarith [hl.2]
  -- left propagation: `(0, a) ⊆ Y`
  have left : ∀ n : ℕ, ∀ p ∈ hG.L.G, theta χ p ∈ Ioo 0 (min (n * ε) a) → p ∈ Y := by
    intro n
    induction n with
    | zero =>
      intro p _ hp
      exfalso
      have h1 := hp.1; have h2 := hp.2
      simp only [Nat.cast_zero, zero_mul] at h2
      have := min_le_left (0:ℝ) a; linarith
    | succ n ih =>
      intro p hp hpt
      set φ := theta χ p
      by_cases hlt : φ < min (n * ε) a
      · exact ih p hp ⟨hpt.1, hlt⟩
      push_neg at hlt
      have hφa : φ < a := lt_of_lt_of_le hpt.2 (min_le_right _ _)
      have hφn : φ < (n + 1) * ε := by
        have := lt_of_lt_of_le hpt.2 (min_le_left _ _); push_cast at this; linarith
      have hφn' : min (n * ε) a ≤ φ := hlt
      have hmin : min (n * ε) a = n * ε := by
        rcases min_choice (n * ε) a with h | h
        · exact h
        · rw [h] at hφn'; linarith
      rw [hmin] at hφn'
      by_cases hφε : φ ≤ ε
      · -- `p = p + 0`
        refine D.F2 p ⟨p, hX1 p hp ⟨hpt.1.le, hφε⟩, 0, D.Y0, by simp⟩ ⟨hpt.1, hφa⟩
      · push_neg at hφε
        obtain ⟨y, hyG, hy⟩ := D.surj (((φ - ε : ℝ) : ℝ) : 𝕋)
        have hyθ : theta χ y = φ - ε := theta_eq_of_chi χ (by linarith) (by linarith [hφa, D.ab, D.bM]) hy
        have hyY : y ∈ Y := by
          apply ih y hyG
          rw [hyθ, hmin]; exact ⟨by linarith, by linarith⟩
        have hx : p - y ∈ X := by
          apply hX1 _ (hG.L.G.sub_mem hp hyG)
          rw [theta_sub χ (by rw [hyθ]; linarith), hyθ]; exact ⟨by linarith, by linarith⟩
        exact D.F2 p ⟨p - y, hx, y, hyY, by abel⟩ ⟨hpt.1, hφa⟩
  -- right propagation: `(b, M) ⊆ Y`
  have right : ∀ n : ℕ, ∀ p ∈ hG.L.G, theta χ p ∈ Ioo (max (M - n * ε') b) M → p ∈ Y := by
    intro n
    induction n with
    | zero =>
      intro p _ hp
      exfalso
      have h1 := hp.1; have h2 := hp.2
      simp only [Nat.cast_zero, zero_mul, sub_zero] at h1
      have := le_max_left M b; linarith
    | succ n ih =>
      intro p hp hpt
      set φ := theta χ p
      by_cases hgt : max (M - n * ε') b < φ
      · exact ih p hp ⟨hgt, hpt.2⟩
      push_neg at hgt
      have hφb : b < φ := lt_of_le_of_lt (le_max_right _ _) hpt.1
      have hφn : M - (n + 1) * ε' < φ := by
        have := lt_of_le_of_lt (le_max_left _ _) hpt.1; push_cast at this; linarith
      have hmax : max (M - n * ε') b = M - n * ε' := by
        rcases max_choice (M - n * ε') b with h | h
        · exact h
        · rw [h] at hgt; linarith
      rw [hmax] at hgt
      have hs : p + u ∈ X + Y → p ∈ Y := by
        intro hS
        have := D.F3 (p + u) hS (by
          rw [theta_add χ (by rw [D.uθ]; linarith [hpt.2]), D.uθ]; exact ⟨by linarith, by linarith [hpt.2]⟩)
        simpa using this
      apply hs
      by_cases hφM : M ≤ φ + ε'
      · -- `p + u = (p + u - y_M) + y_M`
        refine ⟨p + u - yM, ?_, yM, D.yMY, by abel⟩
        apply hX2 _ (hG.L.G.sub_mem (hG.L.G.add_mem hp D.uG) D.yMG)
        rw [theta_sub χ (by rw [theta_add χ (by rw [D.uθ]; linarith [hpt.2]), D.uθ, D.yMθ]; linarith [hpt.2]),
          theta_add χ (by rw [D.uθ]; linarith [hpt.2]), D.uθ, D.yMθ]
        exact ⟨by linarith [hpt.2], by linarith [hpt.2]⟩
      · push_neg at hφM
        obtain ⟨y, hyG, hy⟩ := D.surj (((φ + ε' : ℝ) : ℝ) : 𝕋)
        have hyθ : theta χ y = φ + ε' := theta_eq_of_chi χ (by linarith [hpt.1, D.a0, D.ab])
          (by linarith) hy
        have hyY : y ∈ Y := by
          apply ih y hyG
          rw [hyθ, hmax]; exact ⟨by linarith, hφM⟩
        refine ⟨p + u - y, ?_, y, hyY, by abel⟩
        apply hX2 _ (hG.L.G.sub_mem (hG.L.G.add_mem hp D.uG) hyG)
        rw [theta_sub χ (by rw [theta_add χ (by rw [D.uθ]; linarith [hpt.2]), D.uθ, hyθ]; linarith),
          theta_add χ (by rw [D.uθ]; linarith [hpt.2]), D.uθ, hyθ]
        exact ⟨by linarith, by linarith⟩
  -- conclusion
  obtain ⟨n₁, hn₁⟩ := exists_nat_ge (a / ε)
  obtain ⟨n₂, hn₂⟩ := exists_nat_ge (M / ε')
  have e1 : min (n₁ * ε) a = a := min_eq_right (by rw [div_le_iff₀ hε] at hn₁; linarith)
  have e2 : max (M - n₂ * ε') b = b := max_eq_right (by rw [div_le_iff₀ hε'] at hn₂; linarith [D.ab, D.a0])
  have hopen : ∀ p ∈ hG.L.G, theta χ p ∈ Ioo 0 M → p ∈ Y := by
    intro p hp hpt
    by_cases c1 : theta χ p < a
    · exact left n₁ p hp ⟨hpt.1, by rw [e1]; exact c1⟩
    by_cases c2 : theta χ p ≤ b
    · exact D.F1 p hp ⟨not_lt.1 c1, c2⟩
    · exact right n₂ p hp ⟨by rw [e2]; exact not_le.1 c2, hpt.2⟩
  intro p hp hpt
  apply closed_band_of_null hG D.surj D.Ycl le_rfl hM0 (by linarith) _ p hp hpt
  refine measure_mono_null (fun x hx => ?_) (measure_G_compl hG)
  exact fun hxG => hx.2 (hopen x hxG hx.1)

/-- **Step 3, case (i)**: no missed point over `(a, M]`. -/
theorem case_i {h : Amb} (hh : h ∈ hG.L.G) (hhO : h ∉ gint hG.L.G X + gint hG.L.G Y)
    (hl : theta χ h ∈ Ioc a M) : False := by
  set l := theta χ h with hl_def
  have hM2 := D.M2
  have hM0 := D.M0
  have ha0 := D.a0
  have hab := D.ab
  have hbM := D.bM
  have hl1 := hl.1
  have hl2 := hl.2
  have hXY : gint hG.L.G X + Y ⊆ gint hG.L.G X + gint hG.L.G Y := gint_add_closed D.YG D.Yreg
  have hYX : X + gint hG.L.G Y ⊆ gint hG.L.G X + gint hG.L.G Y := closed_add_gint D.XG D.Xreg
  -- (1) `l > b`
  have hlb : b < l := by
    by_contra hle; push_neg at hle
    obtain ⟨x, hx, hxθ⟩ := small_int D.surj D.X0 D.Xreg D.gX (ε := l - a) (by linarith [hl.1])
    have hhx : h - x ∈ Y := by
      apply D.F1 _ (hG.L.G.sub_mem hh (gint_subset_G hx))
      rw [theta_sub χ (by linarith [hxθ.2, hl.1]), ← hl_def]
      exact ⟨by linarith [hxθ.2], by linarith [hxθ.1]⟩
    exact hhO (hXY ⟨x, hx, h - x, hhx, by abel⟩)
  -- (2) `h + u` is missed as well
  have hu1 : theta χ (h + u) = l + 1 / 2 := by rw [theta_add χ (by rw [D.uθ]; linarith [hl.2]), D.uθ]
  have hhuG : h + u ∈ hG.L.G := hG.L.G.add_mem hh D.uG
  have hhuO : h + u ∉ gint hG.L.G X + gint hG.L.G Y := by
    intro hO
    rcases hl.2.lt_or_eq with hlM | hlM
    · obtain ⟨W₀, hW₀, hW₀e⟩ := sum_gint_open (hG := hG) X Y
      have hmem : h + u ∈ (hG.L.G : Set Amb) ∩ W₀ := hW₀e ▸ hO
      set N := (fun z => z + u) ⁻¹' (W₀ ∩ theta χ ⁻¹' Ioo (1 / 2 + b) (1 / 2 + M))
      have hN : IsOpen N := (hW₀.inter (isOpen_theta_preimage χ
        (fun t (ht : t ∈ Ioo (1 / 2 + b) (1 / 2 + M)) => ⟨by linarith [ht.1], by linarith [ht.2]⟩)
        isOpen_Ioo)).preimage (continuous_id.add continuous_const)
      have hhN : h ∈ N := ⟨hmem.2, by
        rw [mem_preimage, hu1]; exact ⟨by linarith, by linarith⟩⟩
      have hint : h ∈ gint hG.L.G Y := by
        refine ⟨hh, N, hN, hhN, ?_⟩
        rintro z ⟨⟨hzW, hzθ⟩, hzG⟩
        have hzS : z + u ∈ X + Y := by
          have : z + u ∈ gint hG.L.G X + gint hG.L.G Y := by
            rw [hW₀e]; exact ⟨hG.L.G.add_mem hzG D.uG, hzW⟩
          exact add_subset_add gint_subset gint_subset this
        have := D.F3 _ hzS hzθ
        simpa using this
      exact hhO (hYX ⟨0, D.X0, h, hint, by simp⟩)
    · have := D.O_band hO
      rw [mem_preimage, hu1] at this
      linarith [this.2]
  -- (3) the holes of `X`: `X ⊇ [l, l + 1/2 - M]*`
  have t1 := test_band hG D.surj D.Xcl.measurableSet D.Ycl.measurableSet D.Xreg D.Ynull hh hhO
    (a := 0) (b := l) le_rfl (by linarith) le_rfl
  rw [show l - l = 0 by ring, sub_zero] at t1
  have t2 := test_band hG D.surj D.Xcl.measurableSet D.Ycl.measurableSet D.Xreg D.Ynull hhuG hhuO
    (a := l + 1 / 2 - M) (b := 1 / 2) (by linarith) (by linarith [hl.2]) (by rw [hu1]; linarith)
  rw [hu1, show l + 1 / 2 - 1 / 2 = l by ring, show l + 1 / 2 - (l + 1 / 2 - M) = M by ring,
    show 1 / 2 - (l + 1 / 2 - M) = M - l by ring] at t2
  have o1 := (measureReal_nonneg : 0 ≤ Measure.real (hG.L.μ : Measure Amb)
    (theta χ ⁻¹' Icc 0 l ∩ Xᶜ ∩ (fun x => h - x) ⁻¹' Yᶜ))
  have o2 := (measureReal_nonneg : 0 ≤ Measure.real (hG.L.μ : Measure Amb)
    (theta χ ⁻¹' Icc (l + 1 / 2 - M) (1 / 2) ∩ Xᶜ ∩ (fun x => h + u - x) ⁻¹' Yᶜ))
  have sY := hm_Icc_split hG D.surj Yᶜ D.Ycl.measurableSet.compl (a := 0) (b := l) (c := M)
    (by linarith) hl.2
  have sX1 := hm_Icc_split hG D.surj Xᶜ D.Xcl.measurableSet.compl (a := 0) (b := l) (c := 1 / 2)
    (by linarith) (by linarith)
  have sX2 := hm_Icc_split hG D.surj Xᶜ D.Xcl.measurableSet.compl (a := l) (b := l + 1 / 2 - M)
    (c := 1 / 2) (by linarith) (by linarith [hl.2])
  have hXt := D.hX_total
  have hYt := D.hY_total
  have n1 := hm_nonneg hG (χ := χ) Xᶜ (Icc l (l + 1 / 2 - M))
  have z1 : hm hG χ Xᶜ (Icc l (l + 1 / 2 - M)) = 0 := by linarith
  have hXband : ∀ x ∈ hG.L.G, theta χ x ∈ Icc l (l + 1 / 2 - M) → x ∈ X := by
    apply closed_band_of_null hG D.surj D.Xcl (by linarith) (by linarith) (by linarith)
    unfold hm at z1
    rw [measureReal_eq_zero_iff] at z1
    exact measure_mono_null (show theta χ ⁻¹' Ioo l (l + 1 / 2 - M) \ X ⊆
      theta χ ⁻¹' Icc l (l + 1 / 2 - M) ∩ Xᶜ from fun x hx => ⟨Ioo_subset_Icc_self hx.1, hx.2⟩) z1
  have hXint := gint_of_band (hG := hG) (χ := χ) (by linarith) (by linarith) hXband
  -- (4) `O` contains the band over `(l + M, l + 1/2)`
  have hO4 : ∀ z ∈ hG.L.G, theta χ z ∈ Ioo (l + M) (l + 1 / 2) →
      z ∈ gint hG.L.G X + gint hG.L.G Y := by
    intro z hz hzθ
    have hx : z - yM ∈ gint hG.L.G X := by
      apply hXint _ (hG.L.G.sub_mem hz D.yMG)
      rw [theta_sub χ (by rw [D.yMθ]; linarith [hzθ.1]), D.yMθ]
      exact ⟨by linarith [hzθ.1], by linarith [hzθ.2]⟩
    exact hXY ⟨z - yM, hx, yM, D.yMY, by abel⟩
  -- (5) an interior band of `Y` just below `l`
  set c₀ := max b (l + M - 1 / 2)
  have hc₀ : c₀ < l := max_lt hlb (by linarith)
  have hc₁ := le_max_left b (l + M - 1 / 2)
  have hc₂ := le_max_right b (l + M - 1 / 2)
  have hYint : ∀ p ∈ hG.L.G, theta χ p ∈ Ioo c₀ l → p ∈ gint hG.L.G Y := by
    intro p hp hpθ
    refine ⟨hp, theta χ ⁻¹' Ioo c₀ l, isOpen_theta_preimage χ
      (fun t (ht : t ∈ Ioo c₀ l) => ⟨by linarith [ht.1], by linarith [ht.2]⟩) isOpen_Ioo, hpθ, ?_⟩
    rintro q ⟨hqθ, hqG⟩
    have hqθ' : theta χ (q + u) = theta χ q + 1 / 2 := by
      rw [theta_add χ (by rw [D.uθ]; linarith [hqθ.2]), D.uθ]
    have hqO := hO4 (q + u) (hG.L.G.add_mem hqG D.uG) (by
      rw [hqθ']; exact ⟨by linarith [hqθ.1], by linarith [hqθ.2]⟩)
    have := D.F3 _ (add_subset_add gint_subset gint_subset hqO) (by
      rw [hqθ']; exact ⟨by linarith [hqθ.1], by linarith [hqθ.2]⟩)
    simpa using this
  -- (6) contradiction
  obtain ⟨x, hx, hxθ⟩ := small_int D.surj D.X0 D.Xreg D.gX (ε := l - c₀) (by linarith)
  have hhx : h - x ∈ gint hG.L.G Y := by
    apply hYint _ (hG.L.G.sub_mem hh (gint_subset_G hx))
    rw [theta_sub χ (by linarith [hxθ.2]), ← hl_def]
    exact ⟨by linarith [hxθ.2], by linarith [hxθ.1]⟩
  exact hhO ⟨x, hx, h - x, hhx, by abel⟩

end OTData

end BridgePlan.Windows
