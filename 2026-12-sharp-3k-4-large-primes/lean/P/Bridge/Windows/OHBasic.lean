import P.Bridge.Windows.Holes

/-!
# w5 Lemma orderholes ("a long open band"), first part

Data `OHData hG χ A B L M` (units: `𝕋 = ℝ/ℤ`, total mass `1`, so w5's lengths are divided by `4`):
`A, B ⊆ G` closed, regular closed in `G` with null frontier, of mass `1/4`, `A` over `[0,L]`, `B` over
`[0,M]`, `0 < M ≤ L < 1/2`, the four end fibres meet the sets, `μ (A + B) ≤ 3/4`.

`O = gint A + gint B`. A phase `t` is *missed* when some point of `G` over `t` is not in `O`.
`U` = missed phases in `[0,M]`, `V` = phases `v ∈ [0,M]` with `L + v` missed. Here: `O` lies over
`(0, L+M)` and is relatively open, `U, V` are compact, `0 ∈ U`, `M ∈ V`, no phase in `(M,L)` is missed,
the tests at points of `U` and `V`, `U ∩ V = ∅`, and the case without inversion
(`max U < min V` ⇒ `O` contains an open band of length `1/2`).
-/

open Set MeasureTheory Topology Filter
open scoped Pointwise

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace BridgePlan.Windows

local notation "𝕋" => UnitAddCircle

variable {F : FailSeq}

/-- Hypotheses of w5 Lemma orderholes. -/
structure OHData (hG : GoodLimit F) (χ : ContinuousAddMonoidHom Amb 𝕋) (A B : Set Amb) (L M : ℝ) :
    Prop where
  surj : ∀ y : 𝕋, ∃ g ∈ hG.L.G, χ g = y
  AG : A ⊆ hG.L.G
  BG : B ⊆ hG.L.G
  Acl : IsClosed A
  Bcl : IsClosed B
  Areg : A ⊆ closure (gint hG.L.G A)
  Breg : B ⊆ closure (gint hG.L.G B)
  Anull : (hG.L.μ : Measure Amb) (A \ gint hG.L.G A) = 0
  Bnull : (hG.L.μ : Measure Amb) (B \ gint hG.L.G B) = 0
  Amass : Measure.real (hG.L.μ : Measure Amb) A = 1 / 4
  Bmass : Measure.real (hG.L.μ : Measure Amb) B = 1 / 4
  Aband : ∀ x ∈ A, theta χ x ∈ Icc 0 L
  Bband : ∀ x ∈ B, theta χ x ∈ Icc 0 M
  M0 : 0 < M
  ML : M ≤ L
  L2 : L < 1 / 2
  a0 : ∃ a ∈ A, theta χ a = 0
  aL : ∃ a ∈ A, theta χ a = L
  b0 : ∃ b ∈ B, theta χ b = 0
  bM : ∃ b ∈ B, theta χ b = M
  sum : Measure.real (hG.L.μ : Measure Amb) (A + B) ≤ 3 / 4

/-- `t` is missed by `O`: some point of `G` over `t` is not in `O`. -/
def Miss (hG : GoodLimit F) (χ : ContinuousAddMonoidHom Amb 𝕋) (O : Set Amb) (t : ℝ) : Prop :=
  ∃ w ∈ hG.L.G, w ∉ O ∧ theta χ w = t

variable {hG : GoodLimit F} {χ : ContinuousAddMonoidHom Amb 𝕋} {A B : Set Amb} {L M : ℝ}

namespace OHData

variable (D : OHData hG χ A B L M)
include D

lemma L0 : 0 < L := D.M0.trans_le D.ML
lemma LM1 : L + M < 1 := by linarith [D.ML, D.L2]

lemma Ameas : MeasurableSet A := D.Acl.measurableSet
lemma Bmeas : MeasurableSet B := D.Bcl.measurableSet

/-- Points of `G` near a point over `t` reach phases just beyond `t` on both sides. -/
lemma exists_near {x : Amb} (hx : x ∈ hG.L.G) {U : Set Amb} (hU : IsOpen U) (hxU : x ∈ U) :
    ∀ᶠ s : ℝ in 𝓝 (theta χ x), ∃ y ∈ U ∩ hG.L.G, χ y = ((s : ℝ) : 𝕋) := by
  have h := chi_image_mem_nhds hG χ D.surj hx (hU.mem_nhds hxU)
  rw [chi_eq_theta χ x] at h
  have hc : Continuous (fun s : ℝ => ((s : ℝ) : 𝕋)) := AddCircle.continuous_mk' 1
  filter_upwards [hc.continuousAt.preimage_mem_nhds h] with s hs
  obtain ⟨y, hy, hys⟩ := hs
  exact ⟨y, hy, hys⟩

/-- Interior points of a set over `[0,L]` (`L < 1/2`) lie over `(0,L)`. -/
lemma gint_band_gen {P : Set Amb} {N : ℝ} (hN : N < 1 / 2) (hP : ∀ x ∈ P, theta χ x ∈ Icc 0 N) :
    gint hG.L.G P ⊆ theta χ ⁻¹' Ioo 0 N := by
  rintro x ⟨hxG, U, hU, hxU, hUP⟩
  have hxP : x ∈ P := hUP ⟨hxU, hxG⟩
  obtain ⟨h0, h1⟩ := hP x hxP
  have hev := D.exists_near hxG hU hxU
  refine ⟨lt_of_le_of_ne h0 fun h => ?_, lt_of_le_of_ne h1 fun h => ?_⟩
  · -- phases just below `0` are near `1`
    rw [← h] at hev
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

lemma gintA_band : gint hG.L.G A ⊆ theta χ ⁻¹' Ioo 0 L := D.gint_band_gen D.L2 D.Aband
lemma gintB_band : gint hG.L.G B ⊆ theta χ ⁻¹' Ioo 0 M :=
  D.gint_band_gen (D.ML.trans_lt D.L2) D.Bband

/-- `O = gint A + gint B` lies over `(0, L+M)` and in `G`. -/
lemma O_band : gint hG.L.G A + gint hG.L.G B ⊆ (hG.L.G : Set Amb) ∩ theta χ ⁻¹' Ioo 0 (L + M) := by
  rintro _ ⟨a, ha, b, hb, rfl⟩
  have h1 := D.gintA_band ha
  have h2 := D.gintB_band hb
  refine ⟨hG.L.G.add_mem (gint_subset_G ha) (gint_subset_G hb), ?_⟩
  simp only [mem_preimage, mem_Ioo] at h1 h2 ⊢
  rw [theta_add χ (by linarith [D.LM1])]
  constructor <;> linarith

/-- `O` is open relative to `G`. -/
lemma O_open : ∃ W : Set Amb, IsOpen W ∧ gint hG.L.G A + gint hG.L.G B = (hG.L.G : Set Amb) ∩ W := by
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

/-- Missed phases in `[0,1)` form a closed set (through the compact `χ (G ∖ O)`). -/
lemma miss_iff {t : ℝ} (h0 : 0 ≤ t) (h1 : t < 1) :
    Miss hG χ (gint hG.L.G A + gint hG.L.G B) t ↔
      (t : 𝕋) ∈ χ '' ((hG.L.G : Set Amb) \ (gint hG.L.G A + gint hG.L.G B)) := by
  constructor
  · rintro ⟨w, hw, hwO, rfl⟩; exact ⟨w, ⟨hw, hwO⟩, (chi_eq_theta χ w)⟩
  · rintro ⟨w, ⟨hw, hwO⟩, hwt⟩; exact ⟨w, hw, hwO, theta_eq_of_chi χ h0 h1 hwt⟩

lemma isClosed_missImage :
    IsClosed (χ '' ((hG.L.G : Set Amb) \ (gint hG.L.G A + gint hG.L.G B))) := by
  obtain ⟨W, hW, hWe⟩ := D.O_open
  have : (hG.L.G : Set Amb) \ (gint hG.L.G A + gint hG.L.G B) = (hG.L.G : Set Amb) ∩ Wᶜ := by
    rw [hWe]; ext z; simp only [mem_diff, mem_inter_iff, mem_compl_iff]; tauto
  rw [this]
  exact ((hG.L.closed.inter hW.isClosed_compl).isCompact.image χ.continuous).isClosed

/-- The set `U` of missed phases in `[0,M]`. -/
def U' (hG : GoodLimit F) (χ : ContinuousAddMonoidHom Amb 𝕋) (A B : Set Amb) (M : ℝ) : Set ℝ :=
  {u | u ∈ Icc 0 M ∧ Miss hG χ (gint hG.L.G A + gint hG.L.G B) u}

/-- The set `V`: `v ∈ [0,M]` with `L + v` missed. -/
def V' (hG : GoodLimit F) (χ : ContinuousAddMonoidHom Amb 𝕋) (A B : Set Amb) (L M : ℝ) : Set ℝ :=
  {v | v ∈ Icc 0 M ∧ Miss hG χ (gint hG.L.G A + gint hG.L.G B) (L + v)}

lemma isCompact_U : IsCompact (U' hG χ A B M) := by
  have : U' hG χ A B M = Icc 0 M ∩ ((↑) : ℝ → 𝕋) ⁻¹'
      (χ '' ((hG.L.G : Set Amb) \ (gint hG.L.G A + gint hG.L.G B))) := by
    ext u; simp only [U', mem_setOf_eq, mem_inter_iff, mem_preimage]
    constructor
    · rintro ⟨hu, hm⟩
      exact ⟨hu, (D.miss_iff hu.1 (by linarith [hu.2, D.ML, D.L2])).1 hm⟩
    · rintro ⟨hu, hm⟩
      exact ⟨hu, (D.miss_iff hu.1 (by linarith [hu.2, D.ML, D.L2])).2 hm⟩
  rw [this]
  exact isCompact_Icc.inter_right (D.isClosed_missImage.preimage (AddCircle.continuous_mk' 1))

lemma isCompact_V : IsCompact (V' hG χ A B L M) := by
  have : V' hG χ A B L M = Icc 0 M ∩ (fun v : ℝ => ((L + v : ℝ) : 𝕋)) ⁻¹'
      (χ '' ((hG.L.G : Set Amb) \ (gint hG.L.G A + gint hG.L.G B))) := by
    ext v; simp only [V', mem_setOf_eq, mem_inter_iff, mem_preimage]
    constructor
    · rintro ⟨hv, hm⟩
      exact ⟨hv, (D.miss_iff (by linarith [hv.1, D.L0]) (by linarith [hv.2, D.LM1])).1 hm⟩
    · rintro ⟨hv, hm⟩
      exact ⟨hv, (D.miss_iff (by linarith [hv.1, D.L0]) (by linarith [hv.2, D.LM1])).2 hm⟩
  rw [this]
  exact isCompact_Icc.inter_right (D.isClosed_missImage.preimage
    ((AddCircle.continuous_mk' 1).comp (continuous_const.add continuous_id)))

/-- Every phase outside `(0, L+M)` is missed. -/
lemma miss_of_not_mem {t : ℝ} (h0 : 0 ≤ t) (h1 : t < 1) (ht : t ∉ Ioo 0 (L + M)) :
    Miss hG χ (gint hG.L.G A + gint hG.L.G B) t := by
  obtain ⟨w, hw, hwt⟩ := D.surj (t : 𝕋)
  refine ⟨w, hw, fun hO => ht ?_, theta_eq_of_chi χ h0 h1 hwt⟩
  have := (D.O_band hO).2
  rwa [mem_preimage, theta_eq_of_chi χ h0 h1 hwt] at this

lemma zero_mem_U : (0 : ℝ) ∈ U' hG χ A B M :=
  ⟨⟨le_rfl, D.M0.le⟩, D.miss_of_not_mem le_rfl one_pos (fun h => lt_irrefl _ h.1)⟩

lemma M_mem_V : M ∈ V' hG χ A B L M :=
  ⟨⟨D.M0.le, le_rfl⟩, D.miss_of_not_mem (by linarith [D.L0, D.M0]) D.LM1
    (fun h => lt_irrefl _ h.2)⟩

/-! ### The tests -/

lemma hA_total : hm hG χ Aᶜ (Icc 0 L) = L - 1 / 4 := by
  rw [hm_compl_total hG D.surj D.Ameas D.L0.le (by linarith [D.L2]) D.Aband, D.Amass]

lemma hB_total : hm hG χ Bᶜ (Icc 0 M) = M - 1 / 4 := by
  rw [hm_compl_total hG D.surj D.Bmeas D.M0.le (by linarith [D.ML, D.L2]) D.Bband, D.Bmass]

/-- The overlap at a missing point `w` over the phase interval `[a,b]`. -/
noncomputable def ovl' (hG : GoodLimit F) (χ : ContinuousAddMonoidHom Amb 𝕋) (A B : Set Amb)
    (w : Amb) (a b : ℝ) : ℝ :=
  Measure.real (hG.L.μ : Measure Amb) (theta χ ⁻¹' Icc a b ∩ Aᶜ ∩ (fun x => w - x) ⁻¹' Bᶜ)

lemma ovl_nonneg (w : Amb) (a b : ℝ) : 0 ≤ ovl' hG χ A B w a b := measureReal_nonneg

/-- **Test at a point of `U`.** -/
lemma test_U {w : Amb} (hw : w ∈ hG.L.G) (hwO : w ∉ gint hG.L.G A + gint hG.L.G B) {u : ℝ}
    (hwu : theta χ w = u) :
    hm hG χ Aᶜ (Icc 0 u) + hm hG χ Bᶜ (Icc 0 u) = u + ovl' hG χ A B w 0 u := by
  have := test_band hG D.surj D.Ameas D.Bmeas D.Areg D.Bnull hw hwO le_rfl
    (by rw [← hwu]; exact theta_nonneg χ w) hwu.ge
  simp only [hwu, sub_self, sub_zero] at this
  exact this

/-- **Test at a point of `L + V`.** -/
lemma test_V {w : Amb} (hw : w ∈ hG.L.G) (hwO : w ∉ gint hG.L.G A + gint hG.L.G B) {v : ℝ}
    (hv : v ∈ Icc 0 M) (hwv : theta χ w = L + v) :
    hm hG χ Aᶜ (Icc (L - M + v) L) + hm hG χ Bᶜ (Icc v M) =
      (M - v) + ovl' hG χ A B w (L - M + v) L := by
  have := test_band hG D.surj D.Ameas D.Bmeas D.Areg D.Bnull hw hwO (a := L - M + v) (b := L)
    (by linarith [hv.1, D.ML]) (by linarith [hv.2]) (by rw [hwv]; linarith [hv.1])
  rw [hwv, show L + v - L = v by ring, show L + v - (L - M + v) = M by ring,
    show L - (L - M + v) = M - v by ring] at this
  exact this

/-- **No phase in `(M, L)` is missed.** -/
lemma not_miss_mid {t : ℝ} (ht : t ∈ Ioo M L) :
    ¬ Miss hG χ (gint hG.L.G A + gint hG.L.G B) t := by
  rintro ⟨w, hw, hwO, hwt⟩
  have h := test_band hG D.surj D.Ameas D.Bmeas D.Areg D.Bnull hw hwO (a := t - M) (b := t)
    (by linarith [ht.1, D.M0]) (by linarith [D.M0]) hwt.ge
  rw [hwt, show t - t = 0 by ring, show t - (t - M) = M by ring, D.hB_total] at h
  have h1 : hm hG χ Aᶜ (Icc (t - M) t) ≤ hm hG χ Aᶜ (Icc 0 L) :=
    hm_mono hG le_rfl (Icc_subset_Icc (by linarith [ht.1]) ht.2.le)
  rw [D.hA_total] at h1
  have := D.ovl_nonneg w (t - M) t
  unfold ovl' at this
  linarith [D.L2]

/-- Missed phases in `[0, L+M]` lie in `U` or in `L + V`. -/
lemma miss_cases {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ L + M)
    (hm : Miss hG χ (gint hG.L.G A + gint hG.L.G B) t) :
    t ∈ U' hG χ A B M ∨ t - L ∈ V' hG χ A B L M := by
  by_cases h2 : t ≤ M
  · exact Or.inl ⟨⟨h0, h2⟩, hm⟩
  · by_cases h3 : L ≤ t
    · exact Or.inr ⟨⟨by linarith, by linarith⟩, by rwa [show L + (t - L) = t by ring]⟩
    · exact absurd hm (D.not_miss_mid ⟨by linarith, by linarith⟩)

/-- **`U ∩ V = ∅`.** -/
lemma U_disj_V {t : ℝ} (hU : t ∈ U' hG χ A B M) (hV : t ∈ V' hG χ A B L M) : False := by
  obtain ⟨ht, w, hw, hwO, hwt⟩ := hU
  obtain ⟨-, w', hw', hwO', hwt'⟩ := hV
  have e1 := D.test_U hw hwO hwt
  have e2 := D.test_V hw' hwO' ht hwt'
  have sA := hm_Icc_split hG D.surj Aᶜ D.Ameas.compl ht.1 (show t ≤ L - M + t by linarith [D.ML])
  have sA' := hm_Icc_split hG D.surj Aᶜ D.Ameas.compl (show 0 ≤ L - M + t by linarith [D.ML, ht.1])
    (show L - M + t ≤ L by linarith [ht.2])
  have sA'' := hm_Icc_split hG D.surj Aᶜ D.Ameas.compl ht.1 (show t ≤ L - M + t by linarith [D.ML])
  have sB := hm_Icc_split hG D.surj Bᶜ D.Bmeas.compl ht.1 ht.2
  have n1 := hm_nonneg hG (χ := χ) Aᶜ (Icc t (L - M + t))
  have o1 := D.ovl_nonneg w 0 t
  have o2 := D.ovl_nonneg w' (L - M + t) L
  have hAt := D.hA_total
  have hBt := D.hB_total
  -- `[0,L] = [0,t] ∪ [t, L-M+t] ∪ [L-M+t, L]`
  have hsplit : hm hG χ Aᶜ (Icc 0 L) = hm hG χ Aᶜ (Icc 0 (L - M + t)) +
      hm hG χ Aᶜ (Icc (L - M + t) L) :=
    hm_Icc_split hG D.surj Aᶜ D.Ameas.compl (by linarith [D.ML, ht.1]) (by linarith [ht.2])
  have hsplit2 : hm hG χ Aᶜ (Icc 0 (L - M + t)) = hm hG χ Aᶜ (Icc 0 t) +
      hm hG χ Aᶜ (Icc t (L - M + t)) :=
    hm_Icc_split hG D.surj Aᶜ D.Ameas.compl ht.1 (by linarith [D.ML])
  linarith [D.L2]

/-! ### No inversion -/

/-- **The case without inversion**: if every point of `U` precedes every point of `V`, then `O`
contains an open band of length `1/2`. -/
theorem band_of_no_inversion
    (hno : ∀ u ∈ U' hG χ A B M, ∀ v ∈ V' hG χ A B L M, u < v) :
    ∃ c : ℝ, 0 ≤ c ∧ c + 1 / 2 < 1 ∧ ∀ z ∈ hG.L.G, theta χ z ∈ Ioo c (c + 1 / 2) →
      z ∈ gint hG.L.G A + gint hG.L.G B := by
  set u := sSup (U' hG χ A B M)
  set v := sInf (V' hG χ A B L M)
  have hu : u ∈ U' hG χ A B M := D.isCompact_U.sSup_mem ⟨0, D.zero_mem_U⟩
  have hv : v ∈ V' hG χ A B L M := D.isCompact_V.sInf_mem ⟨M, D.M_mem_V⟩
  have huv := hno u hu v hv
  -- the tests at `u` and `v` use disjoint intervals
  obtain ⟨hu01, w, hw, hwO, hwt⟩ := hu
  obtain ⟨hv01, w', hw', hwO', hwt'⟩ := hv
  have e1 := D.test_U hw hwO hwt
  have e2 := D.test_V hw' hwO' hv01 hwt'
  have o1 := D.ovl_nonneg w 0 u
  have o2 := D.ovl_nonneg w' (L - M + v) L
  have sA1 : hm hG χ Aᶜ (Icc 0 L) = hm hG χ Aᶜ (Icc 0 (L - M + v)) +
      hm hG χ Aᶜ (Icc (L - M + v) L) :=
    hm_Icc_split hG D.surj Aᶜ D.Ameas.compl (by linarith [D.ML, hv01.1]) (by linarith [hv01.2])
  have sA2 : hm hG χ Aᶜ (Icc 0 (L - M + v)) = hm hG χ Aᶜ (Icc 0 u) +
      hm hG χ Aᶜ (Icc u (L - M + v)) :=
    hm_Icc_split hG D.surj Aᶜ D.Ameas.compl hu01.1 (by linarith [D.ML])
  have sB1 : hm hG χ Bᶜ (Icc 0 M) = hm hG χ Bᶜ (Icc 0 v) + hm hG χ Bᶜ (Icc v M) :=
    hm_Icc_split hG D.surj Bᶜ D.Bmeas.compl hv01.1 hv01.2
  have sB2 : hm hG χ Bᶜ (Icc 0 v) = hm hG χ Bᶜ (Icc 0 u) + hm hG χ Bᶜ (Icc u v) :=
    hm_Icc_split hG D.surj Bᶜ D.Bmeas.compl hu01.1 huv.le
  have n1 := hm_nonneg hG (χ := χ) Aᶜ (Icc u (L - M + v))
  have n2 := hm_nonneg hG (χ := χ) Bᶜ (Icc u v)
  have hAt := D.hA_total
  have hBt := D.hB_total
  have hlen : 1 / 2 ≤ L + v - u := by linarith
  refine ⟨u, hu01.1, by linarith [hv01.2, D.LM1], fun z hz hzt => ?_⟩
  by_contra hzO
  have hmz : Miss hG χ (gint hG.L.G A + gint hG.L.G B) (theta χ z) := ⟨z, hz, hzO, rfl⟩
  rcases D.miss_cases (by linarith [hzt.1, hu01.1]) (by linarith [hzt.2, hv01.2]) hmz with h | h
  · have := le_csSup D.isCompact_U.bddAbove h
    linarith [hzt.1]
  · have := csInf_le D.isCompact_V.bddBelow h
    linarith [hzt.2]

end OHData

end BridgePlan.Windows
