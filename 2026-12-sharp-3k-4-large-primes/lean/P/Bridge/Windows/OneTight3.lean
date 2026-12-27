import P.Bridge.Windows.OneTight2

/-!
# "Exactly one tight side": w5 Steps 1–2 from the cores, and the conclusion

The tight core `X` (translate over `[0,1/2]`), a second core `Y` in an arc `< 1/2` (translate over
`[0,M]`), the third core giving `W = -g - core k` (`g` the sum of the translations) in an arc `J` of
length `C < 1/2`. `step1` (w5 Step 1: `(0,1/2)* ∖ (int W ∪ (int W - u)) ⊆ Y`), then the lift of `J`
(Step 2) gives `OTData` with `a = C - δ`, `b = 1/2 - δ`; Step 3 (`OTData.band`) and traceSub put the
third trace in an arc of length `C`. `one_tight_side`: exactly one tight side is impossible.
-/

open Set MeasureTheory Topology Filter
open scoped Pointwise

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace BridgePlan.Windows

local notation "𝕋" => UnitAddCircle
local notation "arc" => CirclePlan.arc 1

variable {F : FailSeq} (hG : GoodLimit F) {χ : ContinuousAddMonoidHom Amb 𝕋}

/-- Points of `G` outside the relative interior are limits of points of `G` outside the set. -/
lemma mem_closure_compl_of_not_gint {P : Set Amb} {x : Amb} (hx : x ∈ hG.L.G)
    (hxP : x ∉ gint hG.L.G P) : x ∈ closure ((hG.L.G : Set Amb) \ P) := by
  rw [mem_closure_iff]
  intro U hU hxU
  by_contra hne
  rw [not_nonempty_iff_eq_empty] at hne
  apply hxP
  refine ⟨hx, U, hU, hxU, fun z ⟨hzU, hzG⟩ => ?_⟩
  by_contra hzP
  have : z ∈ U ∩ ((hG.L.G : Set Amb) \ P) := ⟨hzU, hzG, hzP⟩
  rw [hne] at this; exact this

/-- Two points at distance `1/2` are not both in an arc shorter than `1/2`. -/
lemma not_both_half {c C : ℝ} (hC0 : 0 ≤ C) (hC : C < 1 / 2) (t : ℝ) (h1 : ((t : ℝ) : 𝕋) ∈ arc c C)
    (h2 : ((t + 1 / 2 : ℝ) : 𝕋) ∈ arc c C) : False := by
  rcases arc_length_ge hC0 (by linarith) (by linarith) h1 h2 with h | h <;> linarith

variable {i j k : Fin 3}

/-- **w5 Steps 1–2**: the data of Step 3. -/
theorem steps12 (hα : hG.α = 1 / 4) (hsurj : ∀ y : 𝕋, ∃ g ∈ hG.L.G, χ g = y)
    (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) {gX gY : Amb} (hgX : gX ∈ hG.Cr.core i)
    (hgY : gY ∈ hG.Cr.core j) {u yM : Amb} {M : ℝ}
    (hXb : ∀ x ∈ (fun x => x + gX) ⁻¹' hG.Cr.core i, theta χ x ∈ Icc 0 (1 / 2))
    (hu : u ∈ (fun x => x + gX) ⁻¹' hG.Cr.core i) (huθ : theta χ u = 1 / 2)
    (hYb : ∀ y ∈ (fun x => x + gY) ⁻¹' hG.Cr.core j, theta χ y ∈ Icc 0 M)
    (hyM : yM ∈ (fun x => x + gY) ⁻¹' hG.Cr.core j) (hyMθ : theta χ yM = M)
    (hM4 : 1 / 4 ≤ M) (hM2 : M < 1 / 2)
    {c C : ℝ} (hC0 : 0 ≤ C) (hC : C < 1 / 2) (hcov : χ '' hG.Cr.core k ⊆ arc c C) :
    ∃ a b : ℝ, b - a = 1 / 2 - C ∧
      OTData hG χ ((fun x => x + gX) ⁻¹' hG.Cr.core i) ((fun x => x + gY) ⁻¹' hG.Cr.core j)
        u yM M a b := by
  set X := (fun x => x + gX) ⁻¹' hG.Cr.core i
  set Y := (fun x => x + gY) ⁻¹' hG.Cr.core j
  have hgXG := core_subset_G hG i hgX
  have hgYG := core_subset_G hG j hgY
  set g := gX + gY
  have hgG : g ∈ hG.L.G := hG.L.G.add_mem hgXG hgYG
  have hngG : -g ∈ hG.L.G := hG.L.G.neg_mem hgG
  set W := (fun x => -g - x) ⁻¹' hG.Cr.core k
  have hmemG : ∀ {m : Fin 3} {h x : Amb}, h ∈ hG.L.G → x + h ∈ hG.Cr.core m → x ∈ hG.L.G :=
    fun {m h x} hh hx => by have := hG.L.G.sub_mem (core_subset_G hG m hx) hh; simpa using this
  have hmemG'' : ∀ {h x : Amb}, h ∈ hG.L.G → x + h ∈ hG.L.G → x ∈ hG.L.G :=
    fun {h x} hh hx => by have := hG.L.G.sub_mem hx hh; simpa using this
  have XG : X ⊆ hG.L.G := fun x hx => hmemG hgXG hx
  have YG : Y ⊆ hG.L.G := fun x hx => hmemG hgYG hx
  have Xcl : IsClosed X := (core_closed hG i).preimage (continuous_id.add continuous_const)
  have Ycl : IsClosed Y := (core_closed hG j).preimage (continuous_id.add continuous_const)
  have Wcl : IsClosed W := (core_closed hG k).preimage (continuous_const.sub continuous_id)
  have hX0 : (0 : Amb) ∈ X := by simpa [X] using hgX
  have hY0 : (0 : Amb) ∈ Y := by simpa [Y] using hgY
  have huG := XG hu
  have hyMG := YG hyM
  have hgintW : gint hG.L.G W = (fun x => -g - x) ⁻¹' hG.Cr.openCore k := by
    rw [gint_reflect hngG, gint_core]
  -- `X + Y` misses `int W`
  have hSW : ∀ s ∈ X + Y, s ∉ gint hG.L.G W := by
    rintro _ ⟨x, hx, y, hy, rfl⟩ hW
    rw [hgintW] at hW
    have h1 : (x + gX) + (y + gY) ∈ (hG.L.G : Set Amb) \ -(hG.Cr.openCore k) := by
      rw [← hG.traceEq i j k hij hjk hik]
      exact ⟨x + gX, hG.coreSubTrace i hx, y + gY, hy, rfl⟩
    apply h1.2
    have : (x + gX) + (y + gY) = -(-g - (x + y)) := by simp only [g]; abel
    rw [this, Set.neg_mem_neg]; exact hW
  have hWmass : Measure.real (hG.L.μ : Measure Amb) (gint hG.L.G W) = 1 / 4 := by
    have hm' : MeasurableSet (hG.Cr.openCore k) := by
      rw [← gint_core]; exact measurableSet_gint hG.L.closed
    rw [hgintW, measureReal_def, measure_reflect hG hm' hngG, ← measureReal_def,
      openCore_mass hG hα k]
  -- the arc of `W`
  set cW := -theta χ g - c - C
  have hWJ : ∀ w ∈ W, χ w ∈ arc cW C := by
    intro w hw
    obtain ⟨s, hs, hse⟩ := hcov ⟨_, hw, rfl⟩
    refine ⟨-theta χ g - s, ⟨by simp only [cW]; linarith [hs.2], by simp only [cW]; linarith [hs.1]⟩, ?_⟩
    have : w = -g - (-g - w) := by abel
    rw [AddCircle.coe_sub, AddCircle.coe_neg, hse, ← chi_eq_theta, ← map_neg, ← map_sub,
      sub_sub_cancel]
  have hθu : ∀ p : Amb, theta χ p < 1 / 2 → theta χ (p + u) = theta χ p + 1 / 2 := fun p hp => by
    rw [theta_add χ (by rw [huθ]; linarith), huθ]
  have hdisjW : ∀ p : Amb, p ∈ W → p + u ∈ W → theta χ p < 1 / 2 → False := by
    intro p hp hpu hθp
    have h1 := hWJ p hp
    have h2 := hWJ (p + u) hpu
    rw [chi_eq_theta χ p] at h1
    rw [chi_eq_theta χ (p + u), hθu p hθp] at h2
    exact not_both_half hC0 hC _ h1 h2
  -- **Step 1**: `E ⊆ Y`
  set E := ((hG.L.G : Set Amb) ∩ theta χ ⁻¹' Ioo 0 (1 / 2)) \ (gint hG.L.G W ∪ (fun x => x + u) ⁻¹' gint hG.L.G W)
  have hWm : MeasurableSet (gint hG.L.G W) := measurableSet_gint hG.L.closed
  have hV1m : MeasurableSet ((fun x => x + u) ⁻¹' gint hG.L.G W) :=
    hWm.preimage (measurable_add_const u)
  have hBm : MeasurableSet (theta χ ⁻¹' Ioo (0:ℝ) (1 / 2)) := measurable_theta χ measurableSet_Ioo
  have hEm : MeasurableSet E := (hG.L.closed.measurableSet.inter hBm).diff (hWm.union hV1m)
  have hEmass : Measure.real (hG.L.μ : Measure Amb) E = 1 / 4 := by
    set V₀ := theta χ ⁻¹' Ioo (0:ℝ) (1 / 2) ∩ gint hG.L.G W
    set V₁ := theta χ ⁻¹' Ioo (0:ℝ) (1 / 2) ∩ (fun x => x + u) ⁻¹' gint hG.L.G W
    have hV1 : V₁ = (fun x => x + u) ⁻¹' (theta χ ⁻¹' Ioo (1 / 2 : ℝ) 1 ∩ gint hG.L.G W) := by
      ext x; simp only [V₁, mem_inter_iff, mem_preimage, mem_Ioo]
      constructor
      · rintro ⟨⟨h0, h1⟩, hW⟩; rw [hθu x h1]; exact ⟨⟨by linarith, by linarith⟩, hW⟩
      · rintro ⟨⟨h0, h1⟩, hW⟩
        have e := theta_sub χ (x := x + u) (y := u) (by rw [huθ]; linarith)
        rw [add_sub_cancel_right, huθ] at e
        rw [e]; exact ⟨⟨by linarith, by linarith⟩, hW⟩
    have hV1mass : Measure.real (hG.L.μ : Measure Amb) V₁ =
        hm hG χ (gint hG.L.G W) (Ioo (1 / 2) 1) := by
      rw [hV1, measureReal_translate hG ((measurable_theta χ measurableSet_Ioo).inter hWm) huG]; rfl
    have hV0mass : Measure.real (hG.L.μ : Measure Amb) V₀ = hm hG χ (gint hG.L.G W) (Ioo 0 (1 / 2)) := rfl
    have htot : hm hG χ (gint hG.L.G W) (Icc 0 1) = 1 / 4 := by
      unfold hm
      rw [inter_eq_right.2 (show gint hG.L.G W ⊆ theta χ ⁻¹' Icc 0 1 from
        fun x _ => ⟨theta_nonneg χ x, (theta_lt_one χ x).le⟩), hWmass]
    have sp := hm_Icc_split hG hsurj (gint hG.L.G W) hWm (a := 0) (b := 1 / 2) (c := 1)
      (by norm_num) (by norm_num)
    have e1 := hm_Ioo_eq_Icc hG hsurj (gint hG.L.G W) hWm (a := 0) (b := 1 / 2) (by norm_num)
    have e2 := hm_Ioo_eq_Icc hG hsurj (gint hG.L.G W) hWm (a := 1 / 2) (b := 1) (by norm_num)
    have hdisj : Disjoint V₀ V₁ := by
      rw [Set.disjoint_left]
      rintro x ⟨hxθ, hxW⟩ ⟨-, hxuW⟩
      exact hdisjW x (gint_subset hxW) (gint_subset hxuW) hxθ.2
    have hU : V₀ ∪ V₁ ⊆ (hG.L.G : Set Amb) ∩ theta χ ⁻¹' Ioo 0 (1 / 2) := by
      rintro x (⟨hxθ, hxW⟩ | ⟨hxθ, hxuW⟩)
      · exact mem_inter (gint_subset_G hxW) hxθ
      · exact mem_inter (hmemG'' huG (gint_subset_G hxuW)) hxθ
    have hEeq : E = ((hG.L.G : Set Amb) ∩ theta χ ⁻¹' Ioo 0 (1 / 2)) \ (V₀ ∪ V₁) := by
      ext x; simp only [E, V₀, V₁, mem_diff, mem_union, mem_inter_iff]; tauto
    have hV1meas : MeasurableSet V₁ := hBm.inter hV1m
    rw [hEeq, measureReal_sdiff hU ((hBm.inter hWm).union hV1meas), measureReal_G_inter hG,
      measureReal_theta_Ioo hG hsurj le_rfl (by norm_num), measureReal_union hdisj hV1meas,
      hV0mass, hV1mass, e1, e2, ← sp, htot]
    norm_num
  -- `Y` over `(0,1/2)` lies in `E`
  have hYE : Y ∩ theta χ ⁻¹' Ioo 0 (1 / 2) ⊆ E := by
    rintro y ⟨hy, hyθ⟩
    refine ⟨⟨YG hy, hyθ⟩, ?_⟩
    rintro (h | h)
    · exact hSW y ⟨0, hX0, y, hy, by simp⟩ h
    · exact hSW (y + u) ⟨u, hu, y, hy, by abel⟩ h
  have hYmass : Measure.real (hG.L.μ : Measure Amb) (Y ∩ theta χ ⁻¹' Ioo 0 (1 / 2)) = 1 / 4 := by
    have hYm : Measure.real (hG.L.μ : Measure Amb) Y = 1 / 4 := by
      rw [measureReal_translate hG (core_closed hG j).measurableSet hgYG, core_mass hG hα j]
    rw [← hYm, measureReal_def, measureReal_def]
    congr 1
    apply le_antisymm (measure_mono inter_subset_left)
    calc (hG.L.μ : Measure Amb) Y ≤ (hG.L.μ : Measure Amb)
          ((Y ∩ theta χ ⁻¹' Ioo 0 (1 / 2)) ∪ theta χ ⁻¹' {0}) := by
          apply measure_mono
          intro y hy
          have hb := hYb y hy
          by_cases h0 : theta χ y = 0
          · right; exact h0
          · left; exact ⟨hy, lt_of_le_of_ne hb.1 (Ne.symm h0), by linarith [hb.2]⟩
      _ ≤ _ + (hG.L.μ : Measure Amb) (theta χ ⁻¹' {0}) := measure_union_le _ _
      _ = _ := by rw [measure_theta_singleton hG hsurj, add_zero]
  have hEY : (hG.L.μ : Measure Amb) (E \ Y) = 0 := by
    have h1 : Measure.real (hG.L.μ : Measure Amb) (E \ (Y ∩ theta χ ⁻¹' Ioo 0 (1 / 2))) = 0 := by
      rw [measureReal_sdiff hYE (Ycl.measurableSet.inter hBm), hEmass, hYmass]; norm_num
    rw [measureReal_eq_zero_iff] at h1
    exact measure_mono_null (show E \ Y ⊆ E \ (Y ∩ theta χ ⁻¹' Ioo 0 (1 / 2)) from
      fun x hx => ⟨hx.1, fun h => hx.2 h.1⟩) h1
  -- pointwise
  set O₀ := theta χ ⁻¹' Ioo (0:ℝ) (1 / 2) ∩ Wᶜ ∩ ((fun x => x + u) ⁻¹' W)ᶜ
  have hBo : IsOpen (theta χ ⁻¹' Ioo (0:ℝ) (1 / 2)) := isOpen_theta_preimage χ
    (fun t (ht : t ∈ Ioo (0:ℝ) (1 / 2)) => ⟨ht.1, by linarith [ht.2]⟩) isOpen_Ioo
  have hWu : IsClosed ((fun x => x + u) ⁻¹' W) := Wcl.preimage (continuous_id.add continuous_const)
  have hO₀ : IsOpen O₀ := (hBo.inter Wcl.isOpen_compl).inter hWu.isOpen_compl
  have hO₀Y : O₀ ∩ hG.L.G ⊆ Y := by
    apply subset_of_ae hG Ycl hO₀
    refine measure_mono_null (t := (E \ Y) ∪ (hG.L.G : Set Amb)ᶜ) ?_
      (measure_union_null hEY (measure_G_compl hG))
    intro x hx
    by_cases hxG : x ∈ hG.L.G
    · left
      refine ⟨⟨⟨hxG, hx.1.1.1⟩, ?_⟩, hx.2⟩
      rintro (h | h)
      · exact hx.1.1.2 (gint_subset h)
      · exact hx.1.2 (gint_subset (G := (hG.L.G : Set Amb)) (A := W) h)
    · right; exact hxG
  have step1 : ∀ p ∈ hG.L.G, theta χ p ∈ Ioo 0 (1 / 2) → p ∉ gint hG.L.G W →
      p + u ∉ gint hG.L.G W → p ∈ Y := by
    intro p hp hpθ hpW hpuW
    by_cases h1 : p ∈ W
    · have h2 : p + u ∉ W := fun h => hdisjW p h1 h hpθ.2
      set N := theta χ ⁻¹' Ioo (0:ℝ) (1 / 2) ∩ ((fun x => x + u) ⁻¹' W)ᶜ
      have hN : IsOpen N := hBo.inter hWu.isOpen_compl
      have hcl := hN.inter_closure ⟨⟨hpθ, h2⟩, mem_closure_compl_of_not_gint hG hp hpW⟩
      refine closure_minimal (fun x (hx : x ∈ N ∩ ((hG.L.G : Set Amb) \ W)) =>
        hO₀Y ⟨⟨⟨hx.1.1, hx.2.2⟩, hx.1.2⟩, hx.2.1⟩) Ycl hcl
    · by_cases h2 : p + u ∈ W
      · set N := theta χ ⁻¹' Ioo (0:ℝ) (1 / 2) ∩ Wᶜ
        have hN : IsOpen N := hBo.inter Wcl.isOpen_compl
        have hc := mem_closure_compl_of_not_gint hG (hG.L.G.add_mem hp huG) hpuW
        have hc' : p ∈ closure ((fun x => x + u) ⁻¹' ((hG.L.G : Set Amb) \ W)) := by
          have := (Homeomorph.addRight u).preimage_closure ((hG.L.G : Set Amb) \ W)
          simp only [Homeomorph.coe_addRight] at this
          rw [← this]; exact hc
        have hcl := hN.inter_closure ⟨⟨hpθ, h1⟩, hc'⟩
        refine closure_minimal (fun x (hx : x ∈ N ∩ (fun x => x + u) ⁻¹' ((hG.L.G : Set Amb) \ W)) =>
          hO₀Y ⟨⟨⟨hx.1.1, hx.1.2⟩, hx.2.2⟩, hmemG'' huG hx.2.1⟩) Ycl hcl
      · exact hO₀Y ⟨⟨⟨hpθ, h1⟩, h2⟩, hp⟩
  -- **Step 2**: the lift of the arc of `W`
  have hcover : ∀ t ∈ Ioo M (1 / 2), ((t : ℝ) : 𝕋) ∈ arc cW C ∨ ((t + 1 / 2 : ℝ) : 𝕋) ∈ arc cW C := by
    intro t ht
    obtain ⟨p, hp, hpt⟩ := hsurj ((t : ℝ) : 𝕋)
    have hpθ : theta χ p = t := theta_eq_of_chi χ (by linarith [ht.1, hM4]) (by linarith [ht.2]) hpt
    have hpY : p ∉ Y := fun h => by have := (hYb p h).2; linarith [ht.1]
    by_cases h1 : p ∈ gint hG.L.G W
    · left; rw [← hpt]; exact hWJ p (gint_subset h1)
    · by_cases h2 : p + u ∈ gint hG.L.G W
      · right
        have := hWJ (p + u) (gint_subset h2)
        rwa [chi_eq_theta χ (p + u), hθu p (by rw [hpθ]; exact ht.2), hpθ] at this
      · exact absurd (step1 p hp (by rw [hpθ]; exact ⟨by linarith [ht.1, hM4], ht.2⟩) h1 h2) hpY
  have hT₁ : IsClosed {t : ℝ | ((t : ℝ) : 𝕋) ∈ arc cW C} :=
    (isClosed_arc cW C).preimage (AddCircle.continuous_mk' 1)
  have hT₂ : IsClosed {t : ℝ | ((t + 1 / 2 : ℝ) : 𝕋) ∈ arc cW C} :=
    (isClosed_arc cW C).preimage ((AddCircle.continuous_mk' 1).comp (continuous_id.add continuous_const))
  have hT12 : Disjoint {t : ℝ | ((t : ℝ) : 𝕋) ∈ arc cW C} {t : ℝ | ((t + 1 / 2 : ℝ) : 𝕋) ∈ arc cW C} := by
    rw [Set.disjoint_left]; intro t h1 h2; exact not_both_half hC0 hC t h1 h2
  rcases subset_or_of_closed isPreconnected_Ioo hT₁ hT₂ hT12 (fun t ht => hcover t ht) with hcase | hcase
  · -- case `I = [b, 1/2 + a]`: excluded
    exfalso
    have hint : ∀ p ∈ hG.L.G, theta χ p ∈ Ioo M (1 / 2) → p ∈ gint hG.L.G W := by
      intro p hp hpθ
      by_contra h1
      have h2 : p + u ∉ gint hG.L.G W := by
        intro h
        have := hWJ (p + u) (gint_subset h)
        rw [chi_eq_theta χ (p + u), hθu p hpθ.2] at this
        exact not_both_half hC0 hC _ (hcase hpθ) this
      have := (hYb p (step1 p hp ⟨by linarith [hpθ.1, hM4], hpθ.2⟩ h1 h2)).2
      linarith [hpθ.1]
    obtain ⟨x, hx, hxθ⟩ := small_int hsurj hX0 (cl_translate hG (core_cl hG i) hgXG)
      (gint_band' hsurj le_rfl hXb) (ε := 1 / 2 - M) (by linarith)
    have hs : x + yM ∈ X + Y := ⟨x, gint_subset hx, yM, hyM, rfl⟩
    apply hSW _ hs
    apply hint _ (hG.L.G.add_mem (XG (gint_subset hx)) hyMG)
    rw [theta_add χ (by rw [hyMθ]; linarith [hxθ.2]), hyMθ]
    exact ⟨by linarith [hxθ.1], by linarith [hxθ.2]⟩
  · -- case `I = [1/2 + b, 1 + a]`
    have hcl : Icc M (1 / 2) ⊆ {t : ℝ | ((t + 1 / 2 : ℝ) : 𝕋) ∈ arc cW C} := by
      rw [← closure_Ioo (by linarith : M ≠ 1 / 2)]; exact closure_minimal hcase hT₂
    have hA1 : ((M + 1 / 2 : ℝ) : 𝕋) ∈ arc cW C := hcl ⟨le_rfl, by linarith⟩
    have hA2 : ((1 : ℝ) : 𝕋) ∈ arc cW C := by
      have h := hcl (show (1 / 2 : ℝ) ∈ Icc M (1 / 2) from ⟨by linarith, le_rfl⟩)
      have e : ((1 / 2 + 1 / 2 : ℝ) : 𝕋) = ((1 : ℝ) : 𝕋) := by norm_num
      simp only [mem_setOf_eq] at h; rw [e] at h; exact h
    rw [mem_arc_iff hC0] at hA1 hA2
    set δ := Int.fract (1 - cW)
    set m := ⌊1 - cW⌋
    have hm : 1 - cW = m + δ := (Int.floor_add_fract (1 - cW)).symm
    have hδ0 : 0 ≤ δ := Int.fract_nonneg _
    have hδC : δ ≤ C := hA2
    have hMδ : 1 / 2 ≤ M + δ := by
      by_contra hlt; push_neg at hlt
      have : Int.fract (M + 1 / 2 - cW) = M + δ + 1 / 2 :=
        fract_eq_of (m - 1) (by push_cast; linarith) (by linarith) (by linarith)
      linarith
    have hWph : ∀ w ∈ W, theta χ w ≤ C - δ ∨ 1 - δ ≤ theta χ w := by
      intro w hw
      have h := (mem_arc_iff hC0).1 (by rw [← chi_eq_theta]; exact hWJ w hw)
      by_cases h1 : 1 - δ ≤ theta χ w
      · right; exact h1
      · left; push_neg at h1
        have : Int.fract (theta χ w - cW) = theta χ w + δ :=
          fract_eq_of (m - 1) (by push_cast; linarith) (by linarith [theta_nonneg χ w]) (by linarith)
        linarith
    have notW : ∀ p, theta χ p ∈ Ioo (C - δ) (1 - δ) → p ∉ W := by
      intro p hpθ hp
      rcases hWph p hp with h | h <;> linarith [hpθ.1, hpθ.2]
    refine ⟨C - δ, 1 / 2 - δ, by ring, ?_⟩
    refine
      { surj := hsurj
        XG := XG
        YG := YG
        Xcl := Xcl
        Ycl := Ycl
        Xreg := cl_translate hG (core_cl hG i) hgXG
        Yreg := cl_translate hG (core_cl hG j) hgYG
        Xnull := null_translate hG (core_null hG i) hgXG
        Ynull := null_translate hG (core_null hG j) hgYG
        Xmass := by rw [measureReal_translate hG (core_closed hG i).measurableSet hgXG, core_mass hG hα i]
        Ymass := by rw [measureReal_translate hG (core_closed hG j).measurableSet hgYG, core_mass hG hα j]
        Xband := hXb
        Yband := hYb
        X0 := hX0
        Y0 := hY0
        uX := hu
        uθ := huθ
        yMY := hyM
        yMθ := hyMθ
        M2 := hM2
        a0 := by linarith
        ab := by linarith
        bM := by linarith
        F1 := ?_
        F2 := ?_
        F3 := ?_ }
    · intro p hp hpθ
      apply closed_band_of_null hG hsurj Ycl (by linarith) (by linarith) (by linarith) _ p hp hpθ
      refine measure_mono_null (fun x hx => ?_) (measure_G_compl hG)
      intro hxG
      apply hx.2
      have hxθ : theta χ x ∈ Ioo (C - δ) (1 / 2 - δ) := hx.1
      apply step1 x hxG ⟨by linarith [hxθ.1], by linarith [hxθ.2]⟩
      · exact fun h => notW x ⟨hxθ.1, by linarith [hxθ.2]⟩ (gint_subset h)
      · intro h
        apply notW (x + u) _ (gint_subset (G := (hG.L.G : Set Amb)) (A := W) h)
        rw [hθu x (by linarith [hxθ.2])]; exact ⟨by linarith [hxθ.1], by linarith [hxθ.2]⟩
    · intro s hs hsθ
      have hsG : s ∈ hG.L.G := by
        obtain ⟨x, hx, y, hy, rfl⟩ := hs; exact hG.L.G.add_mem (XG hx) (YG hy)
      apply step1 s hsG ⟨hsθ.1, by linarith [hsθ.2]⟩ (hSW s hs)
      intro h
      apply notW (s + u) _ (gint_subset (G := (hG.L.G : Set Amb)) (A := W) h)
      rw [hθu s (by linarith [hsθ.2])]; exact ⟨by linarith [hsθ.1], by linarith [hsθ.2]⟩
    · intro s hs hsθ
      have hsG : s ∈ hG.L.G := by
        obtain ⟨x, hx, y, hy, rfl⟩ := hs; exact hG.L.G.add_mem (XG hx) (YG hy)
      have hpθ : theta χ (s - u) = theta χ s - 1 / 2 := by
        rw [theta_sub χ (by rw [huθ]; linarith [hsθ.1]), huθ]
      apply step1 (s - u) (hG.L.G.sub_mem hsG huG) (by rw [hpθ]; exact ⟨by linarith [hsθ.1],
        by linarith [hsθ.2]⟩)
      · exact fun h => notW (s - u) (by rw [hpθ]; exact ⟨by linarith [hsθ.1], by linarith [hsθ.2]⟩)
          (gint_subset h)
      · rw [sub_add_cancel]; exact hSW s hs

/-- **Exactly one tight side, one half**: the third trace lies in an arc shorter than `1/2`. -/
theorem one_tight_half (hHT : ¬ HalfTurn F) (hNI : NoIntIsoStmt) (hα : hG.α = 1 / 4)
    (χ : Character hG.L.G) (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) {gX u : Amb}
    (hgX : gX ∈ hG.Cr.core i)
    (hXb : ∀ x ∈ (fun x => x + gX) ⁻¹' hG.Cr.core i, theta χ.χ x ∈ Icc 0 (1 / 2))
    (hu : u ∈ (fun x => x + gX) ⁻¹' hG.Cr.core i) (huθ : theta χ.χ u = 1 / 2)
    (hcj : ∃ c L, 0 ≤ L ∧ L < 1 / 2 ∧ χ.χ '' hG.Cr.core j ⊆ arc c L)
    (hck : ∃ c L, 0 ≤ L ∧ L < 1 / 2 ∧ χ.χ '' hG.Cr.core k ⊆ arc c L) :
    ∃ c ℓ : ℝ, 0 ≤ ℓ ∧ ℓ < 1 / 2 ∧ χ.χ '' hG.Cr.K k ⊆ ((↑) : ℝ → 𝕋) '' Icc c (c + ℓ) := by
  have hsurj := surj_of_connected hG.L.closed hG.L.connected χ.χ χ.nontrivial
  obtain ⟨cj, Lj, hLj0, hLj, hcovj⟩ := hcj
  obtain ⟨gY, hgY, M, hM4, hM2, hYb, yM, hyM, hyMθ⟩ := cover_data hG hα hsurj j hLj0 hLj hcovj
  obtain ⟨c, C, hC0, hC, hcov⟩ := hck
  obtain ⟨a, b, hba, D⟩ := steps12 hG hα hsurj hij hjk hik hgX hgY hXb hu huθ hYb hyM hyMθ hM4 hM2
    hC0 hC hcov
  have hgXG := core_subset_G hG i hgX
  have hgYG := core_subset_G hG j hgY
  set g := gX + gY
  have hgG : g ∈ hG.L.G := hG.L.G.add_mem hgXG hgYG
  -- `Y` is not a full band
  have hnf : ¬ FullY hG χ.χ ((fun x => x + gY) ⁻¹' hG.Cr.core j) M := by
    intro hF
    have hYeq : (fun x => x + gY) ⁻¹' hG.Cr.core j = (hG.L.G : Set Amb) ∩ theta χ.χ ⁻¹' Icc 0 M := by
      ext x; constructor
      · intro hx; exact ⟨D.YG hx, hYb x hx⟩
      · rintro ⟨hxG, hxθ⟩; exact hF x hxG hxθ
    have hM : M = 1 / 4 := by
      have := D.Ymass
      rw [hYeq, measureReal_G_inter hG, measureReal_theta_Icc hG hsurj le_rfl (by linarith),
        sub_zero, max_eq_left (by linarith)] at this
      exact this
    apply no_full_band' hHT hNI hG hα χ j (theta χ.χ gY)
    ext x; constructor
    · intro hx
      have hxY : x - gY ∈ (fun x => x + gY) ⁻¹' hG.Cr.core j := by simpa using hx
      have hb := hYb _ hxY
      refine ⟨core_subset_G hG j hx, theta χ.χ gY + theta χ.χ (x - gY),
        ⟨by linarith [hb.1], by rw [← hM]; linarith [hb.2]⟩, ?_⟩
      rw [AddCircle.coe_add, ← chi_eq_theta, ← chi_eq_theta, ← map_add]; congr 1; abel
    · rintro ⟨hxG, s, hs, hse⟩
      have hθ : theta χ.χ (x - gY) = s - theta χ.χ gY := by
        apply theta_eq_of_chi χ.χ (by linarith [hs.1]) (by linarith [hs.2])
        rw [map_sub, ← hse, chi_eq_theta χ.χ gY, AddCircle.coe_sub]
      have := hF (x - gY) (hG.L.G.sub_mem hxG hgYG) (by
        rw [hθ, hM]; exact ⟨by linarith [hs.1], by linarith [hs.2]⟩)
      simpa using this
  have hband := D.band hnf
  refine ⟨-1 - a - theta χ.χ g, a + 1 / 2 - b, by linarith [D.ab, D.bM, D.M2], by linarith, ?_⟩
  rintro _ ⟨κ, hκ, rfl⟩
  have hκG := K_subset_G hG hα k i j (Ne.symm hik) hij (Ne.symm hjk) hκ
  set z := -κ - g
  have hzG : z ∈ hG.L.G := hG.L.G.sub_mem (hG.L.G.neg_mem hκG) hgG
  have hnot : theta χ.χ z ∉ Ioo a (1 / 2 + b) := by
    intro hz
    obtain ⟨x, hx, y, hy, hxy⟩ := hband z hzG hz
    rw [gint_translate hG hgXG, gint_core] at hx
    rw [gint_translate hG hgYG, gint_core] at hy
    apply not_neg_trace hG hij hjk hik hκ
    refine ⟨x + gX, hx, y + gY, hy, ?_⟩
    have hxy' : x + y = z := hxy
    show x + gX + (y + gY) = -κ
    rw [show x + gX + (y + gY) = (x + y) + g by simp only [g]; abel, hxy']; simp only [z]; abel
  have hχ : χ.χ κ = ((-theta χ.χ z - theta χ.χ g : ℝ) : 𝕋) := by
    have : κ = -z - g := by simp only [z]; abel
    rw [this, map_sub, map_neg, chi_eq_theta χ.χ z, chi_eq_theta χ.χ g, AddCircle.coe_sub,
      AddCircle.coe_neg]
  have h0 := theta_nonneg χ.χ z
  have h1 := theta_lt_one χ.χ z
  have hab := D.ab
  have hbM := D.bM
  have hM2' := D.M2
  have ha0 := D.a0
  by_cases hz : 1 / 2 + b ≤ theta χ.χ z
  · exact ⟨-theta χ.χ z - theta χ.χ g, ⟨by linarith, by linarith⟩, hχ.symm⟩
  · have hz' : theta χ.χ z ≤ a := by
      by_contra h; push_neg at h hz; exact hnot ⟨h, hz⟩
    refine ⟨-theta χ.χ z - theta χ.χ g - 1, ⟨by linarith, by linarith⟩, ?_⟩
    rw [hχ]; exact coe_sub_one' _

/-- **The case "exactly one tight side"** of w5 Proposition prop:four. -/
theorem one_tight_side (hHT : ¬ HalfTurn F) (hPD : PairDiam F) (hNI : NoIntIsoStmt)
    (hα : hG.α = 1 / 4) (χ : Character hG.L.G) (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k)
    {gX u : Amb} (hgX : gX ∈ hG.Cr.core i)
    (hXb : ∀ x ∈ (fun x => x + gX) ⁻¹' hG.Cr.core i, theta χ.χ x ∈ Icc 0 (1 / 2))
    (hu : u ∈ (fun x => x + gX) ⁻¹' hG.Cr.core i) (huθ : theta χ.χ u = 1 / 2)
    (hcj : ∃ c L, 0 ≤ L ∧ L < 1 / 2 ∧ χ.χ '' hG.Cr.core j ⊆ arc c L)
    (hck : ∃ c L, 0 ≤ L ∧ L < 1 / 2 ∧ χ.χ '' hG.Cr.core k ⊆ arc c L) : False := by
  obtain ⟨c₁, ℓ₁, h₁0, h₁, hK₁⟩ := one_tight_half hG hHT hNI hα χ hij hjk hik hgX hXb hu huθ hcj hck
  obtain ⟨c₂, ℓ₂, h₂0, h₂, hK₂⟩ :=
    one_tight_half hG hHT hNI hα χ hik (Ne.symm hjk) hij hgX hXb hu huθ hck hcj
  exact no_pair_trace_windows hG hPD χ j k hjk c₂ c₁ ℓ₂ ℓ₁ h₂0 h₁0 (by linarith) hK₂ hK₁

end BridgePlan.Windows
