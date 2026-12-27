import P.Bridge.Windows.OneTight3

/-!
# w5 at four, "at least two tight sides" with the third cover `c < 1/2`: filling lemmas

`fill_generic`: inside an open band `B`, if `G ∩ B` minus the interiors of two closed sets `W₁, W₂`
(disjoint inside `B`) lies a.e. in a closed set `Q`, then pointwise (w5's frontier argument).
`fill_half`: w5 Step 1 of "exactly one tight side" for a set `Q` over `[0,1/2]` (tight or not): if `Q`
avoids `int W` and `int W - u` (`u` over `1/2`, `W` of mass `1/4` in an arc shorter than `1/2`), then
`(0,1/2)* ∖ (int W ∪ (int W - u)) ⊆ Q`.
-/

open Set MeasureTheory Topology Filter
open scoped Pointwise

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace BridgePlan.Windows

local notation "𝕋" => UnitAddCircle
local notation "arc" => CirclePlan.arc 1

variable {F : FailSeq} (hG : GoodLimit F) {χ : ContinuousAddMonoidHom Amb 𝕋}

/-- **Filling, pointwise from almost everywhere.** -/
lemma fill_generic {Q B W₁ W₂ : Set Amb} (hQ : IsClosed Q) (hB : IsOpen B) (hW₁ : IsClosed W₁)
    (hW₂ : IsClosed W₂) (hdisj : ∀ p ∈ B, p ∈ W₁ → p ∈ W₂ → False)
    (hae : (hG.L.μ : Measure Amb)
      ((((hG.L.G : Set Amb) ∩ B) \ (gint hG.L.G W₁ ∪ gint hG.L.G W₂)) \ Q) = 0) :
    ∀ p ∈ hG.L.G, p ∈ B → p ∉ gint hG.L.G W₁ → p ∉ gint hG.L.G W₂ → p ∈ Q := by
  set O₀ := B ∩ W₁ᶜ ∩ W₂ᶜ
  have hO₀ : IsOpen O₀ := (hB.inter hW₁.isOpen_compl).inter hW₂.isOpen_compl
  have hO₀Q : O₀ ∩ hG.L.G ⊆ Q := by
    apply subset_of_ae hG hQ hO₀
    refine measure_mono_null (t := ((((hG.L.G : Set Amb) ∩ B) \
      (gint hG.L.G W₁ ∪ gint hG.L.G W₂)) \ Q) ∪ (hG.L.G : Set Amb)ᶜ) ?_
      (measure_union_null hae (measure_G_compl hG))
    intro x hx
    by_cases hxG : x ∈ hG.L.G
    · left
      refine ⟨⟨⟨hxG, hx.1.1.1⟩, ?_⟩, hx.2⟩
      rintro (h | h)
      · exact hx.1.1.2 (gint_subset h)
      · exact hx.1.2 (gint_subset h)
    · right; exact hxG
  intro p hp hpB hp1 hp2
  by_cases h1 : p ∈ W₁
  · have h2 : p ∉ W₂ := fun h => hdisj p hpB h1 h
    have hN : IsOpen (B ∩ W₂ᶜ) := hB.inter hW₂.isOpen_compl
    have hcl := hN.inter_closure ⟨⟨hpB, h2⟩, mem_closure_compl_of_not_gint hG hp hp1⟩
    exact closure_minimal (fun x (hx : x ∈ (B ∩ W₂ᶜ) ∩ ((hG.L.G : Set Amb) \ W₁)) =>
      hO₀Q ⟨⟨⟨hx.1.1, hx.2.2⟩, hx.1.2⟩, hx.2.1⟩) hQ hcl
  · by_cases h2 : p ∈ W₂
    · have hN : IsOpen (B ∩ W₁ᶜ) := hB.inter hW₁.isOpen_compl
      have hcl := hN.inter_closure ⟨⟨hpB, h1⟩, mem_closure_compl_of_not_gint hG hp hp2⟩
      exact closure_minimal (fun x (hx : x ∈ (B ∩ W₁ᶜ) ∩ ((hG.L.G : Set Amb) \ W₂)) =>
        hO₀Q ⟨⟨⟨hx.1.1, hx.1.2⟩, hx.2.2⟩, hx.2.1⟩) hQ hcl
    · exact hO₀Q ⟨⟨⟨hpB, h1⟩, h2⟩, hp⟩

/-- **w5 Step 1 (filling over `(0,1/2)`)** for a set `Q` over `[0,1/2]`. -/
theorem fill_half (hsurj : ∀ y : 𝕋, ∃ g ∈ hG.L.G, χ g = y) {Q W : Set Amb} {u : Amb}
    (hQG : Q ⊆ hG.L.G) (hQcl : IsClosed Q) (hQm : Measure.real (hG.L.μ : Measure Amb) Q = 1 / 4)
    (hQb : ∀ y ∈ Q, theta χ y ∈ Icc 0 (1 / 2)) (hWcl : IsClosed W)
    (hWm : Measure.real (hG.L.μ : Measure Amb) (gint hG.L.G W) = 1 / 4)
    {cW C : ℝ} (hC0 : 0 ≤ C) (hC : C < 1 / 2) (hWJ : ∀ w ∈ W, χ w ∈ arc cW C)
    (huG : u ∈ hG.L.G) (huθ : theta χ u = 1 / 2)
    (hQW : ∀ y ∈ Q, y ∉ gint hG.L.G W ∧ y + u ∉ gint hG.L.G W) :
    ∀ p ∈ hG.L.G, theta χ p ∈ Ioo 0 (1 / 2) → p ∉ gint hG.L.G W →
      p + u ∉ gint hG.L.G W → p ∈ Q := by
  have hmemG'' : ∀ {h x : Amb}, h ∈ hG.L.G → x + h ∈ hG.L.G → x ∈ hG.L.G :=
    fun {h x} hh hx => by have := hG.L.G.sub_mem hx hh; simpa using this
  have hθu : ∀ p : Amb, theta χ p < 1 / 2 → theta χ (p + u) = theta χ p + 1 / 2 := fun p hp => by
    rw [theta_add χ (by rw [huθ]; linarith), huθ]
  have hdisjW : ∀ p : Amb, p ∈ W → p + u ∈ W → theta χ p < 1 / 2 → False := by
    intro p hp hpu hθp
    have h1 := hWJ p hp
    have h2 := hWJ (p + u) hpu
    rw [chi_eq_theta χ p] at h1
    rw [chi_eq_theta χ (p + u), hθu p hθp] at h2
    exact not_both_half hC0 hC _ h1 h2
  have hWgm : MeasurableSet (gint hG.L.G W) := measurableSet_gint hG.L.closed
  have hV1m : MeasurableSet ((fun x => x + u) ⁻¹' gint hG.L.G W) := hWgm.preimage (measurable_add_const u)
  have hBm : MeasurableSet (theta χ ⁻¹' Ioo (0:ℝ) (1 / 2)) := measurable_theta χ measurableSet_Ioo
  set E := ((hG.L.G : Set Amb) ∩ theta χ ⁻¹' Ioo 0 (1 / 2)) \ (gint hG.L.G W ∪ (fun x => x + u) ⁻¹' gint hG.L.G W)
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
      rw [hV1, measureReal_translate hG ((measurable_theta χ measurableSet_Ioo).inter hWgm) huG]; rfl
    have hV0mass : Measure.real (hG.L.μ : Measure Amb) V₀ = hm hG χ (gint hG.L.G W) (Ioo 0 (1 / 2)) := rfl
    have htot : hm hG χ (gint hG.L.G W) (Icc 0 1) = 1 / 4 := by
      unfold hm
      rw [inter_eq_right.2 (show gint hG.L.G W ⊆ theta χ ⁻¹' Icc 0 1 from
        fun x _ => ⟨theta_nonneg χ x, (theta_lt_one χ x).le⟩), hWm]
    have sp := hm_Icc_split hG hsurj (gint hG.L.G W) hWgm (a := 0) (b := 1 / 2) (c := 1)
      (by norm_num) (by norm_num)
    have e1 := hm_Ioo_eq_Icc hG hsurj (gint hG.L.G W) hWgm (a := 0) (b := 1 / 2) (by norm_num)
    have e2 := hm_Ioo_eq_Icc hG hsurj (gint hG.L.G W) hWgm (a := 1 / 2) (b := 1) (by norm_num)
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
    rw [hEeq, measureReal_sdiff hU ((hBm.inter hWgm).union hV1meas), measureReal_G_inter hG,
      measureReal_theta_Ioo hG hsurj le_rfl (by norm_num), measureReal_union hdisj hV1meas,
      hV0mass, hV1mass, e1, e2, ← sp, htot]
    norm_num
  have hQE : Q ∩ theta χ ⁻¹' Ioo 0 (1 / 2) ⊆ E := by
    rintro y ⟨hy, hyθ⟩
    refine ⟨⟨hQG hy, hyθ⟩, ?_⟩
    rintro (h | h)
    · exact (hQW y hy).1 h
    · exact (hQW y hy).2 h
  have hQmass : Measure.real (hG.L.μ : Measure Amb) (Q ∩ theta χ ⁻¹' Ioo 0 (1 / 2)) = 1 / 4 := by
    rw [← hQm, measureReal_def, measureReal_def]
    congr 1
    apply le_antisymm (measure_mono inter_subset_left)
    calc (hG.L.μ : Measure Amb) Q ≤ (hG.L.μ : Measure Amb)
          ((Q ∩ theta χ ⁻¹' Ioo 0 (1 / 2)) ∪ (theta χ ⁻¹' {0} ∪ theta χ ⁻¹' {1 / 2})) := by
          apply measure_mono
          intro y hy
          have hb := hQb y hy
          by_cases h0 : theta χ y = 0
          · right; left; exact h0
          by_cases h1 : theta χ y = 1 / 2
          · right; right; exact h1
          · left; exact ⟨hy, lt_of_le_of_ne hb.1 (Ne.symm h0), lt_of_le_of_ne hb.2 h1⟩
      _ ≤ _ + (hG.L.μ : Measure Amb) (theta χ ⁻¹' {0} ∪ theta χ ⁻¹' {1 / 2}) := measure_union_le _ _
      _ = _ := by
          rw [measure_union_null (measure_theta_singleton hG hsurj 0)
            (measure_theta_singleton hG hsurj (1 / 2)), add_zero]
  have hEQ : (hG.L.μ : Measure Amb) (E \ Q) = 0 := by
    have h1 : Measure.real (hG.L.μ : Measure Amb) (E \ (Q ∩ theta χ ⁻¹' Ioo 0 (1 / 2))) = 0 := by
      rw [measureReal_sdiff hQE (hQcl.measurableSet.inter hBm), hEmass, hQmass]; norm_num
    rw [measureReal_eq_zero_iff] at h1
    exact measure_mono_null (show E \ Q ⊆ E \ (Q ∩ theta χ ⁻¹' Ioo 0 (1 / 2)) from
      fun x hx => ⟨hx.1, fun h => hx.2 h.1⟩) h1
  have hBo : IsOpen (theta χ ⁻¹' Ioo (0:ℝ) (1 / 2)) := isOpen_theta_preimage χ
    (fun t (ht : t ∈ Ioo (0:ℝ) (1 / 2)) => ⟨ht.1, by linarith [ht.2]⟩) isOpen_Ioo
  have hWu : IsClosed ((fun x => x + u) ⁻¹' W) := hWcl.preimage (continuous_id.add continuous_const)
  intro p hp hpθ hpW hpuW
  refine fill_generic hG hQcl hBo hWcl hWu (fun x hxB h1 h2 => hdisjW x h1 h2 hxB.2) ?_ p hp hpθ hpW
    (by rw [gint_translate hG huG]; exact hpuW)
  rw [gint_translate hG huG]; exact hEQ

end BridgePlan.Windows
