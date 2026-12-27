import P.Bridge.Windows.TwoTight2

/-!
# "At least two tight sides", `c < 1/2`: exact comparisons (w5 Step 2)

`exact_le`: if `P₁` avoids `ρ - int P₂`, the masses of `P₁` over `[a,b]` and of `P₂` over the
reflected interval `[θρ - b, θρ - a]` total at most `b - a`. `exact_fill`: when they total exactly
`b - a`, every point over `(a,b)` outside `ρ - int P₂` lies in `P₁` (w5: "for an exact comparison,
`P₁ ∩ (0,D)* = (0,D)* ∖ (ρ - int P₂)`"). `hm_gint`: interiors have the same masses.
-/

open Set MeasureTheory Topology Filter
open scoped Pointwise

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace BridgePlan.Windows

local notation "𝕋" => UnitAddCircle

variable {F : FailSeq} (hG : GoodLimit F) {χ : ContinuousAddMonoidHom Amb 𝕋}
variable (hsurj : ∀ y : 𝕋, ∃ g ∈ hG.L.G, χ g = y)

omit hsurj in
lemma hm_gint {P : Set Amb} (hPm : MeasurableSet P)
    (hnull : (hG.L.μ : Measure Amb) (P \ gint hG.L.G P) = 0) (E : Set ℝ) :
    hm hG χ (gint hG.L.G P) E = hm hG χ P E := by
  unfold hm
  rw [measureReal_def, measureReal_def]
  congr 1
  apply le_antisymm (measure_mono (inter_subset_inter_right _ gint_subset))
  calc (hG.L.μ : Measure Amb) (theta χ ⁻¹' E ∩ P) ≤ (hG.L.μ : Measure Amb)
        ((theta χ ⁻¹' E ∩ gint hG.L.G P) ∪ (P \ gint hG.L.G P)) := by
        apply measure_mono; intro x ⟨hxE, hxP⟩
        by_cases h : x ∈ gint hG.L.G P
        · left; exact ⟨hxE, h⟩
        · right; exact ⟨hxP, h⟩
    _ ≤ _ + _ := measure_union_le _ _
    _ = _ := by rw [hnull, add_zero]

include hsurj

/-- The reflected set over a band has the reflected mass. -/
lemma hm_reflect {P : Set Amb} (hPm : MeasurableSet P) {ρ : Amb} (hρ : ρ ∈ hG.L.G) {a b : ℝ}
    (ha : 0 ≤ a) (hb : b ≤ theta χ ρ) :
    Measure.real (hG.L.μ : Measure Amb) (theta χ ⁻¹' Icc a b ∩ (fun x => ρ - x) ⁻¹' P) =
      hm hG χ P (Icc (theta χ ρ - b) (theta χ ρ - a)) := by
  rw [reflect_band ha hb, hm, measureReal_def, measureReal_def,
    measure_reflect hG ((measurable_theta χ measurableSet_Icc).inter hPm) hρ]

/-- **Comparison inequality.** -/
lemma exact_le {P₁ P₂ : Set Amb} (hP₁m : MeasurableSet P₁) {ρ : Amb} (hρ : ρ ∈ hG.L.G) {a b : ℝ}
    (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ theta χ ρ)
    (hav : ∀ x ∈ P₁, ρ - x ∉ gint hG.L.G P₂) :
    hm hG χ P₁ (Icc a b) + hm hG χ (gint hG.L.G P₂) (Icc (theta χ ρ - b) (theta χ ρ - a)) ≤ b - a := by
  rw [← hm_reflect hG hsurj (measurableSet_gint hG.L.closed) hρ ha hb]
  have hd : Disjoint (theta χ ⁻¹' Icc a b ∩ P₁) (theta χ ⁻¹' Icc a b ∩ (fun x => ρ - x) ⁻¹' gint hG.L.G P₂) := by
    rw [Set.disjoint_left]; rintro x ⟨-, hx⟩ ⟨-, hx'⟩; exact hav x hx hx'
  have hm2 : MeasurableSet (theta χ ⁻¹' Icc a b ∩ (fun x => ρ - x) ⁻¹' gint hG.L.G P₂) :=
    (measurable_theta χ measurableSet_Icc).inter
      ((measurableSet_gint hG.L.closed).preimage (measurable_const.sub measurable_id))
  unfold hm
  rw [← measureReal_union hd hm2]
  calc _ ≤ Measure.real (hG.L.μ : Measure Amb) (theta χ ⁻¹' Icc a b) :=
        measureReal_mono (union_subset inter_subset_left inter_subset_left) (measure_ne_top _ _)
    _ = b - a := by
        rw [measureReal_theta_Icc hG hsurj ha (hb.trans_lt (theta_lt_one χ ρ)), max_eq_left (by linarith)]

/-- **Exact comparison, pointwise.** -/
theorem exact_fill {P₁ P₂ : Set Amb} (hP₁cl : IsClosed P₁) (hP₂cl : IsClosed P₂) {ρ : Amb}
    (hρ : ρ ∈ hG.L.G) {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ theta χ ρ)
    (hav : ∀ x ∈ P₁, ρ - x ∉ gint hG.L.G P₂)
    (hmass : hm hG χ P₁ (Icc a b) + hm hG χ (gint hG.L.G P₂) (Icc (theta χ ρ - b) (theta χ ρ - a)) =
      b - a) :
    ∀ p ∈ hG.L.G, theta χ p ∈ Ioo a b → ρ - p ∉ gint hG.L.G P₂ → p ∈ P₁ := by
  have hb1 : b < 1 := hb.trans_lt (theta_lt_one χ ρ)
  set W := (fun x => ρ - x) ⁻¹' P₂
  have hgW : gint hG.L.G W = (fun x => ρ - x) ⁻¹' gint hG.L.G P₂ := gint_reflect hρ
  have hWcl : IsClosed W := hP₂cl.preimage (continuous_const.sub continuous_id)
  have hBo : IsOpen (theta χ ⁻¹' Ioo a b) := isOpen_theta_preimage χ
    (fun t (ht : t ∈ Ioo a b) => ⟨by linarith [ht.1], by linarith [ht.2]⟩) isOpen_Ioo
  intro p hp hpθ hpW
  refine fill_generic hG hP₁cl hBo hWcl isClosed_empty (fun _ _ _ h => h) ?_ p hp hpθ
    (by rw [hgW]; exact hpW) (fun h => gint_subset h)
  -- the a.e. statement
  set E := theta χ ⁻¹' Icc a b \ (fun x => ρ - x) ⁻¹' gint hG.L.G P₂
  have hE : Measure.real (hG.L.μ : Measure Amb) E = hm hG χ P₁ (Icc a b) := by
    have h1 := measureReal_sdiff (μ := (hG.L.μ : Measure Amb)) (s₁ := theta χ ⁻¹' Icc a b)
      (s₂ := theta χ ⁻¹' Icc a b ∩ (fun x => ρ - x) ⁻¹' gint hG.L.G P₂) inter_subset_left
      ((measurable_theta χ measurableSet_Icc).inter
        ((measurableSet_gint hG.L.closed).preimage (measurable_const.sub measurable_id)))
    rw [diff_self_inter, hm_reflect hG hsurj (measurableSet_gint hG.L.closed) hρ ha hb,
      measureReal_theta_Icc hG hsurj ha hb1, max_eq_left (by linarith)] at h1
    simp only [E]; rw [h1]; linarith
  have hsub : theta χ ⁻¹' Icc a b ∩ P₁ ⊆ E := fun x ⟨hx, hxP⟩ => ⟨hx, hav x hxP⟩
  have hnull : (hG.L.μ : Measure Amb) (E \ P₁) = 0 := by
    have h2 : Measure.real (hG.L.μ : Measure Amb) (E \ (theta χ ⁻¹' Icc a b ∩ P₁)) = 0 := by
      rw [measureReal_sdiff hsub ((measurable_theta χ measurableSet_Icc).inter hP₁cl.measurableSet), hE]
      unfold hm; ring
    rw [measureReal_eq_zero_iff] at h2
    exact measure_mono_null (show E \ P₁ ⊆ E \ (theta χ ⁻¹' Icc a b ∩ P₁) from
      fun x hx => ⟨hx.1, fun h => hx.2 h.2⟩) h2
  refine measure_mono_null (fun x hx => ?_) hnull
  refine ⟨⟨Ioo_subset_Icc_self hx.1.1.2, fun h => hx.1.2 (Or.inl (by rw [hgW]; exact h))⟩, hx.2⟩

end BridgePlan.Windows
