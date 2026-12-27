import P.Bridge.Windows.ThreeTight6
import P.Bridge.Windows.Fibres
import P.Bridge.Windows.IndexTwo

/-!
# Slices over the kernel: Tonelli on `G × H` (replaces the disintegration G13 for w5 Steps 7–8)

`H = G ∩ ker χ`, compact, with Haar probability `haarH H`. `lintegral_fibre`: for measurable `A`,
`μ A = ∫⁻ g, haarH H (fibre H g A) ∂μ` (Tonelli on `Amb × H` and the invariance of `μ` under `H ⊆ G`).
`fibre_translate`: slice masses depend only on the coset. `fibre_band`: slices of `A ∩ θ⁻¹ E`.
`cmp_ge`, `cmp_le`: bounds for the slice masses over phases in `E` bound `μ (A ∩ θ⁻¹ E)`.
-/

open Set MeasureTheory Topology Filter
open scoped Pointwise ENNReal

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace BridgePlan.Windows

local notation "𝕋" => UnitAddCircle

variable {F : FailSeq} (hG : GoodLimit F) (χ : ContinuousAddMonoidHom Amb 𝕋)

/-- `H = G ∩ ker χ` is compact. -/
lemma compact_kerIn : CompactSpace (kerIn hG.L.G χ) :=
  isCompact_iff_compactSpace.1 (isClosed_kerIn hG.L.closed χ).isCompact

lemma theta_add_ker {g : Amb} (h : kerIn hG.L.G χ) : theta χ (g + (h : Amb)) = theta χ g := by
  have hh : χ (h : Amb) = 0 := h.2.2
  unfold theta; rw [map_add, hh, add_zero]

section
variable {hG χ}
attribute [local instance] compact_kerIn

/-- **Tonelli formula** for slices. -/
theorem lintegral_fibre {A : Set Amb} (hA : MeasurableSet A) :
    ∫⁻ g, haarH (kerIn hG.L.G χ) (fibre (kerIn hG.L.G χ) g A) ∂(hG.L.μ : Measure Amb) =
      (hG.L.μ : Measure Amb) A := by
  set H := kerIn hG.L.G χ
  set f : Amb → H → ℝ≥0∞ := fun g h => A.indicator 1 (g + (h : Amb))
  have hcont : Continuous fun p : Amb × H => p.1 + (p.2 : Amb) :=
    continuous_fst.add (continuous_subtypeVal.comp continuous_snd)
  have hf : Measurable (Function.uncurry f) :=
    (measurable_one.indicator hA).comp hcont.measurable
  have hfib : ∀ g, haarH H (fibre H g A) = ∫⁻ h, f g h ∂(haarH H) := by
    intro g
    have hm : MeasurableSet (fibre H g A) :=
      hA.preimage ((continuous_const.add continuous_subtypeVal).measurable)
    rw [← lintegral_indicator_one hm]
    rfl
  rw [lintegral_congr fun g => hfib g, lintegral_lintegral_swap hf.aemeasurable]
  have hinner : ∀ h : H, ∫⁻ g, f g h ∂(hG.L.μ : Measure Amb) = (hG.L.μ : Measure Amb) A := by
    intro h
    have hm : MeasurableSet ((fun x => x + (h : Amb)) ⁻¹' A) :=
      hA.preimage (continuous_id.add continuous_const).measurable
    have := lintegral_indicator_one (μ := (hG.L.μ : Measure Amb)) hm
    rw [measure_preimage_add hG hA h.2.1] at this
    rw [← this]; rfl
  rw [lintegral_congr fun h => hinner h, lintegral_const, haarH_univ, mul_one]

/-- Slice masses depend only on the coset. -/
lemma fibre_translate (g : Amb) (h₀ : kerIn hG.L.G χ) (A : Set Amb) :
    haarH (kerIn hG.L.G χ) (fibre (kerIn hG.L.G χ) (g + (h₀ : Amb)) A) =
      haarH (kerIn hG.L.G χ) (fibre (kerIn hG.L.G χ) g A) := by
  have : fibre (kerIn hG.L.G χ) (g + (h₀ : Amb)) A =
      (fun h => h₀ + h) ⁻¹' fibre (kerIn hG.L.G χ) g A := by
    ext h; simp [fibre, add_assoc]
  rw [this, MeasureTheory.measure_preimage_add]

open scoped Classical in
/-- Slices of `A ∩ θ⁻¹ E`. -/
lemma fibre_band (g : Amb) (A : Set Amb) (E : Set ℝ) :
    fibre (kerIn hG.L.G χ) g (A ∩ theta χ ⁻¹' E) =
      if theta χ g ∈ E then fibre (kerIn hG.L.G χ) g A else ∅ := by
  ext h
  simp only [fibre, mem_setOf_eq, mem_inter_iff, mem_preimage, theta_add_ker hG χ h]
  split_ifs with hE <;> simp [hE]

lemma ae_G : ∀ᵐ g ∂(hG.L.μ : Measure Amb), g ∈ (hG.L.G : Set Amb) := by
  rw [ae_iff]; exact measure_G_compl hG

/-- **Lower comparison.** -/
theorem cmp_ge {A : Set Amb} (hA : MeasurableSet A) {E : Set ℝ} (hE : MeasurableSet E) {c : ℝ≥0∞}
    (hc : ∀ g ∈ hG.L.G, theta χ g ∈ E → c ≤ haarH (kerIn hG.L.G χ) (fibre (kerIn hG.L.G χ) g A)) :
    c * (hG.L.μ : Measure Amb) (theta χ ⁻¹' E) ≤ (hG.L.μ : Measure Amb) (A ∩ theta χ ⁻¹' E) := by
  have hmE : MeasurableSet (theta χ ⁻¹' E) := measurable_theta χ hE
  rw [← lintegral_fibre (hA.inter hmE), ← lintegral_indicator_const hmE]
  refine lintegral_mono_ae ?_
  filter_upwards [ae_G] with g hg
  rw [fibre_band]
  by_cases hgE : theta χ g ∈ E
  · rw [indicator_of_mem (show g ∈ theta χ ⁻¹' E from hgE), if_pos hgE]; exact hc g hg hgE
  · rw [indicator_of_notMem (show g ∉ theta χ ⁻¹' E from hgE)]; exact bot_le

/-- **Upper comparison.** -/
theorem cmp_le {A : Set Amb} (hA : MeasurableSet A) {E : Set ℝ} (hE : MeasurableSet E) {c : ℝ≥0∞}
    (hc : ∀ g ∈ hG.L.G, theta χ g ∈ E → haarH (kerIn hG.L.G χ) (fibre (kerIn hG.L.G χ) g A) ≤ c) :
    (hG.L.μ : Measure Amb) (A ∩ theta χ ⁻¹' E) ≤ c * (hG.L.μ : Measure Amb) (theta χ ⁻¹' E) := by
  have hmE : MeasurableSet (theta χ ⁻¹' E) := measurable_theta χ hE
  rw [← lintegral_fibre (hA.inter hmE), ← lintegral_indicator_const hmE]
  refine lintegral_mono_ae ?_
  filter_upwards [ae_G] with g hg
  rw [fibre_band]
  by_cases hgE : theta χ g ∈ E
  · rw [indicator_of_mem (show g ∈ theta χ ⁻¹' E from hgE), if_pos hgE]; exact hc g hg hgE
  · rw [if_neg hgE]; simp

end

end BridgePlan.Windows
