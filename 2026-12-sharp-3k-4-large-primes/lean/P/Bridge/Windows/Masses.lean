import P.Bridge.Interfaces
import P.Bridge.Windows.HalfChar
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

/-!
# Masses of the cores and the circle chart (w5 Step C4 "Normalization")

* `measure_D`, `measure_core`: `μ(D i) = μ(core i) = α, α, 1 − 3α` (weak convergence tested on `1`).
* `map_eq_volume`: a character mapping `G` onto `𝕋` pushes `μ` to Lebesgue measure (uniqueness of Haar).
* `volume_image`: if moreover the character is injective on `G`, it preserves the measure of closed
  subsets of `G`.
-/

open MeasureTheory Filter Topology Set

namespace BridgePlan.Windows

local notation "𝕋" => UnitAddCircle

variable {F : FailSeq}

/-- The limiting relative sizes: `α, α, 1 − 3α`. -/
def sizeLim (α : ℝ) : Fin 3 → ℝ
  | 0 => α
  | 1 => α
  | 2 => 1 - 3 * α

lemma tendsto_size (hG : GoodLimit F) (i : Fin 3) :
    Tendsto (fun n => ((F.X i n).card : ℝ) / F.p n) Uf (𝓝 (sizeLim hG.α i)) := by
  fin_cases i
  · exact hG.sizeA
  · exact hG.sizeB
  · exact hG.sizeC

/-- **Masses of the density sets.** -/
theorem measure_D (hG : GoodLimit F) (i : Fin 3) :
    ((hG.L.μ : Measure Amb) (hG.Cr.D i)).toReal = sizeLim hG.α i := by
  have hw := hG.Cr.weak i (ContinuousMap.const Amb 1)
  have h1 : (fun n => gridAvg (hG.L.φ n) (F.X i n) (ContinuousMap.const Amb 1)) =
      fun n => ((F.X i n).card : ℝ) / F.p n := by
    funext n
    simp [gridAvg, div_eq_inv_mul]
  rw [h1] at hw
  have h2 : (∫ x in hG.Cr.D i, (ContinuousMap.const Amb (1 : ℝ)) x ∂(hG.L.μ : Measure Amb)) =
      ((hG.L.μ : Measure Amb) (hG.Cr.D i)).toReal := by
    simp [Measure.real]
  rw [h2] at hw
  exact tendsto_nhds_unique hw (tendsto_size hG i)

/-- **Masses of the cores.** -/
theorem measure_core (hG : GoodLimit F) (i : Fin 3) :
    ((hG.L.μ : Measure Amb) (hG.Cr.core i)).toReal = sizeLim hG.α i := by
  rw [← measure_congr (hG.aeD i)]
  exact measure_D hG i

/-- **The push-forward of `μ` by a character onto `𝕋` is Lebesgue measure.** -/
theorem map_eq_volume (hG : GoodLimit F) (χ : ContinuousAddMonoidHom Amb 𝕋)
    (hsurj : ∀ y : 𝕋, ∃ g ∈ hG.L.G, χ g = y) :
    (hG.L.μ : Measure Amb).map χ = (volume : Measure 𝕋) := by
  set μ : Measure Amb := (hG.L.μ : Measure Amb)
  set ν := μ.map χ with hν
  have hχm : Measurable χ := χ.continuous.measurable
  have : IsFiniteMeasure ν := by rw [hν]; infer_instance
  have : ν.IsAddLeftInvariant := by
    constructor
    intro t
    obtain ⟨g, hg, rfl⟩ := hsurj t
    rw [hν, Measure.map_map (measurable_const_add _) hχm]
    have : ((fun x => χ g + x) ∘ χ) = χ ∘ fun x => x + g := by
      funext x; simp [add_comm]
    rw [this, ← Measure.map_map hχm (measurable_add_const g), hG.L.invariant g hg]
  have h := Measure.isAddLeftInvariant_eq_smul ν (volume : Measure 𝕋)
  have huniv : ν univ = 1 := by
    rw [hν, Measure.map_apply hχm MeasurableSet.univ, preimage_univ]; exact measure_univ
  rw [h] at huniv ⊢
  rw [smul_apply, AddCircle.measure_univ, ENNReal.ofReal_one, ENNReal.smul_def, smul_eq_mul,
    mul_one] at huniv
  have hc : ν.addHaarScalarFactor volume = 1 := by exact_mod_cast huniv
  rw [hc, one_smul]

/-- **A character bijective from `G` onto `𝕋` preserves the measure of closed subsets of `G`.** -/
theorem volume_image (hG : GoodLimit F) (χ : ContinuousAddMonoidHom Amb 𝕋)
    (hsurj : ∀ y : 𝕋, ∃ g ∈ hG.L.G, χ g = y) (hinj : ∀ g ∈ hG.L.G, χ g = 0 → g = 0)
    (S : Set Amb) (hS : IsClosed S) (hSG : S ⊆ hG.L.G) :
    volume (χ '' S) = (hG.L.μ : Measure Amb) S := by
  set μ : Measure Amb := (hG.L.μ : Measure Amb)
  have hχm : Measurable χ := χ.continuous.measurable
  have himg : MeasurableSet (χ '' S) :=
    (hS.isCompact.image χ.continuous).isClosed.measurableSet
  rw [← map_eq_volume hG χ hsurj, Measure.map_apply hχm himg]
  -- `χ⁻¹(χ S) ∩ G = S`
  have hGfull : μ (hG.L.G : Set Amb)ᶜ = 0 := hG.L.carried
  have heq : χ ⁻¹' (χ '' S) ∩ (hG.L.G : Set Amb) = S := by
    ext x
    constructor
    · rintro ⟨⟨y, hy, hxy⟩, hx⟩
      have := hinj (x - y) (hG.L.G.sub_mem hx (hSG hy)) (by rw [map_sub, hxy, sub_self])
      rw [sub_eq_zero.1 this]; exact hy
    · intro hx; exact ⟨⟨x, hx, rfl⟩, hSG hx⟩
  calc μ (χ ⁻¹' (χ '' S)) = μ (χ ⁻¹' (χ '' S) ∩ (hG.L.G : Set Amb)) :=
        (measure_inter_conull' (measure_mono_null (fun x hx => hx.2) hGfull)).symm
    _ = μ S := by rw [heq]

end BridgePlan.Windows
