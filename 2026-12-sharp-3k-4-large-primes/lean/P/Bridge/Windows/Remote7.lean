import P.Bridge.Windows.Remote6
import P.Bridge.Windows.ThreeTight31

/-!
# Remote points: the forbidden point of linked data (`q = ∓(g_X + g_Y + g_Z)`)

For `T3Data` whose sides are linked to the cores (`Link`: `X = σ r g_X ⁻¹' core 0`, …), the point `q`
of the avoidance relations is the image of the forbidden sum `0`: `q = -(g_X + g_Y + g_Z)` for
translations, `q = g_X + g_Y + g_Z` for reflections (`q_of_link`). Proof: both points satisfy the
avoidance relation `T_XY`, and the trace identity `K_0 + core 1 = G ∖ (-openCore 2)` shows that the
open core `O = openCore 2` satisfies `O - h ⊆ O` for their difference `h`; by invariance of Haar measure
`O` is then `h`-invariant up to a null set, so `h = 0` by aperiodicity (`aperiodic_open`).
-/

open Set MeasureTheory Topology Filter
open scoped Pointwise

namespace BridgePlan.Windows

local notation "𝕋" => UnitAddCircle

variable {F : FailSeq}

/-- **Aperiodicity of an open core**: `O - h ⊆ O` forces `h = 0`. -/
theorem aperiodic_open (hG : GoodLimit F) (i : Fin 3) {h : Amb} (hh : h ∈ hG.L.G)
    (hsub : ∀ w ∈ hG.Cr.openCore i, w - h ∈ hG.Cr.openCore i) : h = 0 := by
  set μ := (hG.L.μ : Measure Amb)
  set O := hG.Cr.openCore i with hO
  have hOm : MeasurableSet O :=
    hG.L.closed.measurableSet.diff Measure.isClosed_support.measurableSet
  set T := (fun x => x + h) ⁻¹' O with hT
  have hTm : MeasurableSet T := (measurable_add_const h) hOm
  have hTO : T ⊆ O := fun x hx => by simpa using hsub (x + h) hx
  have hμT : μ T = μ O := measure_preimage_add_G hG hh hOm
  have hnull : μ (O \ T) = 0 := by
    rw [measure_diff hTO hTm.nullMeasurableSet (measure_ne_top _ _), hμT, tsub_self]
  have h1 : ∀ᵐ x ∂μ, x ∈ O ↔ x + h ∈ O := by
    have : ∀ᵐ x ∂μ, x ∉ O \ T := measure_eq_zero_iff_ae_notMem.1 hnull
    filter_upwards [this] with x hx
    constructor
    · intro hxO; by_contra hxT; exact hx ⟨hxO, hxT⟩
    · intro hxT; exact hTO hxT
  -- `D i` agrees with `O` almost everywhere
  have hcO : ∀ᵐ x ∂μ, x ∈ hG.Cr.core i ↔ x ∈ O := by
    have hn := core_null hG i
    rw [gint_core] at hn
    have : ∀ᵐ x ∂μ, x ∉ hG.Cr.core i \ O := measure_eq_zero_iff_ae_notMem.1 hn
    filter_upwards [this] with x hx
    constructor
    · intro hxc; by_contra hxO; exact hx ⟨hxc, hxO⟩
    · intro hxO; rw [hO, ← gint_core] at hxO; exact gint_subset hxO
  have hDO : ∀ᵐ x ∂μ, x ∈ hG.Cr.D i ↔ x ∈ O := by
    filter_upwards [hG.aeD i, hcO] with x h1 h2
    exact h1.trans h2
  have hDO' : ∀ᵐ x ∂μ, x + h ∈ hG.Cr.D i ↔ x + h ∈ O := by
    have hmap : Measure.map (fun x => x + h) μ = μ := hG.L.invariant h hh
    have : ∀ᵐ y ∂(Measure.map (fun x => x + h) μ), y ∈ hG.Cr.D i ↔ y ∈ O := by rw [hmap]; exact hDO
    exact ae_of_ae_map (measurable_add_const h).aemeasurable this
  apply hG.aperiodic i h hh
  filter_upwards [h1, hDO, hDO'] with x a b c
  rw [b, c]; exact a

/-- The avoidance relation at two points forces equality (the common step of `q_of_link`). -/
lemma eq_of_avoid (hG : GoodLimit F) {h : Amb} (hh : h ∈ hG.L.G)
    (hav : ∀ v ∈ (hG.L.G : Set Amb), v ∉ -(hG.Cr.openCore 2) → h - v ∉ hG.Cr.openCore 2) : h = 0 := by
  apply aperiodic_open hG 2 hh
  intro w hw
  have hwG : w ∈ hG.L.G := (gint_core hG 2 ▸ gint_subset_G) hw
  by_contra hc
  apply hav (h - w) (hG.L.G.sub_mem hh hwG)
  · intro hm
    rw [Set.mem_neg, neg_sub] at hm
    exact hc hm
  · simpa using hw

namespace T3Data

variable {hG : GoodLimit F} {χ : ContinuousAddMonoidHom Amb 𝕋}
variable {X Y Z KX KY KZ : Set Amb} {uX uY uZ q : Amb}
  (D : T3Data hG χ X Y Z KX KY KZ uX uY uZ q)
include D

/-- **The forbidden point of linked data.** -/
theorem q_of_link {r : Bool} {gX gY gZ : Amb} (hgX : gX ∈ hG.L.G) (hgY : gY ∈ hG.L.G)
    (hgZ : gZ ∈ hG.L.G) (hX : X = σ r gX ⁻¹' hG.Cr.core 0) (hY : Y = σ r gY ⁻¹' hG.Cr.core 1)
    (hZ : Z = σ r gZ ⁻¹' hG.Cr.core 2) (hKX : KX = σ r gX ⁻¹' hG.Cr.K 0) :
    q = if r then gX + gY + gZ else -(gX + gY + gZ) := by
  have hq := D.qG
  have htr := hG.traceEq 0 1 2 (by decide) (by decide) (by decide)
  cases r
  · simp only [Bool.false_eq_true, ite_false]
    have hgint : gint hG.L.G Z = (fun x => x + gZ) ⁻¹' hG.Cr.openCore 2 := by
      rw [hZ]; change gint hG.L.G ((fun x => x + gZ) ⁻¹' hG.Cr.core 2) = _
      rw [gint_translate hG hgZ, gint_core]
    have h0 := eq_of_avoid hG (h := q + (gX + gY + gZ))
      (hG.L.G.add_mem hq (hG.L.G.add_mem (hG.L.G.add_mem hgX hgY) hgZ)) (by
        intro v hv hvO hmem
        have : v ∈ hG.Cr.K 0 + hG.Cr.core 1 := by rw [htr]; exact ⟨hv, hvO⟩
        obtain ⟨k0, hk0, c1, hc1, rfl⟩ := this
        beta_reduce at hmem
        apply D.TXY (k0 - gX) (by rw [hKX]; simp [σ, hk0]) (c1 - gY) (by rw [hY]; simp [σ, hc1])
        rw [hgint, mem_preimage]
        convert hmem using 1; abel)
    exact eq_neg_of_add_eq_zero_left h0
  · simp only [ite_true]
    have hgint : gint hG.L.G Z = (fun x => gZ - x) ⁻¹' hG.Cr.openCore 2 := by
      rw [hZ]; change gint hG.L.G ((fun x => gZ - x) ⁻¹' hG.Cr.core 2) = _
      rw [gint_reflect (hG := hG) hgZ, gint_core]
    have h0 := eq_of_avoid hG (h := gX + gY + gZ - q)
      (hG.L.G.sub_mem (hG.L.G.add_mem (hG.L.G.add_mem hgX hgY) hgZ) hq) (by
        intro v hv hvO hmem
        have : v ∈ hG.Cr.K 0 + hG.Cr.core 1 := by rw [htr]; exact ⟨hv, hvO⟩
        obtain ⟨k0, hk0, c1, hc1, rfl⟩ := this
        beta_reduce at hmem
        apply D.TXY (gX - k0) (by rw [hKX]; simp [σ, hk0]) (gY - c1) (by rw [hY]; simp [σ, hc1])
        rw [hgint, mem_preimage]
        convert hmem using 1; abel)
    exact (sub_eq_zero.1 h0).symm

end T3Data

end BridgePlan.Windows
