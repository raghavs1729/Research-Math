import P.Bridge.Windows.ThreeTight18

/-!
# Three tight cores, case B: generic lemmas for w5 Step 9

`CptGrp.stab_top`: a stabilizer containing a set of mass `> 1/2` is the whole group, so a nonempty
invariant set is everything (`full_of_stab_top`). `fibre_ge_of_near`: if slices of mass `≥ c` occur
over phases arbitrarily close to that of `b ∈ G`, the fibre over `b` has mass `≥ c` (upper
semicontinuity; slices realized near `b` by the open map `χ`). `exists_big_slice`: a band with mass
above `c` times its length has a slice of mass above `c`.
-/

open Set MeasureTheory Topology Filter
open scoped Pointwise ENNReal

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace BridgePlan.Windows

namespace CptGrp

variable {K : Type*} [AddCommGroup K] [TopologicalSpace K] [IsTopologicalAddGroup K] [CompactSpace K]
variable [MeasurableSpace K] [BorelSpace K] (m : Measure K) [m.IsAddLeftInvariant] [IsFiniteMeasure m]

/-- **A stabilizer of mass `> 1/2` is everything.** -/
theorem stab_top (hm1 : m univ = 1) {F : Set K} (hF : IsClosed F) {S : Set K} (hS : S ⊆ stab F)
    (hmS : ENNReal.ofReal (1 / 2) < m S) : ∀ γ, γ ∈ stab F := by
  intro a
  by_contra ha
  set Γ := stab F
  have hΓc := isClosed_stab hF
  have hmΓ : ENNReal.ofReal (1 / 2) < m Γ := hmS.trans_le (measure_mono hS)
  have hd : Disjoint {h | h - 0 ∈ Γ} {h | h - a ∈ Γ} := by
    rw [Set.disjoint_left]
    intro h h0 ha'
    apply ha
    have := Γ.sub_mem h0 ha'
    rwa [show h - 0 - (h - a) = a by abel] at this
  have hcm : MeasurableSet {h : K | h - a ∈ Γ} := hΓc.measurableSet.preimage
    (continuous_id.sub continuous_const).measurable
  have hU := measure_mono (μ := m) (subset_univ ({h | h - 0 ∈ Γ} ∪ {h | h - a ∈ Γ}))
  rw [measure_union hd hcm, measure_coset', measure_coset', hm1] at hU
  have h2 : ENNReal.ofReal (1 / 2) + ENNReal.ofReal (1 / 2) < m Γ + m Γ :=
    ENNReal.add_lt_add hmΓ hmΓ
  rw [← ENNReal.ofReal_add (by norm_num) (by norm_num), show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num,
    ENNReal.ofReal_one] at h2
  exact absurd (h2.trans_le hU) (lt_irrefl _)

lemma full_of_stab_top {F : Set K} (htop : ∀ γ, γ ∈ stab F) {f₀ : K} (hf₀ : f₀ ∈ F) :
    F = univ := by
  ext h; simp only [mem_univ, iff_true]
  have := ((htop (h - f₀)) f₀ hf₀).1
  rwa [add_sub_cancel] at this

end CptGrp

local notation "𝕋" => UnitAddCircle

variable {F : FailSeq} {hG : GoodLimit F} {χ : ContinuousAddMonoidHom Amb 𝕋}

attribute [local instance] compact_kerIn

/-- **Large slices near a point give a large fibre there** (upper semicontinuity). -/
theorem fibre_ge_of_near (hsurj : ∀ y : 𝕋, ∃ g ∈ hG.L.G, χ g = y) {P : Set Amb} (hP : IsClosed P)
    {b : Amb} (hb : b ∈ hG.L.G) {c : ℝ≥0∞}
    (hnear : ∀ δ > 0, ∃ g ∈ hG.L.G, |theta χ g - theta χ b| < δ ∧
      c ≤ haarH (kerIn hG.L.G χ) (fibre (kerIn hG.L.G χ) g P)) :
    c ≤ haarH (kerIn hG.L.G χ) (fibre (kerIn hG.L.G χ) b P) := by
  set H := kerIn hG.L.G χ
  by_contra hlt
  push_neg at hlt
  have hev := fibre_measure_usc H hP b hlt
  obtain ⟨U, hU, hUev⟩ := hev.exists_mem
  obtain ⟨V, hVU, hVo, hbV⟩ := mem_nhds_iff.1 hU
  have hn := exists_near' hsurj hb hVo hbV
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1 hn
  obtain ⟨g', hg', hθg', hc'⟩ := hnear δ hδ
  obtain ⟨g, ⟨hgV, hgG⟩, hχg⟩ := hball (y := theta χ g') (by rw [Real.dist_eq]; exact hθg')
  have hk : g' - g ∈ H := by
    refine ⟨hG.L.G.sub_mem hg' hgG, ?_⟩
    show χ (g' - g) = 0
    rw [map_sub, hχg, chi_eq_theta χ g', sub_self]
  have := fibre_translate g ⟨g' - g, hk⟩ P
  simp only [add_sub_cancel] at this
  have h1 := hUev g (hVU hgV)
  rw [← this] at h1
  exact absurd (hc'.trans_lt h1) (lt_irrefl _)

/-- **A band above density `c` has a slice above `c`.** -/
lemma exists_big_slice (hsurj : ∀ y : 𝕋, ∃ g ∈ hG.L.G, χ g = y) {P : Set Amb} (hP : MeasurableSet P)
    {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ 1) {c : ℝ} (hc0 : 0 ≤ c)
    (hc : c * (b - a) < Measure.real (hG.L.μ : Measure Amb) (P ∩ theta χ ⁻¹' Ioo a b)) :
    ∃ g ∈ hG.L.G, theta χ g ∈ Ioo a b ∧
      ENNReal.ofReal c < haarH (kerIn hG.L.G χ) (fibre (kerIn hG.L.G χ) g P) := by
  by_contra h
  push_neg at h
  have := cmp_le_real hsurj hP measurableSet_Ioo (fun x hx => ⟨ha.trans hx.1.le, hx.2.trans_le hb⟩)
    hc0 (E := Ioo a b) h
  rw [Real.volume_real_Ioo_of_le hab.le] at this
  linarith

end BridgePlan.Windows
