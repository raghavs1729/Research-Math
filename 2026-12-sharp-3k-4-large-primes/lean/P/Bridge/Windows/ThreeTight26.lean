import P.Bridge.Windows.ThreeTight25

/-!
# Three tight cores, case B2: phases and slices of the exterior parts (w5 Step 8, exterior case)

`phase_mem_gen`: a closed set with positive mass around a phase attains it.
`slice_mono_low_ext`, `slice_mono_up_ext`: along the exterior motions, slice masses of a lower part do
not increase with the phase, those of an upper part do not decrease (helper points of exact phase).
-/

open Set MeasureTheory Topology Filter
open scoped Pointwise ENNReal

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace BridgePlan.Windows

local notation "𝕋" => UnitAddCircle

variable {F : FailSeq} {hG : GoodLimit F} {χ : ContinuousAddMonoidHom Amb 𝕋}

attribute [local instance] compact_kerIn

/-- **Positive mass around a phase: the phase is attained.** -/
lemma phase_mem_gen {P : Set Amb} (hP : IsClosed P) {w : ℝ} (hw0 : 0 < w) (hw1 : w < 1)
    (hpos : ∀ δ > 0, δ < min w (1 - w) → 0 < hm hG χ P (Icc (w - δ) (w + δ))) :
    ∃ x ∈ P, theta χ x = w := by
  have hcpt : IsClosed (χ '' P) := (hP.isCompact.image χ.continuous).isClosed
  have hmem : ((w : ℝ) : 𝕋) ∈ χ '' P := by
    by_contra hnot
    have hU : IsOpen (((↑) : ℝ → 𝕋) ⁻¹' (χ '' P)ᶜ) :=
      hcpt.isOpen_compl.preimage (AddCircle.continuous_mk' 1)
    obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 hU w hnot
    set δ' := min δ (min w (1 - w)) / 2 with hδ'
    have hm0 : 0 < min δ (min w (1 - w)) := lt_min hδ (lt_min hw0 (by linarith))
    have hδ'0 : 0 < δ' := by positivity
    have hδ'1 : δ' < δ := by have := min_le_left δ (min w (1 - w)); linarith
    have hδ'2 : δ' < min w (1 - w) := by have := min_le_right δ (min w (1 - w)); linarith
    have hempty : theta χ ⁻¹' Icc (w - δ') (w + δ') ∩ P = ∅ := by
      ext x
      simp only [mem_inter_iff, mem_preimage, mem_empty_iff_false, iff_false, not_and]
      intro hxθ hx
      have hb : theta χ x ∈ Metric.ball w δ := by
        rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith [hxθ.1, hxθ.2]
      exact hball hb ⟨x, hx, chi_eq_theta χ x⟩
    have h1 := hpos δ' hδ'0 hδ'2
    unfold hm at h1
    rw [hempty, measureReal_empty] at h1
    exact lt_irrefl _ h1
  obtain ⟨x, hx, hχx⟩ := hmem
  exact ⟨x, hx, theta_eq_of_chi χ hw0.le hw1 hχx⟩

namespace T3Data

variable {X Y Z KX KY KZ : Set Amb} {uX uY uZ q : Amb}
  (D : T3Data hG χ X Y Z KX KY KZ uX uY uZ q)
include D

/-- **Exterior lower slices do not increase with the phase.** -/
lemma slice_mono_low_ext (ht : 1 / 2 < theta χ q) {P N L KP : Set Amb} (hP : IsClosed P)
    (hL : IsClosed L) (hPG : P ⊆ hG.L.G) (hNG : N ⊆ hG.L.G) (hPK : P ⊆ KP)
    (hLn : (hG.L.μ : Measure Amb) (L \ gint hG.L.G L) = 0)
    (hT : ∀ a ∈ KP, ∀ b ∈ N, q - (a + b) ∉ gint hG.L.G L) {u : Amb} (hu : u ∈ N)
    (huθ : theta χ u = 1 / 2)
    (hmP : hm hG χ P (Icc 0 (theta χ q - 1 / 2)) = (theta χ q - 1 / 2) / 2)
    (hmL : hm hG χ L (Icc 0 (theta χ q - 1 / 2)) = (theta χ q - 1 / 2) / 2)
    (hNph : ∀ w ∈ Ioo 0 (1 / 2 : ℝ), ∃ y ∈ N, theta χ y = w)
    {g g' : Amb} (hg : g ∈ hG.L.G) (hg' : g' ∈ hG.L.G) (h0 : 0 < theta χ g)
    (hle : theta χ g ≤ theta χ g') (h1 : theta χ g' < theta χ q - 1 / 2) :
    haarH (kerIn hG.L.G χ) (fibre (kerIn hG.L.G χ) g' P) ≤
      haarH (kerIn hG.L.G χ) (fibre (kerIn hG.L.G χ) g P) := by
  set H := kerIn hG.L.G χ
  have ht1 := theta_lt_one χ q
  have huG := hNG hu
  rcases hle.eq_or_lt with heq | hlt
  · have hk := mem_kerIn_of_theta hg hg' heq
    have := fibre_translate g' ⟨g - g', hk⟩ P
    simp only [add_sub_cancel] at this
    rw [this]
  · set w := theta χ g' - theta χ g with hw
    obtain ⟨y, hyN, hyθ⟩ := hNph (1 / 2 - w) ⟨by linarith, by linarith⟩
    have hyG := hNG hyN
    -- `g' + y - u` has the phase of `g`
    have hθ1 : theta χ (g' + y - u) = theta χ g := by
      apply theta_eq_of_chi χ h0.le (theta_lt_one χ g)
      rw [map_sub, map_add, chi_eq_theta χ g', chi_eq_theta χ y, chi_eq_theta χ u, hyθ, huθ,
        ← AddCircle.coe_add, ← AddCircle.coe_sub]
      congr 1; rw [hw]; ring
    have hsub : fibre H g' P ⊆ fibre H (g' + y - u) P := by
      intro f hf
      have hf' : g' + (f : Amb) ∈ P := hf
      have hθ : theta χ (g' + (f : Amb) + y - u) = theta χ g := by
        rw [show g' + (f : Amb) + y - u = g' + y - u + (f : Amb) by abel, theta_add_ker hG χ f, hθ1]
      have := D.motion_low_gen ht hP hL hPG hNG hPK hLn hT hu huθ hmP hmL hf' hyN
        (by rw [hθ]; exact ⟨h0, by linarith⟩)
      show g' + y - u + (f : Amb) ∈ P
      rwa [show g' + y - u + (f : Amb) = g' + (f : Amb) + y - u by abel]
    have hk := mem_kerIn_of_theta hg (hG.L.G.sub_mem (hG.L.G.add_mem hg' hyG) huG) hθ1.symm
    have := fibre_translate (g' + y - u) ⟨g - (g' + y - u), hk⟩ P
    simp only [add_sub_cancel] at this
    rw [this]
    exact measure_mono hsub

/-- **Exterior upper slices do not decrease with the phase.** -/
lemma slice_mono_up_ext (ht : 1 / 2 < theta χ q) {P N L KP : Set Amb} (hP : IsClosed P)
    (hL : IsClosed L) (hPG : P ⊆ hG.L.G) (hNG : N ⊆ hG.L.G) (hPK : P ⊆ KP) (hN0 : (0 : Amb) ∈ N)
    (hLn : (hG.L.μ : Measure Amb) (L \ gint hG.L.G L) = 0)
    (hT : ∀ a ∈ KP, ∀ b ∈ N, q - (a + b) ∉ gint hG.L.G L)
    (hmP : hm hG χ P (Icc (theta χ q - 1 / 2) (1 / 2)) = (1 - theta χ q) / 2)
    (hmL : hm hG χ L (Icc (theta χ q - 1 / 2) (1 / 2)) = (1 - theta χ q) / 2)
    (hNph : ∀ w ∈ Ioo 0 (1 / 2 : ℝ), ∃ y ∈ N, theta χ y = w)
    {g g' : Amb} (hg : g ∈ hG.L.G) (hg' : g' ∈ hG.L.G) (h0 : theta χ q - 1 / 2 < theta χ g)
    (hle : theta χ g ≤ theta χ g') (h1 : theta χ g' < 1 / 2) :
    haarH (kerIn hG.L.G χ) (fibre (kerIn hG.L.G χ) g P) ≤
      haarH (kerIn hG.L.G χ) (fibre (kerIn hG.L.G χ) g' P) := by
  set H := kerIn hG.L.G χ
  have ht1 := theta_lt_one χ q
  rcases hle.eq_or_lt with heq | hlt
  · have hk := mem_kerIn_of_theta hg' hg heq.symm
    have := fibre_translate g ⟨g' - g, hk⟩ P
    simp only [add_sub_cancel] at this
    rw [this]
  · set w := theta χ g' - theta χ g with hw
    obtain ⟨y, hyN, hyθ⟩ := hNph w ⟨by linarith, by linarith⟩
    have hyG := hNG hyN
    have hθ1 : theta χ (g + y) = theta χ g' := by
      rw [theta_add χ (by rw [hyθ]; linarith), hyθ, hw]; ring
    have hsub : fibre H g P ⊆ fibre H (g + y) P := by
      intro f hf
      have hf' : g + (f : Amb) ∈ P := hf
      have hθ : theta χ (g + (f : Amb) + y) = theta χ g' := by
        rw [show g + (f : Amb) + y = g + y + (f : Amb) by abel, theta_add_ker hG χ f, hθ1]
      have := D.motion_up_gen ht hP hL hPG hNG hPK hN0 hLn hT hmP hmL hf' hyN
        (by rw [hθ]; exact ⟨by linarith, h1⟩)
      show g + y + (f : Amb) ∈ P
      rwa [show g + y + (f : Amb) = g + (f : Amb) + y by abel]
    have hk := mem_kerIn_of_theta hg' (hG.L.G.add_mem hg hyG) hθ1.symm
    have := fibre_translate (g + y) ⟨g' - (g + y), hk⟩ P
    simp only [add_sub_cancel] at this
    rw [this]
    exact measure_mono hsub

end T3Data

end BridgePlan.Windows
