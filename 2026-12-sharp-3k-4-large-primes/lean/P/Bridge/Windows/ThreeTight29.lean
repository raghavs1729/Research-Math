import P.Bridge.Windows.ThreeTight28

/-!
# Three tight cores, case B2: the exterior parts are `ψ`-bands (w5 Step 8, exterior case)

`half_low_ext`, `half_up_ext`: with a constant profile, the exterior slices have mass `1/2`.
`shape_low_ext`, `shape_up_ext`: the lower (upper) part of a side is a `ψ`-band over `(0,s)`
(`(s,1/2)`), given that the helper's opposite slices have mass `1/2`.
-/

open Set MeasureTheory Topology Filter
open scoped Pointwise ENNReal

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace BridgePlan.Windows

local notation "𝕋" => UnitAddCircle

variable {F : FailSeq} {hG : GoodLimit F} {χ : ContinuousAddMonoidHom Amb 𝕋}

attribute [local instance] compact_kerIn

namespace T3Data

variable {X Y Z KX KY KZ : Set Amb} {uX uY uZ q : Amb}
  (D : T3Data hG χ X Y Z KX KY KZ uX uY uZ q)
include D

lemma half_low_ext (ht : 1 / 2 < theta χ q) {P N L KP : Set Amb} (hP : IsClosed P)
    (hL : IsClosed L) (hPG : P ⊆ hG.L.G) (hNG : N ⊆ hG.L.G) (hPK : P ⊆ KP)
    (hLn : (hG.L.μ : Measure Amb) (L \ gint hG.L.G L) = 0)
    (hT : ∀ a ∈ KP, ∀ b ∈ N, q - (a + b) ∉ gint hG.L.G L) {u : Amb} (hu : u ∈ N)
    (huθ : theta χ u = 1 / 2)
    (hmP : hm hG χ P (Icc 0 (theta χ q - 1 / 2)) = (theta χ q - 1 / 2) / 2)
    (hmL : hm hG χ L (Icc 0 (theta χ q - 1 / 2)) = (theta χ q - 1 / 2) / 2)
    (hNph : ∀ w ∈ Ioo 0 (1 / 2 : ℝ), ∃ y ∈ N, theta χ y = w) (hC : CL (hG := hG) (χ := χ) q P) :
    ∀ g ∈ hG.L.G, theta χ g ∈ Ioo 0 (theta χ q - 1 / 2) →
      haarH (kerIn hG.L.G χ) (fibre (kerIn hG.L.G χ) g P) = ENNReal.ofReal (1 / 2) := by
  have ht1 := theta_lt_one χ q
  intro g hg hθ
  refine slice_half_gen D.surj hP le_rfl (by linarith) hC true (fun g hg g' hg' h0 hle h1 => ?_) hg hθ
  simp only [if_true]
  exact D.slice_mono_low_ext ht hP hL hPG hNG hPK hLn hT hu huθ hmP hmL hNph hg hg' h0 hle h1

lemma half_up_ext (ht : 1 / 2 < theta χ q) {P N L KP : Set Amb} (hP : IsClosed P)
    (hL : IsClosed L) (hPG : P ⊆ hG.L.G) (hNG : N ⊆ hG.L.G) (hPK : P ⊆ KP) (hN0 : (0 : Amb) ∈ N)
    (hLn : (hG.L.μ : Measure Amb) (L \ gint hG.L.G L) = 0)
    (hT : ∀ a ∈ KP, ∀ b ∈ N, q - (a + b) ∉ gint hG.L.G L)
    (hmP : hm hG χ P (Icc (theta χ q - 1 / 2) (1 / 2)) = (1 - theta χ q) / 2)
    (hmL : hm hG χ L (Icc (theta χ q - 1 / 2) (1 / 2)) = (1 - theta χ q) / 2)
    (hNph : ∀ w ∈ Ioo 0 (1 / 2 : ℝ), ∃ y ∈ N, theta χ y = w) (hC : CU (hG := hG) (χ := χ) q P) :
    ∀ g ∈ hG.L.G, theta χ g ∈ Ioo (theta χ q - 1 / 2) (1 / 2) →
      haarH (kerIn hG.L.G χ) (fibre (kerIn hG.L.G χ) g P) = ENNReal.ofReal (1 / 2) := by
  have ht1 := theta_lt_one χ q
  intro g hg hθ
  refine slice_half_gen D.surj hP (by linarith) le_rfl hC false
    (fun g hg g' hg' h0 hle h1 => ?_) hg hθ
  simp only [Bool.false_eq_true, if_false]
  exact D.slice_mono_up_ext ht hP hL hPG hNG hPK hN0 hLn hT hmP hmL hNph hg hg' h0 hle h1

/-- **The exterior lower part is a `ψ`-band.** -/
theorem shape_low_ext (ht : 1 / 2 < theta χ q) {P N L KP : Set Amb} (hP : IsClosed P)
    (hL : IsClosed L) (hPG : P ⊆ hG.L.G) (hNG : N ⊆ hG.L.G) (hPK : P ⊆ KP) (hNcl : IsClosed N)
    (hLn : (hG.L.μ : Measure Amb) (L \ gint hG.L.G L) = 0)
    (hT : ∀ a ∈ KP, ∀ b ∈ N, q - (a + b) ∉ gint hG.L.G L) {u : Amb} (hu : u ∈ N)
    (huθ : theta χ u = 1 / 2)
    (hmP : hm hG χ P (Icc 0 (theta χ q - 1 / 2)) = (theta χ q - 1 / 2) / 2)
    (hmL : hm hG χ L (Icc 0 (theta χ q - 1 / 2)) = (theta χ q - 1 / 2) / 2)
    (hPph : ∀ w ∈ Ioo 0 (1 / 2 : ℝ), ∃ y ∈ P, theta χ y = w)
    (hNph : ∀ w ∈ Ioo 0 (1 / 2 : ℝ), ∃ y ∈ N, theta χ y = w) (hC : CL (hG := hG) (χ := χ) q P)
    (hNhalf : ∀ g ∈ hG.L.G, theta χ g ∈ Ioo (theta χ q - 1 / 2) (1 / 2) →
      haarH (kerIn hG.L.G χ) (fibre (kerIn hG.L.G χ) g N) = ENNReal.ofReal (1 / 2)) :
    ∃ ψ : ContinuousAddMonoidHom Amb 𝕋, (∀ g ∈ hG.L.G, 2 • ψ g = χ g) ∧ ∃ v₀ : 𝕋,
      ∀ x ∈ hG.L.G, theta χ x ∈ Ioo 0 (theta χ q - 1 / 2) →
        (x ∈ P ↔ ψ x = ((theta χ x / 2 : ℝ) : 𝕋) + v₀) := by
  have ht1 := theta_lt_one χ q
  have huG := hNG hu
  have hend := fibre_half_of_slices D.surj hNcl huG (α := theta χ q - 1 / 2) (β := 1 / 2)
    (by linarith) (by linarith) (by norm_num) (Or.inr huθ) hNhalf
  have hhalf := D.half_low_ext ht hP hL hPG hNG hPK hLn hT hu huθ hmP hmL hNph hC
  refine band_of_cosets D.surj hP hPG le_rfl (by linarith) (by linarith)
    (fun w hw => hPph w ⟨hw.1, by linarith [hw.2]⟩) fun g hg hθ => ?_
  exact CptGrp.coset_of_half (haarH _) (haarH_univ _) (isClosed_fibre _ g hP) (hhalf g hg hθ)
    (hend.trans (measure_mono (D.stab_low_of ht hP hL hPG hPK hu huG huθ hLn hT hmP hmL hg hθ)))

/-- **The exterior upper part is a `ψ`-band.** -/
theorem shape_up_ext (ht : 1 / 2 < theta χ q) {P N L KP : Set Amb} (hP : IsClosed P)
    (hL : IsClosed L) (hPG : P ⊆ hG.L.G) (hNG : N ⊆ hG.L.G) (hPK : P ⊆ KP) (hNcl : IsClosed N)
    (hN0 : (0 : Amb) ∈ N)
    (hLn : (hG.L.μ : Measure Amb) (L \ gint hG.L.G L) = 0)
    (hT : ∀ a ∈ KP, ∀ b ∈ N, q - (a + b) ∉ gint hG.L.G L)
    (hmP : hm hG χ P (Icc (theta χ q - 1 / 2) (1 / 2)) = (1 - theta χ q) / 2)
    (hmL : hm hG χ L (Icc (theta χ q - 1 / 2) (1 / 2)) = (1 - theta χ q) / 2)
    (hPph : ∀ w ∈ Ioo 0 (1 / 2 : ℝ), ∃ y ∈ P, theta χ y = w)
    (hNph : ∀ w ∈ Ioo 0 (1 / 2 : ℝ), ∃ y ∈ N, theta χ y = w) (hC : CU (hG := hG) (χ := χ) q P)
    (hNhalf : ∀ g ∈ hG.L.G, theta χ g ∈ Ioo 0 (theta χ q - 1 / 2) →
      haarH (kerIn hG.L.G χ) (fibre (kerIn hG.L.G χ) g N) = ENNReal.ofReal (1 / 2)) :
    ∃ ψ : ContinuousAddMonoidHom Amb 𝕋, (∀ g ∈ hG.L.G, 2 • ψ g = χ g) ∧ ∃ v₀ : 𝕋,
      ∀ x ∈ hG.L.G, theta χ x ∈ Ioo (theta χ q - 1 / 2) (1 / 2) →
        (x ∈ P ↔ ψ x = ((theta χ x / 2 : ℝ) : 𝕋) + v₀) := by
  have ht1 := theta_lt_one χ q
  have hθ0 : theta χ (0 : Amb) = 0 := theta_eq_of_chi χ le_rfl one_pos (by rw [map_zero]; simp)
  have hend := fibre_half_of_slices D.surj hNcl hG.L.G.zero_mem (α := 0) (β := theta χ q - 1 / 2)
    le_rfl (by linarith) (by linarith) (Or.inl hθ0) hNhalf
  have hhalf := D.half_up_ext ht hP hL hPG hNG hPK hN0 hLn hT hmP hmL hNph hC
  refine band_of_cosets D.surj hP hPG (by linarith) (by linarith) le_rfl
    (fun w hw => hPph w ⟨by linarith [hw.1], hw.2⟩) fun g hg hθ => ?_
  exact CptGrp.coset_of_half (haarH _) (haarH_univ _) (isClosed_fibre _ g hP) (hhalf g hg hθ)
    (hend.trans (measure_mono (D.stab_up_of ht hP hL hPG hPK hN0 hLn hT hmP hmL hg hθ)))

end T3Data

end BridgePlan.Windows
