import P.Bridge.Windows.OneTight1

/-!
# "Exactly one tight side": reflection, case (ii), and the band of Step 3

`OTData.reflect` (`X ↦ u - X`, `Y ↦ y_M - Y`, `(a,b) ↦ (M-b, M-a)`; the edge identities (F2), (F3)
are exchanged), `case_ii` (case (i) for the reflected data), and `band`: if `Y` is not a full band,
`gint X + gint Y` contains the band over `(a, 1/2 + b)`.
-/

open Set MeasureTheory Topology Filter
open scoped Pointwise

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace BridgePlan.Windows

local notation "𝕋" => UnitAddCircle

variable {F : FailSeq} {hG : GoodLimit F} {χ : ContinuousAddMonoidHom Amb 𝕋}

namespace OTData

variable {X Y : Set Amb} {u yM : Amb} {M a b : ℝ} (D : OTData hG χ X Y u yM M a b)
include D

/-- **The reflected data.** -/
lemma reflect :
    OTData hG χ ((fun x => u - x) ⁻¹' X) ((fun y => yM - y) ⁻¹' Y) u yM M (M - b) (M - a) := by
  have huG := D.uG
  have hyG := D.yMG
  have hmemG : ∀ {c x : Amb}, c ∈ hG.L.G → c - x ∈ hG.L.G → x ∈ hG.L.G := fun hc h => by
    have := hG.L.G.sub_mem hc h; simpa using this
  have hreg : ∀ {P : Set Amb} {c : Amb}, c ∈ hG.L.G → P ⊆ closure (gint hG.L.G P) →
      (fun x => c - x) ⁻¹' P ⊆ closure (gint hG.L.G ((fun x => c - x) ⁻¹' P)) := by
    intro P c hc hP
    rw [gint_reflect hc]
    have := (Homeomorph.subLeft c).preimage_closure (gint hG.L.G P)
    simp only [Homeomorph.coe_subLeft] at this
    rw [← this]
    exact preimage_mono hP
  have hnull : ∀ {P : Set Amb} {c : Amb}, c ∈ hG.L.G → (hG.L.μ : Measure Amb) (P \ gint hG.L.G P) = 0 →
      (hG.L.μ : Measure Amb) ((fun x => c - x) ⁻¹' P \ gint hG.L.G ((fun x => c - x) ⁻¹' P)) = 0 := by
    intro P c hc h
    rw [gint_reflect hc, ← preimage_diff]
    exact measure_reflect_null hG h hc
  have hmass : ∀ {P : Set Amb} {c : Amb}, c ∈ hG.L.G → MeasurableSet P →
      Measure.real (hG.L.μ : Measure Amb) ((fun x => c - x) ⁻¹' P) =
        Measure.real (hG.L.μ : Measure Amb) P := by
    intro P c hc hP
    simp only [measureReal_def, measure_reflect hG hP hc]
  have hband : ∀ {P : Set Amb} {c : Amb} {N : ℝ}, theta χ c = N → (∀ x ∈ P, theta χ x ∈ Icc 0 N) →
      ∀ x ∈ (fun x => c - x) ⁻¹' P, theta χ x ∈ Icc 0 N := by
    intro P c N hc hP x hx
    have h := hP _ hx
    have e := theta_sub χ (x := c) (y := c - x) (by rw [hc]; exact h.2)
    rw [sub_sub_cancel, hc] at e
    rw [e]; constructor <;> linarith [h.1, h.2]
  have hsum : ∀ {s : Amb}, s ∈ (fun x => u - x) ⁻¹' X + (fun y => yM - y) ⁻¹' Y →
      u + yM - s ∈ X + Y := by
    intro s hs
    rw [add_reflect] at hs; exact hs
  have hθs : ∀ {s : Amb}, s ∈ (fun x => u - x) ⁻¹' X + (fun y => yM - y) ⁻¹' Y →
      theta χ s ≤ 1 / 2 + M → theta χ (u + yM - s) = 1 / 2 + M - theta χ s := by
    intro s hs hle
    have hc : theta χ (u + yM) = 1 / 2 + M := by
      rw [theta_add χ (by rw [D.uθ, D.yMθ]; linarith [D.M2]), D.uθ, D.yMθ]
    rw [theta_sub χ (by rw [hc]; exact hle), hc]
  have hsθ : ∀ {s : Amb}, s ∈ (fun x => u - x) ⁻¹' X + (fun y => yM - y) ⁻¹' Y →
      theta χ s ≤ 1 / 2 + M := by
    rintro _ ⟨x, hx, y, hy, rfl⟩
    have h1 := hband D.uθ D.Xband x hx
    have h2 := hband D.yMθ D.Yband y hy
    rw [theta_add χ (by linarith [h1.2, h2.2, D.M2])]; linarith [h1.2, h2.2]
  exact
    { surj := D.surj
      XG := fun x hx => hmemG huG (D.XG hx)
      YG := fun x hx => hmemG hyG (D.YG hx)
      Xcl := D.Xcl.preimage (continuous_const.sub continuous_id)
      Ycl := D.Ycl.preimage (continuous_const.sub continuous_id)
      Xreg := hreg huG D.Xreg
      Yreg := hreg hyG D.Yreg
      Xnull := hnull huG D.Xnull
      Ynull := hnull hyG D.Ynull
      Xmass := by rw [hmass huG D.Xcl.measurableSet, D.Xmass]
      Ymass := by rw [hmass hyG D.Ycl.measurableSet, D.Ymass]
      Xband := hband D.uθ D.Xband
      Yband := hband D.yMθ D.Yband
      X0 := by simpa using D.uX
      Y0 := by simpa using D.yMY
      uX := by simpa using D.X0
      uθ := D.uθ
      yMY := by simpa using D.Y0
      yMθ := D.yMθ
      M2 := D.M2
      a0 := by linarith [D.bM]
      ab := by linarith [D.ab]
      bM := by linarith [D.a0]
      F1 := by
        intro p hp hpθ
        show yM - p ∈ Y
        apply D.F1 _ (hG.L.G.sub_mem hyG hp)
        rw [theta_sub χ (by rw [D.yMθ]; linarith [hpθ.2, D.a0]), D.yMθ]
        constructor <;> linarith [hpθ.1, hpθ.2]
      F2 := by
        intro s hs hsθ'
        have h := D.F3 _ (hsum hs) (by
          rw [hθs hs (hsθ hs)]; constructor <;> linarith [hsθ'.1, hsθ'.2])
        show yM - s ∈ Y
        rw [show yM - s = u + yM - s - u by abel]; exact h
      F3 := by
        intro s hs hsθ'
        have h := D.F2 _ (hsum hs) (by
          rw [hθs hs (hsθ hs)]; constructor <;> linarith [hsθ'.1, hsθ'.2])
        show yM - (s - u) ∈ Y
        rw [show yM - (s - u) = u + yM - s by abel]; exact h }

/-- **Step 3, case (ii)**, by reflection. -/
theorem case_ii (hnf : ¬ FullY hG χ Y M) {h : Amb} (hh : h ∈ hG.L.G)
    (hhO : h ∉ gint hG.L.G X + gint hG.L.G Y) (hl : theta χ h ∈ Ico (1 / 2) (1 / 2 + b)) :
    False := by
  have D' := D.reflect
  have hcG : u + yM ∈ hG.L.G := hG.L.G.add_mem D.uG D.yMG
  have hc : theta χ (u + yM) = 1 / 2 + M := by
    rw [theta_add χ (by rw [D.uθ, D.yMθ]; linarith [D.M2]), D.uθ, D.yMθ]
  have hO' : gint hG.L.G ((fun x => u - x) ⁻¹' X) + gint hG.L.G ((fun y => yM - y) ⁻¹' Y) =
      (fun x => (u + yM) - x) ⁻¹' (gint hG.L.G X + gint hG.L.G Y) := by
    rw [gint_reflect D.uG, gint_reflect D.yMG, add_reflect]
  apply D'.case_i (h := u + yM - h) (hG.L.G.sub_mem hcG hh)
  · rw [hO']; simpa using hhO
  · rw [theta_sub χ (by rw [hc]; linarith [hl.2, D.bM]), hc]
    constructor <;> linarith [hl.1, hl.2]

/-- **Step 3**: if `Y` is not a full band, `gint X + gint Y` contains the band over `(a, 1/2 + b)`. -/
theorem band (hnf : ¬ FullY hG χ Y M) :
    ∀ z ∈ hG.L.G, theta χ z ∈ Ioo a (1 / 2 + b) → z ∈ gint hG.L.G X + gint hG.L.G Y := by
  intro z hz hzθ
  by_contra hzO
  by_cases c1 : theta χ z ≤ M
  · exact D.case_i hz hzO ⟨hzθ.1, c1⟩
  push_neg at c1
  by_cases c2 : theta χ z < 1 / 2
  · exact hnf (D.case_iii hz hzO ⟨c1, c2⟩)
  push_neg at c2
  exact D.case_ii hnf hz hzO ⟨c2, hzθ.2⟩

end OTData

end BridgePlan.Windows
