import P.Bridge.Windows.ThreeTight5

/-!
# Three tight cores: reflection, and the reduction of the three-tight case

`T3Data.reflect`: the reflection `x ↦ u - x` of the three sides (and traces) is again `T3Data`, with
forbidden element `q' = uX + uY + uZ - q` of phase `1/2 - t` when `t ≤ 1/2` (`theta_reflect`). So the
boundary case `t = 1/2` becomes `t = 0`. `ThreeTightStmt2`: the remaining case (traces inside `G`, not
all three in closed semicircles); `three_tight_of`: it follows from `ConstStmt` (interior case `t < 1/2`
with both profiles constant: w5 Steps 7–8 and the common shape) and `ExtStmt` (exterior case
`t > 1/2`: w5 Step 9 and the common shape). `no_semicircles_at_four_of2`: 4.2–4.7 from
these two.
-/

open Set MeasureTheory Topology Filter
open scoped Pointwise

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace BridgePlan.Windows

local notation "𝕋" => UnitAddCircle

variable {F : FailSeq} {hG : GoodLimit F} {χ : ContinuousAddMonoidHom Amb 𝕋}

lemma closure_reflect {c : Amb} (S : Set Amb) :
    (fun x => c - x) ⁻¹' closure S = closure ((fun x => c - x) ⁻¹' S) := by
  have := (Homeomorph.subLeft c).preimage_closure S
  simpa using this

/-- A window of the reflected set gives a window of the set. -/
lemma window_unreflect {K : Set Amb} {u : Amb} (hu : theta χ u = 1 / 2)
    (h : InWindow (χ '' ((fun x => u - x) ⁻¹' K)) (1 / 2)) : InWindow (χ '' K) (1 / 2) := by
  obtain ⟨c, hc⟩ := h
  refine ⟨-c, ?_⟩
  rintro _ ⟨κ, hκ, rfl⟩
  have hm : u - κ ∈ (fun x => u - x) ⁻¹' K := by simpa using hκ
  obtain ⟨s, hs, hse⟩ := hc ⟨u - κ, hm, rfl⟩
  refine ⟨1 / 2 - s, ⟨by linarith [hs.2], by linarith [hs.1]⟩, ?_⟩
  have : χ κ = χ u - χ (u - κ) := by rw [map_sub]; abel
  rw [this, ← hse, chi_eq_theta χ u, hu, AddCircle.coe_sub]

namespace T3Data

variable {X Y Z KX KY KZ : Set Amb} {uX uY uZ q : Amb}
  (D : T3Data hG χ X Y Z KX KY KZ uX uY uZ q)
include D

/-- **Reflected data.** -/
def reflect : T3Data hG χ ((fun x => uX - x) ⁻¹' X) ((fun x => uY - x) ⁻¹' Y)
    ((fun x => uZ - x) ⁻¹' Z) ((fun x => uX - x) ⁻¹' KX) ((fun x => uY - x) ⁻¹' KY)
    ((fun x => uZ - x) ⁻¹' KZ) uX uY uZ (uX + uY + uZ - q) := by
  have huX := D.XG D.uXX
  have huY := D.YG D.uYY
  have huZ := D.ZG D.uZZ
  have hG' : ∀ {u x : Amb} {P : Set Amb}, P ⊆ hG.L.G → u ∈ hG.L.G → u - x ∈ P → x ∈ hG.L.G :=
    fun {u x P} hP hu hx => by have := hG.L.G.sub_mem hu (hP hx); simpa using this
  have hcl : ∀ {u : Amb} {P : Set Amb}, IsClosed P → IsClosed ((fun x => u - x) ⁻¹' P) :=
    fun hP => hP.preimage (continuous_const.sub continuous_id)
  have hreg : ∀ {u : Amb} {P : Set Amb}, u ∈ hG.L.G → P ⊆ closure (gint hG.L.G P) →
      (fun x => u - x) ⁻¹' P ⊆ closure (gint hG.L.G ((fun x => u - x) ⁻¹' P)) :=
    fun hu hP => by rw [gint_reflect hu, ← closure_reflect]; exact preimage_mono hP
  have hnull : ∀ {u : Amb} {P : Set Amb}, u ∈ hG.L.G →
      (hG.L.μ : Measure Amb) (P \ gint hG.L.G P) = 0 →
      (hG.L.μ : Measure Amb) ((fun x => u - x) ⁻¹' P \ gint hG.L.G ((fun x => u - x) ⁻¹' P)) = 0 :=
    fun hu hP => by rw [gint_reflect hu, ← preimage_diff]; exact measure_reflect_null hG hP hu
  have hmass : ∀ {u : Amb} {P : Set Amb}, u ∈ hG.L.G → IsClosed P →
      Measure.real (hG.L.μ : Measure Amb) ((fun x => u - x) ⁻¹' P) =
        Measure.real (hG.L.μ : Measure Amb) P :=
    fun hu hP => by rw [measureReal_def, measureReal_def, measure_reflect hG hP.measurableSet hu]
  have hband : ∀ {u : Amb} {P : Set Amb}, theta χ u = 1 / 2 → (∀ x ∈ P, theta χ x ∈ Icc 0 (1 / 2)) →
      ∀ x ∈ (fun x => u - x) ⁻¹' P, theta χ x ∈ Icc 0 (1 / 2) := by
    intro u P hu hP x hx
    have hp := hP _ hx
    have h := theta_sub χ (x := u) (y := u - x) (by rw [hu]; exact hp.2)
    rw [hu, sub_sub_cancel] at h
    rw [h]; constructor <;> linarith [hp.1, hp.2]
  have hT : ∀ {uL uM uN : Amb} {KM PN PL : Set Amb},
      (∀ a ∈ KM, ∀ b ∈ PN, q - (a + b) ∉ gint hG.L.G PL) → uL ∈ hG.L.G →
      ∀ a ∈ (fun x => uM - x) ⁻¹' KM, ∀ b ∈ (fun x => uN - x) ⁻¹' PN,
        (uM + uN + uL - q) - (a + b) ∉ gint hG.L.G ((fun x => uL - x) ⁻¹' PL) := by
    intro uL uM uN KM PN PL hT huL a ha b hb hmem
    rw [gint_reflect huL] at hmem
    apply hT _ ha _ hb
    have : uL - (uM + uN + uL - q - (a + b)) = q - (uM - a + (uN - b)) := by abel
    rw [← this]; exact hmem
  exact
    { surj := D.surj
      XG := fun x hx => hG' D.XG huX hx
      YG := fun x hx => hG' D.YG huY hx
      ZG := fun x hx => hG' D.ZG huZ hx
      Xcl := hcl D.Xcl
      Ycl := hcl D.Ycl
      Zcl := hcl D.Zcl
      Xreg := hreg huX D.Xreg
      Yreg := hreg huY D.Yreg
      Zreg := hreg huZ D.Zreg
      Xnull := hnull huX D.Xnull
      Ynull := hnull huY D.Ynull
      Znull := hnull huZ D.Znull
      Xmass := by rw [hmass huX D.Xcl, D.Xmass]
      Ymass := by rw [hmass huY D.Ycl, D.Ymass]
      Zmass := by rw [hmass huZ D.Zcl, D.Zmass]
      XK := preimage_mono D.XK
      YK := preimage_mono D.YK
      ZK := preimage_mono D.ZK
      Xband := hband D.uXθ D.Xband
      Yband := hband D.uYθ D.Yband
      Zband := hband D.uZθ D.Zband
      X0 := by simpa using D.uXX
      Y0 := by simpa using D.uYY
      Z0 := by simpa using D.uZZ
      uXX := by simpa using D.X0
      uXθ := D.uXθ
      uYY := by simpa using D.Y0
      uYθ := D.uYθ
      uZZ := by simpa using D.Z0
      uZθ := D.uZθ
      qG := hG.L.G.sub_mem (hG.L.G.add_mem (hG.L.G.add_mem huX huY) huZ) D.qG
      TXY := fun a ha b hb => by
        have := hT (uL := uZ) (uM := uX) (uN := uY) D.TXY huZ a ha b hb; rwa [add_assoc] at this ⊢
      TYX := fun a ha b hb => by
        have := hT (uL := uZ) (uM := uY) (uN := uX) D.TYX huZ a ha b hb
        rwa [show uY + uX + uZ = uX + uY + uZ by abel] at this
      TXZ := fun a ha b hb => by
        have := hT (uL := uY) (uM := uX) (uN := uZ) D.TXZ huY a ha b hb
        rwa [show uX + uZ + uY = uX + uY + uZ by abel] at this
      TZX := fun a ha b hb => by
        have := hT (uL := uY) (uM := uZ) (uN := uX) D.TZX huY a ha b hb
        rwa [show uZ + uX + uY = uX + uY + uZ by abel] at this
      TYZ := fun a ha b hb => by
        have := hT (uL := uX) (uM := uY) (uN := uZ) D.TYZ huX a ha b hb
        rwa [show uY + uZ + uX = uX + uY + uZ by abel] at this
      TZY := fun a ha b hb => by
        have := hT (uL := uX) (uM := uZ) (uN := uY) D.TZY huX a ha b hb
        rwa [show uZ + uY + uX = uX + uY + uZ by abel] at this }

/-- The phase of the reflected forbidden element. -/
lemma theta_reflect (ht : theta χ q ≤ 1 / 2) : theta χ (uX + uY + uZ - q) = 1 / 2 - theta χ q := by
  apply theta_eq_of_chi χ (by linarith) (by linarith [theta_nonneg χ q])
  rw [map_sub, map_add, map_add, chi_eq_theta χ uX, chi_eq_theta χ uY, chi_eq_theta χ uZ,
    chi_eq_theta χ q, D.uXθ, D.uYθ, D.uZθ, ← AddCircle.coe_add, ← AddCircle.coe_add,
    ← AddCircle.coe_sub, show (1 / 2 : ℝ) + 1 / 2 + 1 / 2 - theta χ q = (1 / 2 - theta χ q) + 1 by ring,
    AddCircle.coe_add, show ((1:ℝ) : 𝕋) = 0 from AddCircle.coe_period (p := (1:ℝ)), add_zero]

end T3Data

/-- The traces of the data are in `G` and not all three in closed semicircles. -/
def Hyp3 (D : T3Data hG χ X Y Z KX KY KZ uX uY uZ q) : Prop :=
  KX ⊆ hG.L.G ∧ KY ⊆ hG.L.G ∧ KZ ⊆ hG.L.G ∧
    ¬ (InWindow (χ '' KX) (1 / 2) ∧ InWindow (χ '' KY) (1 / 2) ∧ InWindow (χ '' KZ) (1 / 2))

/-- A window of a translated set gives a window of the set. -/
lemma window_untranslate {K : Set Amb} {g : Amb}
    (h : InWindow (χ '' ((fun x => x + g) ⁻¹' K)) (1 / 2)) : InWindow (χ '' K) (1 / 2) := by
  obtain ⟨c, hc⟩ := h
  refine ⟨c + theta χ g, ?_⟩
  rintro _ ⟨κ, hκ, rfl⟩
  have hm : κ - g ∈ (fun x => x + g) ⁻¹' K := by simpa using hκ
  obtain ⟨s, hs, hse⟩ := hc ⟨κ - g, hm, rfl⟩
  refine ⟨s + theta χ g, ⟨by linarith [hs.1], by linarith [hs.2]⟩, ?_⟩
  have : χ κ = χ (κ - g) + χ g := by rw [map_sub]; abel
  rw [this, ← hse, chi_eq_theta χ g, AddCircle.coe_add]

/-- **Remaining case A** (w5 Steps 7–8, then the common shape): interior case, constant profiles. -/
def ConstStmt (F : FailSeq) : Prop :=
  ∀ (hG : GoodLimit F), hG.α = 1 / 4 → ∀ (χ : ContinuousAddMonoidHom Amb 𝕋) (X Y Z KX KY KZ : Set Amb)
    (uX uY uZ q : Amb) (D : T3Data hG χ X Y Z KX KY KZ uX uY uZ q), theta χ q < 1 / 2 →
      D.Lc → D.Uc → Hyp3 D → False

/-- **Remaining case B** (w5 Step 9, then the common shape): exterior case. -/
def ExtStmt (F : FailSeq) : Prop :=
  ∀ (hG : GoodLimit F), hG.α = 1 / 4 → ∀ (χ : ContinuousAddMonoidHom Amb 𝕋) (X Y Z KX KY KZ : Set Amb)
    (uX uY uZ q : Amb) (D : T3Data hG χ X Y Z KX KY KZ uX uY uZ q), 1 / 2 < theta χ q →
      Hyp3 D → False

/-- The interior case `t < 1/2`, given case A. -/
lemma interior_of (hC : ConstStmt F) (hα : hG.α = 1 / 4) {X Y Z KX KY KZ : Set Amb}
    {uX uY uZ q : Amb} (D : T3Data hG χ X Y Z KX KY KZ uX uY uZ q) (ht : theta χ q < 1 / 2)
    (hH : Hyp3 D) : False := by
  by_cases hc : D.Lc ∧ D.Uc
  · exact hC hG hα χ X Y Z KX KY KZ uX uY uZ q D ht hc.1 hc.2 hH
  · exact hH.2.2.2 (D.step6 ht hc hH.1 hH.2.1 hH.2.2.1)

/-- **The three-tight case from cases A and B.** -/
theorem three_tight_of (hC : ConstStmt F) (hE : ExtStmt F) (hα : hG.α = 1 / 4)
    {X Y Z KX KY KZ : Set Amb} {uX uY uZ q : Amb} (D : T3Data hG χ X Y Z KX KY KZ uX uY uZ q)
    (hH : Hyp3 D) : False := by
  rcases lt_trichotomy (theta χ q) (1 / 2) with ht | ht | ht
  · exact interior_of hC hα D ht hH
  · -- reflect: `t = 1/2` becomes `t = 0`
    have huX := D.XG D.uXX
    have huY := D.YG D.uYY
    have huZ := D.ZG D.uZZ
    have hKr : ∀ {u : Amb} {K : Set Amb}, u ∈ hG.L.G → K ⊆ hG.L.G →
        (fun x => u - x) ⁻¹' K ⊆ hG.L.G := fun {u K} hu hK x hx => by
      have := hG.L.G.sub_mem hu (hK hx); simpa using this
    refine interior_of hC hα D.reflect (by rw [D.theta_reflect ht.le, ht]; norm_num)
      ⟨hKr huX hH.1, hKr huY hH.2.1, hKr huZ hH.2.2.1, fun ⟨w1, w2, w3⟩ => hH.2.2.2
        ⟨window_unreflect D.uXθ w1, window_unreflect D.uYθ w2, window_unreflect D.uZθ w3⟩⟩
  · exact hE hG hα χ X Y Z KX KY KZ uX uY uZ q D ht hH

/-- **4.2–4.7 `no_semicircles_at_four`, given cases A and B.** -/
theorem no_semicircles_at_four_of2 (hHT : ¬ HalfTurn F) (hPD : PairDiam F) (hNI : NoIntIsoStmt)
    (hC : ConstStmt F) (hE : ExtStmt F) (hG : GoodLimit F) (hα : hG.α = 1 / 4)
    (χ : Character hG.L.G) :
    ¬ ∀ i : Fin 3, InWindow (χ.χ '' hG.Cr.core i) (1 / 2) := by
  intro hw
  have hsurj := surj_of_connected hG.L.closed hG.L.connected χ.χ χ.nontrivial
  have ht := reduce_to_three_tight hG hHT hPD hNI hα χ hw
  obtain ⟨gX, hgX, uX, hXb, huX, huXθ⟩ := ht 0
  obtain ⟨gY, hgY, uY, hYb, huY, huYθ⟩ := ht 1
  obtain ⟨gZ, hgZ, uZ, hZb, huZ, huZθ⟩ := ht 2
  have D := t3data_of hG hα hsurj hgX hgY hgZ hXb hYb hZb huX huXθ huY huYθ huZ huZθ
  have hKt : ∀ {g : Amb} (i j k : Fin 3), i ≠ j → j ≠ k → i ≠ k → g ∈ hG.Cr.core i →
      (fun x => x + g) ⁻¹' hG.Cr.K i ⊆ hG.L.G := fun {g} i j k hij hjk hik hg x hx => by
    have h1 := K_subset_G hG hα i j k hij hjk hik hx
    have := hG.L.G.sub_mem h1 (core_subset_G hG i hg); simpa using this
  refine three_tight_of hC hE hα D ⟨hKt 0 1 2 (by decide) (by decide) (by decide) hgX,
    hKt 1 0 2 (by decide) (by decide) (by decide) hgY, hKt 2 0 1 (by decide) (by decide) (by decide) hgZ,
    fun ⟨w1, w2, w3⟩ => ?_⟩
  refine no_three_trace_windows hG hHT χ fun i => ?_
  fin_cases i
  · exact window_untranslate w1
  · exact window_untranslate w2
  · exact window_untranslate w3

end BridgePlan.Windows
