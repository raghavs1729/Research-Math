import P.Bridge.Windows.ThreeTight2

/-!
# Three tight cores: the data from the cores, and the reduction of 4.2–4.7

`t3data_of`: three tight cores, translated over their least arcs, form `T3Data`.
`ThreeTightStmt`: no configuration `T3Data` exists for a character of the limit group at four (the
remaining step: w5 Steps 2–3 and 5–9 with `c = 1/2`, then 4.7). `no_semicircles_at_four_of`: the
`no_semicircles_at_four` holds given `ThreeTightStmt` (and the three inputs of the earlier
cases).
-/

open Set MeasureTheory Topology Filter
open scoped Pointwise

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace BridgePlan.Windows

local notation "𝕋" => UnitAddCircle

variable {F : FailSeq}

/-- Three tight translated cores form `T3Data`. -/
lemma t3data_of (hG : GoodLimit F) {χ : ContinuousAddMonoidHom Amb 𝕋} (hα : hG.α = 1 / 4)
    (hsurj : ∀ y : 𝕋, ∃ g ∈ hG.L.G, χ g = y) {gX gY gZ uX uY uZ : Amb}
    (hgX : gX ∈ hG.Cr.core 0) (hgY : gY ∈ hG.Cr.core 1) (hgZ : gZ ∈ hG.Cr.core 2)
    (hXb : ∀ x ∈ (fun x => x + gX) ⁻¹' hG.Cr.core 0, theta χ x ∈ Icc 0 (1 / 2))
    (hYb : ∀ x ∈ (fun x => x + gY) ⁻¹' hG.Cr.core 1, theta χ x ∈ Icc 0 (1 / 2))
    (hZb : ∀ x ∈ (fun x => x + gZ) ⁻¹' hG.Cr.core 2, theta χ x ∈ Icc 0 (1 / 2))
    (huX : uX ∈ (fun x => x + gX) ⁻¹' hG.Cr.core 0) (huXθ : theta χ uX = 1 / 2)
    (huY : uY ∈ (fun x => x + gY) ⁻¹' hG.Cr.core 1) (huYθ : theta χ uY = 1 / 2)
    (huZ : uZ ∈ (fun x => x + gZ) ⁻¹' hG.Cr.core 2) (huZθ : theta χ uZ = 1 / 2) :
    T3Data hG χ ((fun x => x + gX) ⁻¹' hG.Cr.core 0) ((fun x => x + gY) ⁻¹' hG.Cr.core 1)
      ((fun x => x + gZ) ⁻¹' hG.Cr.core 2) ((fun x => x + gX) ⁻¹' hG.Cr.K 0)
      ((fun x => x + gY) ⁻¹' hG.Cr.K 1) ((fun x => x + gZ) ⁻¹' hG.Cr.K 2) uX uY uZ
      (-(gX + gY + gZ)) := by
  have hgXG := core_subset_G hG 0 hgX
  have hgYG := core_subset_G hG 1 hgY
  have hgZG := core_subset_G hG 2 hgZ
  have hmemG : ∀ {m : Fin 3} {h x : Amb}, h ∈ hG.L.G → x + h ∈ hG.Cr.core m → x ∈ hG.L.G :=
    fun {m h x} hh hx => by have := hG.L.G.sub_mem (core_subset_G hG m hx) hh; simpa using this
  have hcl : ∀ (m : Fin 3) {g : Amb}, IsClosed ((fun x => x + g) ⁻¹' hG.Cr.core m) :=
    fun m g => (core_closed hG m).preimage (continuous_id.add continuous_const)
  have hT : ∀ {m n l : Fin 3} {gm gn gl : Amb}, m ≠ n → n ≠ l → m ≠ l → gl ∈ hG.L.G →
      ∀ a ∈ (fun x => x + gm) ⁻¹' hG.Cr.K m, ∀ b ∈ (fun x => x + gn) ⁻¹' hG.Cr.core n,
        ∀ {q : Amb}, q = -(gm + gn + gl) →
        q - (a + b) ∉ gint hG.L.G ((fun x => x + gl) ⁻¹' hG.Cr.core l) := by
    intro m n l gm gn gl hmn hnl hml hgl a ha b hb q hq hmem
    rw [gint_translate hG hgl, gint_core] at hmem
    have h1 : (a + gm) + (b + gn) ∈ (hG.L.G : Set Amb) \ -(hG.Cr.openCore l) := by
      rw [← hG.traceEq m n l hmn hnl hml]; exact ⟨a + gm, ha, b + gn, hb, rfl⟩
    apply h1.2
    have : (a + gm) + (b + gn) = -(q - (a + b) + gl) := by rw [hq]; abel
    rw [this, Set.neg_mem_neg]; exact hmem
  exact
    { surj := hsurj
      XG := fun x hx => hmemG hgXG hx
      YG := fun x hx => hmemG hgYG hx
      ZG := fun x hx => hmemG hgZG hx
      Xcl := hcl 0
      Ycl := hcl 1
      Zcl := hcl 2
      Xreg := cl_translate hG (core_cl hG 0) hgXG
      Yreg := cl_translate hG (core_cl hG 1) hgYG
      Zreg := cl_translate hG (core_cl hG 2) hgZG
      Xnull := null_translate hG (core_null hG 0) hgXG
      Ynull := null_translate hG (core_null hG 1) hgYG
      Znull := null_translate hG (core_null hG 2) hgZG
      Xmass := by rw [measureReal_translate hG (core_closed hG 0).measurableSet hgXG, core_mass hG hα 0]
      Ymass := by rw [measureReal_translate hG (core_closed hG 1).measurableSet hgYG, core_mass hG hα 1]
      Zmass := by rw [measureReal_translate hG (core_closed hG 2).measurableSet hgZG, core_mass hG hα 2]
      XK := fun x hx => hG.coreSubTrace 0 hx
      YK := fun x hx => hG.coreSubTrace 1 hx
      ZK := fun x hx => hG.coreSubTrace 2 hx
      Xband := hXb
      Yband := hYb
      Zband := hZb
      X0 := by simpa using hgX
      Y0 := by simpa using hgY
      Z0 := by simpa using hgZ
      uXX := huX
      uXθ := huXθ
      uYY := huY
      uYθ := huYθ
      uZZ := huZ
      uZθ := huZθ
      qG := hG.L.G.neg_mem (hG.L.G.add_mem (hG.L.G.add_mem hgXG hgYG) hgZG)
      TXY := fun a ha b hb => hT (gm := gX) (gn := gY) (gl := gZ) (by decide) (by decide) (by decide)
        hgZG a ha b hb rfl
      TYX := fun a ha b hb => hT (gm := gY) (gn := gX) (gl := gZ) (by decide) (by decide) (by decide)
        hgZG a ha b hb (by abel)
      TXZ := fun a ha b hb => hT (gm := gX) (gn := gZ) (gl := gY) (by decide) (by decide) (by decide)
        hgYG a ha b hb (by abel)
      TZX := fun a ha b hb => hT (gm := gZ) (gn := gX) (gl := gY) (by decide) (by decide) (by decide)
        hgYG a ha b hb (by abel)
      TYZ := fun a ha b hb => hT (gm := gY) (gn := gZ) (gl := gX) (by decide) (by decide) (by decide)
        hgXG a ha b hb (by abel)
      TZY := fun a ha b hb => hT (gm := gZ) (gn := gY) (gl := gX) (by decide) (by decide) (by decide)
        hgXG a ha b hb (by abel) }

/-- **The remaining step of 4.2–4.7**: there is no configuration of three tight translated cores
(w5 "at least two tight sides" with `c = 1/2`, Steps 2–3, 5–9, and "the common shape"). -/
def ThreeTightStmt (F : FailSeq) : Prop :=
  ∀ (hG : GoodLimit F), hG.α = 1 / 4 → ∀ (χ : Character hG.L.G) (X Y Z KX KY KZ : Set Amb)
    (uX uY uZ q : Amb), T3Data hG χ.χ X Y Z KX KY KZ uX uY uZ q → False

/-- **4.2–4.7 `no_semicircles_at_four`, given the remaining step.** -/
theorem no_semicircles_at_four_of (hHT : ¬ HalfTurn F) (hPD : PairDiam F) (hNI : NoIntIsoStmt)
    (h3 : ThreeTightStmt F) (hG : GoodLimit F) (hα : hG.α = 1 / 4) (χ : Character hG.L.G) :
    ¬ ∀ i : Fin 3, InWindow (χ.χ '' hG.Cr.core i) (1 / 2) := by
  intro hw
  have hsurj := surj_of_connected hG.L.closed hG.L.connected χ.χ χ.nontrivial
  have ht := reduce_to_three_tight hG hHT hPD hNI hα χ hw
  obtain ⟨gX, hgX, uX, hXb, huX, huXθ⟩ := ht 0
  obtain ⟨gY, hgY, uY, hYb, huY, huYθ⟩ := ht 1
  obtain ⟨gZ, hgZ, uZ, hZb, huZ, huZθ⟩ := ht 2
  exact h3 hG hα χ _ _ _ _ _ _ _ _ _ _
    (t3data_of hG hα hsurj hgX hgY hgZ hXb hYb hZb huX huXθ huY huYθ huZ huZθ)

end BridgePlan.Windows
