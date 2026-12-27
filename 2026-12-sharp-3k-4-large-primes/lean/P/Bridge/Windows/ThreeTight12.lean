import P.Bridge.Windows.ThreeTight11

/-!
# Three tight cores: the link with the cores, and windows for any character

`σ r g`: the translation `x ↦ x + g` (`r = false`) or the reflection `x ↦ g - x` (`r = true`).
`Link D`: the three sides and traces of `D` are `σ r g`-preimages of the cores and traces of the limit
(one `r` for all three). `t3data_of` gives a link (`link_of`), and the reflection preserves links
(`Link.reflect`). `window_back`: a window of `ρ '' (σ r g ⁻¹' K)` gives one of `ρ '' K`, for every
character `ρ`. `band_back`: a side that is a full `ρ`-band makes the core a full band.
-/

open Set MeasureTheory Topology Filter
open scoped Pointwise

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace BridgePlan.Windows

local notation "𝕋" => UnitAddCircle

variable {F : FailSeq} {hG : GoodLimit F} {χ : ContinuousAddMonoidHom Amb 𝕋}

/-- Translation or reflection. -/
def σ (r : Bool) (g : Amb) (x : Amb) : Amb := if r then g - x else x + g

/-- A window of the transported set gives a window of the set (any character). -/
lemma window_back (ρ : ContinuousAddMonoidHom Amb 𝕋) {K : Set Amb} (r : Bool) (g : Amb)
    (h : InWindow (ρ '' (σ r g ⁻¹' K)) (1 / 2)) : InWindow (ρ '' K) (1 / 2) := by
  obtain ⟨c, hc⟩ := h
  cases r
  · refine ⟨c + lift (ρ g), ?_⟩
    rintro _ ⟨κ, hκ, rfl⟩
    have hm : κ - g ∈ σ false g ⁻¹' K := by simpa [σ] using hκ
    obtain ⟨s, hs, hse⟩ := hc ⟨κ - g, hm, rfl⟩
    refine ⟨s + lift (ρ g), ⟨by linarith [hs.1], by linarith [hs.2]⟩, ?_⟩
    have : ρ κ = ρ (κ - g) + ρ g := by rw [map_sub]; abel
    rw [this, ← hse, AddCircle.coe_add, coe_lift]
  · refine ⟨lift (ρ g) - c - 1 / 2, ?_⟩
    rintro _ ⟨κ, hκ, rfl⟩
    have hm : g - κ ∈ σ true g ⁻¹' K := by simpa [σ] using hκ
    obtain ⟨s, hs, hse⟩ := hc ⟨g - κ, hm, rfl⟩
    refine ⟨lift (ρ g) - s, ⟨by linarith [hs.2], by linarith [hs.1]⟩, ?_⟩
    have : ρ κ = ρ g - ρ (g - κ) := by rw [map_sub]; abel
    rw [this, ← hse, AddCircle.coe_sub, coe_lift]

lemma σ_mem_G {r : Bool} {g x : Amb} (hg : g ∈ hG.L.G) : σ r g x ∈ hG.L.G ↔ x ∈ hG.L.G := by
  cases r
  · simp only [σ]; exact ⟨fun h => by simpa using hG.L.G.sub_mem h hg, fun h => hG.L.G.add_mem h hg⟩
  · simp only [σ, if_true]
    exact ⟨fun h => by simpa using hG.L.G.sub_mem hg h, fun h => hG.L.G.sub_mem hg h⟩

/-- **A side that is a full band makes the core a full band.** -/
lemma band_back (ρ : ContinuousAddMonoidHom Amb 𝕋) {P C : Set Amb} (hC : C ⊆ hG.L.G) {r : Bool}
    {g : Amb} (hg : g ∈ hG.L.G) (hP : P = σ r g ⁻¹' C) {c : ℝ}
    (hband : P = (hG.L.G : Set Amb) ∩ ρ ⁻¹' (((↑) : ℝ → 𝕋) '' Icc c (c + 1 / 4))) :
    ∃ c' : ℝ, C = (hG.L.G : Set Amb) ∩ ρ ⁻¹' (((↑) : ℝ → 𝕋) '' Icc c' (c' + 1 / 4)) := by
  cases r
  · refine ⟨c + lift (ρ g), ?_⟩
    ext x
    have e : x - g ∈ P ↔ x ∈ C := by rw [hP]; simp [σ]
    rw [← e, hband]
    simp only [mem_inter_iff, SetLike.mem_coe, mem_preimage, mem_image]
    have hG' : x - g ∈ hG.L.G ↔ x ∈ hG.L.G :=
      ⟨fun h => by simpa using hG.L.G.add_mem h hg, fun h => hG.L.G.sub_mem h hg⟩
    rw [hG']
    refine and_congr_right fun _ => ⟨fun ⟨s, hs, hse⟩ => ⟨s + lift (ρ g),
      ⟨by linarith [hs.1], by linarith [hs.2]⟩, ?_⟩, fun ⟨s, hs, hse⟩ => ⟨s - lift (ρ g),
      ⟨by linarith [hs.1], by linarith [hs.2]⟩, ?_⟩⟩
    · rw [AddCircle.coe_add, hse, coe_lift, map_sub]; abel
    · rw [AddCircle.coe_sub, hse, coe_lift, map_sub]
  · refine ⟨lift (ρ g) - c - 1 / 4, ?_⟩
    ext x
    have e : g - x ∈ P ↔ x ∈ C := by rw [hP]; simp [σ]
    rw [← e, hband]
    simp only [mem_inter_iff, SetLike.mem_coe, mem_preimage, mem_image]
    have hG' : g - x ∈ hG.L.G ↔ x ∈ hG.L.G :=
      ⟨fun h => by simpa using hG.L.G.sub_mem hg h, fun h => hG.L.G.sub_mem hg h⟩
    rw [hG']
    refine and_congr_right fun _ => ⟨fun ⟨s, hs, hse⟩ => ⟨lift (ρ g) - s,
      ⟨by linarith [hs.2], by linarith [hs.1]⟩, ?_⟩, fun ⟨s, hs, hse⟩ => ⟨lift (ρ g) - s,
      ⟨by linarith [hs.2], by linarith [hs.1]⟩, ?_⟩⟩
    · rw [AddCircle.coe_sub, hse, coe_lift, map_sub]; abel
    · rw [AddCircle.coe_sub, hse, coe_lift, map_sub]

/-- **Link of the data with the cores.** -/
def Link {X Y Z KX KY KZ : Set Amb} {uX uY uZ q : Amb}
    (_D : T3Data hG χ X Y Z KX KY KZ uX uY uZ q) : Prop :=
  ∃ (r : Bool) (gX gY gZ : Amb), gX ∈ hG.L.G ∧ gY ∈ hG.L.G ∧ gZ ∈ hG.L.G ∧
    X = σ r gX ⁻¹' hG.Cr.core 0 ∧ Y = σ r gY ⁻¹' hG.Cr.core 1 ∧ Z = σ r gZ ⁻¹' hG.Cr.core 2 ∧
    KX = σ r gX ⁻¹' hG.Cr.K 0 ∧ KY = σ r gY ⁻¹' hG.Cr.K 1 ∧ KZ = σ r gZ ⁻¹' hG.Cr.K 2

lemma σ_reflect (r : Bool) (u g : Amb) (C : Set Amb) :
    (fun x => u - x) ⁻¹' (σ r g ⁻¹' C) = σ (!r) (if r then g - u else u + g) ⁻¹' C := by
  ext x
  cases r
  · simp only [σ, mem_preimage, Bool.not_false, if_true, Bool.false_eq_true, if_false]
    rw [show u - x + g = u + g - x by abel]
  · simp only [σ, mem_preimage, Bool.not_true, if_true, Bool.false_eq_true, if_false]
    rw [show g - (u - x) = x + (g - u) by abel]

lemma Link.reflect {X Y Z KX KY KZ : Set Amb} {uX uY uZ q : Amb}
    {D : T3Data hG χ X Y Z KX KY KZ uX uY uZ q} (hL : Link D) : Link D.reflect := by
  obtain ⟨r, gX, gY, gZ, hgX, hgY, hgZ, hX, hY, hZ, hKX, hKY, hKZ⟩ := hL
  have huX := D.XG D.uXX
  have huY := D.YG D.uYY
  have huZ := D.ZG D.uZZ
  have hm : ∀ {u g : Amb}, u ∈ hG.L.G → g ∈ hG.L.G → (if r then g - u else u + g) ∈ hG.L.G :=
    fun hu hg => by cases r <;> simp [hG.L.G.sub_mem hg hu, hG.L.G.add_mem hu hg]
  refine ⟨!r, _, _, _, hm huX hgX, hm huY hgY, hm huZ hgZ, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hX, σ_reflect]
  · rw [hY, σ_reflect]
  · rw [hZ, σ_reflect]
  · rw [hKX, σ_reflect]
  · rw [hKY, σ_reflect]
  · rw [hKZ, σ_reflect]

lemma σ_false (g : Amb) (C : Set Amb) : σ false g ⁻¹' C = (fun x => x + g) ⁻¹' C := by
  ext x; simp [σ]

/-- Traces of linked data lie in `G`. -/
lemma Link.K_sub (hα : hG.α = 1 / 4) {X Y Z KX KY KZ : Set Amb} {uX uY uZ q : Amb}
    {D : T3Data hG χ X Y Z KX KY KZ uX uY uZ q} (hL : Link D) :
    KX ⊆ hG.L.G ∧ KY ⊆ hG.L.G ∧ KZ ⊆ hG.L.G := by
  obtain ⟨r, gX, gY, gZ, hgX, hgY, hgZ, -, -, -, hKX, hKY, hKZ⟩ := hL
  have h : ∀ {g : Amb} (i j k : Fin 3), i ≠ j → j ≠ k → i ≠ k → g ∈ hG.L.G →
      σ r g ⁻¹' hG.Cr.K i ⊆ hG.L.G := fun i j k hij hjk hik hg x hx =>
    (σ_mem_G hg).1 (K_subset_G hG hα i j k hij hjk hik hx)
  rw [hKX, hKY, hKZ]
  exact ⟨h 0 1 2 (by decide) (by decide) (by decide) hgX, h 1 0 2 (by decide) (by decide) (by decide) hgY,
    h 2 0 1 (by decide) (by decide) (by decide) hgZ⟩

/-- **No character puts the three traces of linked data in closed semicircles.** -/
lemma Link.no_windows (hHT : ¬ HalfTurn F) {X Y Z KX KY KZ : Set Amb} {uX uY uZ q : Amb}
    {D : T3Data hG χ X Y Z KX KY KZ uX uY uZ q} (hL : Link D) (ρ : Character hG.L.G) :
    ¬ (InWindow (ρ.χ '' KX) (1 / 2) ∧ InWindow (ρ.χ '' KY) (1 / 2) ∧ InWindow (ρ.χ '' KZ) (1 / 2)) := by
  obtain ⟨r, gX, gY, gZ, -, -, -, -, -, -, hKX, hKY, hKZ⟩ := hL
  rintro ⟨w1, w2, w3⟩
  refine no_three_trace_windows hG hHT ρ fun i => ?_
  fin_cases i
  · rw [hKX] at w1; exact window_back ρ.χ r gX w1
  · rw [hKY] at w2; exact window_back ρ.χ r gY w2
  · rw [hKZ] at w3; exact window_back ρ.χ r gZ w3

/-- The character `χ` of data, as a `Character`. -/
def T3Data.char {X Y Z KX KY KZ : Set Amb} {uX uY uZ q : Amb}
    (D : T3Data hG χ X Y Z KX KY KZ uX uY uZ q) : Character hG.L.G :=
  ⟨χ, by
    obtain ⟨g, hg, hχg⟩ := D.surj ((1 / 2 : ℝ) : 𝕋)
    exact ⟨g, hg, by rw [hχg]; exact half_ne_zero⟩⟩

/-- **Remaining case A**, with the link. -/
def ConstStmt2 (F : FailSeq) : Prop :=
  ∀ (hG : GoodLimit F), hG.α = 1 / 4 → ∀ (χ : ContinuousAddMonoidHom Amb 𝕋) (X Y Z KX KY KZ : Set Amb)
    (uX uY uZ q : Amb) (D : T3Data hG χ X Y Z KX KY KZ uX uY uZ q), Link D → theta χ q < 1 / 2 →
      D.Lc → D.Uc → False

/-- **Remaining case B**, with the link. -/
def ExtStmt2 (F : FailSeq) : Prop :=
  ∀ (hG : GoodLimit F), hG.α = 1 / 4 → ∀ (χ : ContinuousAddMonoidHom Amb 𝕋) (X Y Z KX KY KZ : Set Amb)
    (uX uY uZ q : Amb) (D : T3Data hG χ X Y Z KX KY KZ uX uY uZ q), Link D → 1 / 2 < theta χ q → False

lemma interior_of2 (hHT : ¬ HalfTurn F) (hC : ConstStmt2 F) (hα : hG.α = 1 / 4)
    {X Y Z KX KY KZ : Set Amb} {uX uY uZ q : Amb} (D : T3Data hG χ X Y Z KX KY KZ uX uY uZ q)
    (hL : Link D) (ht : theta χ q < 1 / 2) : False := by
  by_cases hc : D.Lc ∧ D.Uc
  · exact hC hG hα χ X Y Z KX KY KZ uX uY uZ q D hL ht hc.1 hc.2
  · obtain ⟨h1, h2, h3⟩ := hL.K_sub hα
    exact hL.no_windows hHT D.char (D.step6 ht hc h1 h2 h3)

/-- **The three-tight case from cases A and B** (with links). -/
theorem three_tight_of2 (hHT : ¬ HalfTurn F) (hC : ConstStmt2 F) (hE : ExtStmt2 F)
    (hα : hG.α = 1 / 4) {X Y Z KX KY KZ : Set Amb} {uX uY uZ q : Amb}
    (D : T3Data hG χ X Y Z KX KY KZ uX uY uZ q) (hL : Link D) : False := by
  rcases lt_trichotomy (theta χ q) (1 / 2) with ht | ht | ht
  · exact interior_of2 hHT hC hα D hL ht
  · exact interior_of2 hHT hC hα D.reflect hL.reflect (by rw [D.theta_reflect ht.le, ht]; norm_num)
  · exact hE hG hα χ X Y Z KX KY KZ uX uY uZ q D hL ht

/-- **4.2–4.7 `no_semicircles_at_four`, given cases A and B with links.** -/
theorem no_semicircles_at_four_of3 (hHT : ¬ HalfTurn F) (hPD : PairDiam F) (hNI : NoIntIsoStmt)
    (hC : ConstStmt2 F) (hE : ExtStmt2 F) (hG : GoodLimit F) (hα : hG.α = 1 / 4)
    (χ : Character hG.L.G) :
    ¬ ∀ i : Fin 3, InWindow (χ.χ '' hG.Cr.core i) (1 / 2) := by
  intro hw
  have hsurj := surj_of_connected hG.L.closed hG.L.connected χ.χ χ.nontrivial
  have ht := reduce_to_three_tight hG hHT hPD hNI hα χ hw
  obtain ⟨gX, hgX, uX, hXb, huX, huXθ⟩ := ht 0
  obtain ⟨gY, hgY, uY, hYb, huY, huYθ⟩ := ht 1
  obtain ⟨gZ, hgZ, uZ, hZb, huZ, huZθ⟩ := ht 2
  have D := t3data_of hG hα hsurj hgX hgY hgZ hXb hYb hZb huX huXθ huY huYθ huZ huZθ
  refine three_tight_of2 hHT hC hE hα D ⟨false, gX, gY, gZ, core_subset_G hG 0 hgX,
    core_subset_G hG 1 hgY, core_subset_G hG 2 hgZ, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> rw [σ_false]

end BridgePlan.Windows
