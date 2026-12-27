import P.Bridge.Windows.TwoTight5

/-!
# 4.2: reduction of `no_semicircles_at_four` to three tight cores

`least_data`: a core in a closed semicircle, translated by a point over the start of its least arc,
lies over `[0,L]` (`1/4 ≤ L ≤ 1/2`) with a point over `L`. `reduce_to_three_tight`: if the three cores
lie in closed semicircles of a character, all three least arcs have length exactly `1/2` (the cases
with zero, one or two tight sides are `no_tight_side`, `one_tight_side`, `two_tight_small`).
-/

open Set MeasureTheory Topology Filter
open scoped Pointwise

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace BridgePlan.Windows

local notation "𝕋" => UnitAddCircle
local notation "arc" => CirclePlan.arc 1

variable {F : FailSeq} (hG : GoodLimit F) {χ : ContinuousAddMonoidHom Amb 𝕋}

/-- Tightness data of a core in a semicircle. -/
def Tight (hG : GoodLimit F) (χ : ContinuousAddMonoidHom Amb 𝕋) (i : Fin 3) : Prop :=
  ∃ g ∈ hG.Cr.core i, ∃ u : Amb, (∀ x ∈ (fun x => x + g) ⁻¹' hG.Cr.core i, theta χ x ∈ Icc 0 (1 / 2)) ∧
    u ∈ (fun x => x + g) ⁻¹' hG.Cr.core i ∧ theta χ u = 1 / 2

/-- **Least data of a core in a semicircle.** -/
lemma least_data (hα : hG.α = 1 / 4) (hsurj : ∀ y : 𝕋, ∃ g ∈ hG.L.G, χ g = y) (i : Fin 3)
    (hw : InWindow (χ '' hG.Cr.core i) (1 / 2)) :
    ∃ g ∈ hG.Cr.core i, ∃ L : ℝ, 1 / 4 ≤ L ∧ L ≤ 1 / 2 ∧
      (∀ x ∈ (fun x => x + g) ⁻¹' hG.Cr.core i, theta χ x ∈ Icc 0 L) ∧
      (∃ y ∈ (fun x => x + g) ⁻¹' hG.Cr.core i, theta χ y = L) ∧
      χ '' hG.Cr.core i ⊆ arc (theta χ g) L := by
  obtain ⟨c₀, hc₀⟩ := hw
  have hcl : IsClosed (χ '' hG.Cr.core i) :=
    ((core_closed hG i).isCompact.image χ.continuous).isClosed
  obtain ⟨a, b, hca, hab, hbc, hsub, ha, hb⟩ :=
    least_arc hcl ((core_nonempty hG hα i).image _) (by norm_num) (by norm_num) hc₀
  obtain ⟨g, hg, hga⟩ := ha
  obtain ⟨y, hy, hyb⟩ := hb
  have hgG := core_subset_G hG i hg
  have hband : ∀ x ∈ (fun x => x + g) ⁻¹' hG.Cr.core i, theta χ x ∈ Icc 0 (b - a) := by
    intro x hx
    obtain ⟨s, hs, hse⟩ := hsub ⟨x + g, hx, rfl⟩
    have hχx : χ x = ((s - a : ℝ) : 𝕋) := by
      have : χ x = χ (x + g) - χ g := by rw [map_add]; abel
      rw [this, ← hse, hga, AddCircle.coe_sub]
    rw [theta_eq_of_chi χ (by linarith [hs.1]) (by linarith [hs.2]) hχx]
    constructor <;> linarith [hs.1, hs.2]
  have hga' : theta χ g = a - ⌊a⌋ := by
    apply theta_eq_of_chi χ (by linarith [Int.floor_le a]) (by linarith [Int.lt_floor_add_one a])
    rw [hga, AddCircle.coe_sub]
    have : (((⌊a⌋ : ℤ) : ℝ) : 𝕋) = 0 := by
      rw [show ((⌊a⌋ : ℤ) : ℝ) = (⌊a⌋ : ℤ) • (1 : ℝ) by simp]
      exact (AddCircle.coe_eq_zero_iff (p := (1:ℝ))).2 ⟨⌊a⌋, rfl⟩
    rw [this, sub_zero]
  refine ⟨g, hg, b - a, ?_, by linarith, hband, ⟨y - g, by simpa using hy, ?_⟩, ?_⟩
  · have h1 : Measure.real (hG.L.μ : Measure Amb) ((fun x => x + g) ⁻¹' hG.Cr.core i) = 1 / 4 := by
      rw [measureReal_translate hG (core_closed hG i).measurableSet hgG, core_mass hG hα i]
    have h2 := measureReal_theta_Icc hG hsurj (a := 0) (b := b - a) le_rfl (by linarith)
    have h3 : Measure.real (hG.L.μ : Measure Amb) ((fun x => x + g) ⁻¹' hG.Cr.core i) ≤
        Measure.real (hG.L.μ : Measure Amb) (theta χ ⁻¹' Icc 0 (b - a)) :=
      measureReal_mono (fun x hx => hband x hx) (measure_ne_top _ _)
    rw [h2, h1, sub_zero, max_eq_left (by linarith)] at h3
    exact h3
  · apply theta_eq_of_chi χ (by linarith) (by linarith)
    rw [map_sub, hga, hyb, AddCircle.coe_sub]
  · rw [show arc (theta χ g) (b - a) = arc a (b - a) from by
      rw [hga']; apply arc_congr (by linarith); rw [AddCircle.coe_sub]
      have : (((⌊a⌋ : ℤ) : ℝ) : 𝕋) = 0 := by
        rw [show ((⌊a⌋ : ℤ) : ℝ) = (⌊a⌋ : ℤ) • (1 : ℝ) by simp]
        exact (AddCircle.coe_eq_zero_iff (p := (1:ℝ))).2 ⟨⌊a⌋, rfl⟩
      rw [this, sub_zero]]
    exact hsub

/-- **Reduction of 4.2–4.7 to three tight cores.** -/
theorem reduce_to_three_tight (hHT : ¬ HalfTurn F) (hPD : PairDiam F) (hNI : NoIntIsoStmt)
    (hα : hG.α = 1 / 4) (χ : Character hG.L.G) (hw : ∀ i, InWindow (χ.χ '' hG.Cr.core i) (1 / 2)) :
    ∀ i, Tight hG χ.χ i := by
  have hsurj := surj_of_connected hG.L.closed hG.L.connected χ.χ χ.nontrivial
  have hld := fun i => least_data hG hα hsurj i (hw i)
  -- each core is tight or lies in an arc shorter than `1/2`
  have hdich : ∀ i, Tight hG χ.χ i ∨ ∃ c L, 0 ≤ L ∧ L < 1 / 2 ∧ χ.χ '' hG.Cr.core i ⊆ arc c L := by
    intro i
    obtain ⟨g, hg, L, hL4, hL2, hb, ⟨y, hy, hyθ⟩, hcov⟩ := hld i
    rcases hL2.lt_or_eq with h | h
    · exact Or.inr ⟨_, L, by linarith, h, hcov⟩
    · subst h; exact Or.inl ⟨g, hg, y, hb, hy, hyθ⟩
  have key : ∀ i j k : Fin 3, i ≠ j → j ≠ k → i ≠ k → Tight hG χ.χ i → ¬ Tight hG χ.χ j →
      ¬ Tight hG χ.χ k → False := by
    intro i j k hij hjk hik hi hj hk
    obtain ⟨g, hg, u, hb, hu, huθ⟩ := hi
    exact one_tight_side hG hHT hPD hNI hα χ hij hjk hik hg hb hu huθ
      ((hdich j).resolve_left hj) ((hdich k).resolve_left hk)
  have key2 : ∀ i j k : Fin 3, i ≠ j → j ≠ k → i ≠ k → Tight hG χ.χ i → Tight hG χ.χ j →
      ¬ Tight hG χ.χ k → False := by
    intro i j k hij hjk hik hi hj hk
    obtain ⟨gX, hgX, uX, hXb, huX, huXθ⟩ := hi
    obtain ⟨gY, hgY, uY, hYb, huY, huYθ⟩ := hj
    exact two_tight_small hG hPD hα χ hij hjk hik hgX hgY hXb hYb huX huXθ huY huYθ
      ((hdich k).resolve_left hk)
  have key0 : ¬ Tight hG χ.χ 0 → ¬ Tight hG χ.χ 1 → ¬ Tight hG χ.χ 2 → False := fun h0 h1 h2 =>
    no_tight_side hG hHT hPD hNI hα χ fun m => by
      fin_cases m
      · exact (hdich 0).resolve_left h0
      · exact (hdich 1).resolve_left h1
      · exact (hdich 2).resolve_left h2
  intro i
  by_contra hi
  by_cases h0 : Tight hG χ.χ 0 <;> by_cases h1 : Tight hG χ.χ 1 <;> by_cases h2 : Tight hG χ.χ 2
  · fin_cases i <;> contradiction
  · exact key2 0 1 2 (by decide) (by decide) (by decide) h0 h1 h2
  · exact key2 0 2 1 (by decide) (by decide) (by decide) h0 h2 h1
  · exact key 0 1 2 (by decide) (by decide) (by decide) h0 h1 h2
  · exact key2 1 2 0 (by decide) (by decide) (by decide) h1 h2 h0
  · exact key 1 0 2 (by decide) (by decide) (by decide) h1 h0 h2
  · exact key 2 0 1 (by decide) (by decide) (by decide) h2 h0 h1
  · exact key0 h0 h1 h2

end BridgePlan.Windows
