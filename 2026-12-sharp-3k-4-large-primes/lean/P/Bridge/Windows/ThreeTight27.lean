import P.Bridge.Windows.ThreeTight26

/-!
# Three tight cores, case B2: slices of mass `1/2` and cosets (w5 Steps 7–8, exterior case)

`slice_half_low_ext`, `slice_half_up_ext`: with constant profiles, every exterior slice has mass `1/2`.
`fibre_half_of_slices`: slices of mass `1/2` near a point give a fibre of mass `≥ 1/2` there.
-/

open Set MeasureTheory Topology Filter
open scoped Pointwise ENNReal

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace BridgePlan.Windows

local notation "𝕋" => UnitAddCircle

variable {F : FailSeq} {hG : GoodLimit F} {χ : ContinuousAddMonoidHom Amb 𝕋}

attribute [local instance] compact_kerIn

/-- **Slices of mass `1/2` from monotone slices and a constant profile** (generic: `mono` gives the
direction: nonincreasing (`true`) or nondecreasing (`false`) slices over `(α, β)`). -/
lemma slice_half_gen (hsurj : ∀ y : 𝕋, ∃ g ∈ hG.L.G, χ g = y) {P : Set Amb} (hP : IsClosed P)
    {α β : ℝ} (hα : 0 ≤ α) (hβ : β ≤ 1 / 2)
    (hC : ∀ a b, α ≤ a → a ≤ b → b ≤ β → hm hG χ P (Icc a b) = (b - a) / 2) (dec : Bool)
    (hmono : ∀ g ∈ hG.L.G, ∀ g' ∈ hG.L.G, α < theta χ g → theta χ g ≤ theta χ g' → theta χ g' < β →
      (if dec then haarH (kerIn hG.L.G χ) (fibre (kerIn hG.L.G χ) g' P) ≤
          haarH (kerIn hG.L.G χ) (fibre (kerIn hG.L.G χ) g P)
        else haarH (kerIn hG.L.G χ) (fibre (kerIn hG.L.G χ) g P) ≤
          haarH (kerIn hG.L.G χ) (fibre (kerIn hG.L.G χ) g' P)))
    {g : Amb} (hg : g ∈ hG.L.G) (hθ : theta χ g ∈ Ioo α β) :
    haarH (kerIn hG.L.G χ) (fibre (kerIn hG.L.G χ) g P) = ENNReal.ofReal (1 / 2) := by
  set H := kerIn hG.L.G χ
  set s₀ := theta χ g with hs₀
  have hfin : haarH H (fibre H g P) ≠ ⊤ := measure_ne_top _ _
  set c := (haarH H (fibre H g P)).toReal with hc
  have hc0 : 0 ≤ c := ENNReal.toReal_nonneg
  have hcE : haarH H (fibre H g P) = ENNReal.ofReal c := (ENNReal.ofReal_toReal hfin).symm
  have hPm := hP.measurableSet
  rw [hcE]; congr 1
  by_contra hne
  -- bounds on one side of `s₀`
  have upper : ∀ a b, α ≤ a → a < b → b ≤ β →
      (∀ g' ∈ hG.L.G, theta χ g' ∈ Ioo a b → haarH H (fibre H g' P) ≤ ENNReal.ofReal c) →
      (b - a) / 2 ≤ c * (b - a) := by
    intro a b ha hab hb hle
    have := cmp_le_real hsurj hPm measurableSet_Ioo (fun x hx => ⟨by linarith [hx.1], by linarith [hx.2]⟩)
      hc0 (E := Ioo a b) hle
    rw [Real.volume_real_Ioo_of_le hab.le] at this
    have h2 := hC a b ha hab.le hb
    rw [← hm_Ioo_eq_Icc hG hsurj P hPm hab] at h2
    unfold hm at h2; rw [inter_comm] at h2
    linarith
  have lower : ∀ a b, α ≤ a → a < b → b ≤ β →
      (∀ g' ∈ hG.L.G, theta χ g' ∈ Ioo a b → ENNReal.ofReal c ≤ haarH H (fibre H g' P)) →
      c * (b - a) ≤ (b - a) / 2 := by
    intro a b ha hab hb hle
    have := cmp_ge_real hsurj hPm measurableSet_Ioo (fun x hx => ⟨by linarith [hx.1], by linarith [hx.2]⟩)
      hc0 (E := Ioo a b) hle
    rw [Real.volume_real_Ioo_of_le hab.le] at this
    have h2 := hC a b ha hab.le hb
    rw [← hm_Ioo_eq_Icc hG hsurj P hPm hab] at h2
    unfold hm at h2; rw [inter_comm] at h2
    linarith
  cases dec
  · -- nondecreasing slices
    simp only [Bool.false_eq_true, if_false] at hmono
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have := upper α s₀ le_rfl hθ.1 hθ.2.le (fun g' hg' hθ' => by
        rw [← hcE]; exact hmono g' hg' g hg hθ'.1 hθ'.2.le hθ.2)
      nlinarith [hθ.1]
    · have := lower s₀ β hθ.1.le hθ.2 le_rfl (fun g' hg' hθ' => by
        rw [← hcE]; exact hmono g hg g' hg' hθ.1 hθ'.1.le hθ'.2)
      nlinarith [hθ.2]
  · -- nonincreasing slices
    simp only [if_true] at hmono
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have := upper s₀ β hθ.1.le hθ.2 le_rfl (fun g' hg' hθ' => by
        rw [← hcE]; exact hmono g hg g' hg' hθ.1 hθ'.1.le hθ'.2)
      nlinarith [hθ.2]
    · have := lower α s₀ le_rfl hθ.1 hθ.2.le (fun g' hg' hθ' => by
        rw [← hcE]; exact hmono g' hg' g hg hθ'.1 hθ'.2.le hθ.2)
      nlinarith [hθ.1]

/-- Slices of mass `1/2` at phases approaching that of `b` give a fibre of mass `≥ 1/2` over `b`. -/
lemma fibre_half_of_slices (hsurj : ∀ y : 𝕋, ∃ g ∈ hG.L.G, χ g = y) {P : Set Amb} (hP : IsClosed P)
    {b : Amb} (hb : b ∈ hG.L.G) {α β : ℝ} (hα : 0 ≤ α) (hαβ : α < β) (hβ : β < 1)
    (hend : theta χ b = α ∨ theta χ b = β)
    (hhalf : ∀ g ∈ hG.L.G, theta χ g ∈ Ioo α β →
      haarH (kerIn hG.L.G χ) (fibre (kerIn hG.L.G χ) g P) = ENNReal.ofReal (1 / 2)) :
    ENNReal.ofReal (1 / 2) ≤ haarH (kerIn hG.L.G χ) (fibre (kerIn hG.L.G χ) b P) := by
  refine fibre_ge_of_near hsurj hP hb fun δ hδ => ?_
  set e := min (δ / 2) ((β - α) / 2) with he
  have he0 : 0 < e := lt_min (by linarith) (by linarith)
  have heδ : e < δ := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have heβ : e ≤ (β - α) / 2 := min_le_right _ _
  rcases hend with h | h
  · obtain ⟨g, hg, hχg⟩ := hsurj ((α + e : ℝ) : 𝕋)
    have hθg : theta χ g = α + e := theta_eq_of_chi χ (by linarith) (by linarith) hχg
    refine ⟨g, hg, by rw [hθg, h, abs_lt]; constructor <;> linarith, (hhalf g hg ?_).ge⟩
    rw [hθg]; constructor <;> linarith
  · obtain ⟨g, hg, hχg⟩ := hsurj ((β - e : ℝ) : 𝕋)
    have hθg : theta χ g = β - e := theta_eq_of_chi χ (by linarith) (by linarith) hχg
    refine ⟨g, hg, by rw [hθg, h, abs_lt]; constructor <;> linarith, (hhalf g hg ?_).ge⟩
    rw [hθg]; constructor <;> linarith

end BridgePlan.Windows
