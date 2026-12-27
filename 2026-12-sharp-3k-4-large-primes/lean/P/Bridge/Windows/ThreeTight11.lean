import P.Bridge.Windows.ThreeTight10

/-!
# Three tight cores, case A: the shape of the sides (w5 Step 8)

`Lc_reflect`: a constant upper profile is a constant lower profile of the reflected data.
`shape_A`: in the interior case with both profiles constant there are a character `ψ` with `2ψ = χ`
on `G` and offsets `v₀, v₂` with: over `(0,t)`, `x ∈ X ↔ ψ x = θx/2 + v₀`; over `(t,1/2)`,
`x ∈ X ↔ ψ x = θx/2 + v₂`.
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

lemma Lc_reflect (ht : theta χ q < 1 / 2) (hUc : D.Uc) : D.reflect.Lc := by
  intro a b ha hab hb
  rw [D.theta_reflect ht.le] at hb
  have := D.hmU (a := a) (b := b) ha (by linarith [theta_nonneg χ q])
  show hm hG χ D.PU (Icc a b) = (b - a) / 2
  rw [this, hUc (1 / 2 - b) (1 / 2 - a) (by linarith) (by linarith) (by linarith)]
  ring

/-- **The shape in case A.** -/
theorem shape_A (ht : theta χ q < 1 / 2) (hLc : D.Lc) (hUc : D.Uc) :
    ∃ ψ : ContinuousAddMonoidHom Amb 𝕋, (∀ g ∈ hG.L.G, 2 • ψ g = χ g) ∧ ∃ v₀ v₂ : 𝕋,
      (∀ x ∈ hG.L.G, theta χ x ∈ Ioo 0 (theta χ q) →
        (x ∈ X ↔ ψ x = ((theta χ x / 2 : ℝ) : 𝕋) + v₀)) ∧
      (∀ x ∈ hG.L.G, theta χ x ∈ Ioo (theta χ q) (1 / 2) →
        (x ∈ X ↔ ψ x = ((theta χ x / 2 : ℝ) : 𝕋) + v₂)) := by
  set t := theta χ q with htdef
  have ht0 := theta_nonneg χ q
  have hθ' := D.theta_reflect ht.le
  -- the upper part, from the reflected data
  obtain ⟨ψ, hψ, v₁, hv₁⟩ := D.reflect.lower_shape (by rw [hθ']; linarith) (D.Lc_reflect ht hUc)
    (by rw [hθ']; linarith)
  have huX := D.XG D.uXX
  have hup : ∀ x ∈ hG.L.G, theta χ x ∈ Ioo t (1 / 2) →
      (x ∈ X ↔ ψ x = ((theta χ x / 2 : ℝ) : 𝕋) + (ψ uX - ((1 / 4 : ℝ) : 𝕋) - v₁)) := by
    intro x hx hθx
    have hyG : uX - x ∈ hG.L.G := hG.L.G.sub_mem huX hx
    have hyθ : theta χ (uX - x) = 1 / 2 - theta χ x := by
      rw [theta_sub χ (by rw [D.uXθ]; linarith [hθx.2]), D.uXθ]
    have h := hv₁ (uX - x) hyG (by rw [hyθ, hθ']; constructor <;> linarith [hθx.1, hθx.2])
    have e : uX - x ∈ (fun y => uX - y) ⁻¹' X ↔ x ∈ X := by simp
    rw [← e, h, hyθ, map_sub]
    constructor
    · intro h'
      rw [show ψ x = ψ uX - (ψ uX - ψ x) by abel, h']
      rw [show ((1 / 2 - theta χ x) / 2 : ℝ) = 1 / 4 - theta χ x / 2 by ring, AddCircle.coe_sub]
      abel
    · intro h'
      rw [h', show ((1 / 2 - theta χ x) / 2 : ℝ) = 1 / 4 - theta χ x / 2 by ring, AddCircle.coe_sub]
      abel
  rcases ht0.lt_or_eq with htpos | ht0'
  · obtain ⟨ψ', hψ', v₀, hv₀⟩ := D.lower_shape ht.le hLc htpos
    have heq := half_unique hG.L.connected χ ψ ψ' hψ hψ'
    refine ⟨ψ, hψ, v₀, _, fun x hx hθx => ?_, hup⟩
    rw [heq x hx]; exact hv₀ x hx hθx
  · refine ⟨ψ, hψ, 0, _, fun x hx hθx => ?_, hup⟩
    exfalso; have := hθx.2; rw [htdef, ← ht0'] at this; linarith [hθx.1]

end T3Data

end BridgePlan.Windows
