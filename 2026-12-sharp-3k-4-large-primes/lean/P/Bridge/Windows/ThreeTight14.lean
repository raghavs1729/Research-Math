import P.Bridge.Windows.ThreeTight13

/-!
# Three tight cores, case A: the sides `Y`, `Z`, single bands, and the half character

`Uc_reflect`; `LB_of`, `UB_of`: the bands of `Y`, `Z` from those of `X` (coinciding parts; the upper
offset moves by `ψ (uX - uP)`); `psi_char`, `psi_surj`: the half character is a character of `G`;
`no_single`: a linked side whose two offsets agree (or with `t = 0`) is a full band, excluded by
`no_full_band'`.
-/

open Set MeasureTheory Topology Filter
open scoped Pointwise

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace BridgePlan.Windows

local notation "𝕋" => UnitAddCircle

variable {F : FailSeq} {hG : GoodLimit F} {χ : ContinuousAddMonoidHom Amb 𝕋}

/-- A half character of a nontrivial character is nontrivial on `G`. -/
lemma psi_nontrivial {ψ : ContinuousAddMonoidHom Amb 𝕋} (hψ2 : ∀ g ∈ hG.L.G, 2 • ψ g = χ g)
    (hsurj : ∀ y : 𝕋, ∃ g ∈ hG.L.G, χ g = y) : ∃ g ∈ hG.L.G, ψ g ≠ 0 := by
  obtain ⟨g, hg, hχg⟩ := hsurj ((1 / 2 : ℝ) : 𝕋)
  refine ⟨g, hg, fun h => half_ne_zero ?_⟩
  show ((1 / 2 : ℝ) : 𝕋) = 0
  rw [← hχg, ← hψ2 g hg, h, smul_zero]

lemma psi_surj {ψ : ContinuousAddMonoidHom Amb 𝕋} (hψ2 : ∀ g ∈ hG.L.G, 2 • ψ g = χ g)
    (hsurj : ∀ y : 𝕋, ∃ g ∈ hG.L.G, χ g = y) : ∀ y : 𝕋, ∃ g ∈ hG.L.G, ψ g = y :=
  surj_of_connected hG.L.closed hG.L.connected ψ (psi_nontrivial hψ2 hsurj)

/-- **A linked side whose offsets agree is excluded** (`no_full_band'`). -/
theorem no_single (hHT : ¬ HalfTurn F) (hNI : NoIntIsoStmt) (hα : hG.α = 1 / 4)
    (hsurj : ∀ y : 𝕋, ∃ g ∈ hG.L.G, χ g = y) {P : Set Amb} (hPcl : IsClosed P)
    (hreg : P ⊆ closure (gint hG.L.G P)) (hband : ∀ x ∈ P, theta χ x ∈ Icc 0 (1 / 2))
    {i : Fin 3} {r : Bool} {g : Amb} (hg : g ∈ hG.L.G) (hP : P = σ r g ⁻¹' hG.Cr.core i)
    {ψ : ContinuousAddMonoidHom Amb 𝕋} (hψ2 : ∀ g ∈ hG.L.G, 2 • ψ g = χ g) {v : 𝕋} (hv : 2 • v = 0)
    {t : ℝ} (ht0 : 0 ≤ t) (ht : t < 1 / 2) (hL : LB (hG := hG) (χ := χ) P ψ v t)
    (hU : UB (hG := hG) (χ := χ) P ψ v t) : False := by
  have hψs := psi_surj hψ2 hsurj
  have he := eq_band hsurj hPcl hreg hband hψ2 hψs hv ht0 ht hL hU
  rw [arcC_eq_coe, add_zero] at he
  obtain ⟨c', hc'⟩ := band_back ψ (core_subset_G hG i) hg hP he
  exact no_full_band' hHT hNI hG hα ⟨ψ, psi_nontrivial hψ2 hsurj⟩ i c' hc'

namespace T3Data

variable {X Y Z KX KY KZ : Set Amb} {uX uY uZ q : Amb}
  (D : T3Data hG χ X Y Z KX KY KZ uX uY uZ q)
include D

lemma Uc_reflect (ht : theta χ q < 1 / 2) (hLc : D.Lc) : D.reflect.Uc := by
  intro a b ha hab hb
  rw [D.theta_reflect ht.le] at ha
  have := D.hmU (a := a) (b := b) (by linarith [theta_nonneg χ q]) hb
  show hm hG χ D.PU (Icc a b) = (b - a) / 2
  rw [this, hLc (1 / 2 - b) (1 / 2 - a) (by linarith) (by linarith) (by linarith)]
  ring

/-- Lower bands of a side coinciding with `X` below `t`. -/
lemma LB_of {P : Set Amb} (hiff : ∀ p ∈ hG.L.G, theta χ p ∈ Ioo 0 (theta χ q) → (p ∈ X ↔ p ∈ P))
    {ψ : ContinuousAddMonoidHom Amb 𝕋} {v : 𝕋}
    (h : LB (hG := hG) (χ := χ) X ψ v (theta χ q)) : LB (hG := hG) (χ := χ) P ψ v (theta χ q) :=
  fun x hx hθ => (hiff x hx hθ).symm.trans (h x hx hθ)

/-- Upper bands of a side coinciding with `X` above `t` in inward coordinates. -/
lemma UB_of (ht : theta χ q < 1 / 2) {P : Set Amb} {uP : Amb} (huP : uP ∈ hG.L.G)
    (huPθ : theta χ uP = 1 / 2)
    (hiff : ∀ p ∈ hG.L.G, theta χ p ∈ Ioo 0 (1 / 2 - theta χ q) → (uX - p ∈ X ↔ uP - p ∈ P))
    {ψ : ContinuousAddMonoidHom Amb 𝕋} {v : 𝕋}
    (h : UB (hG := hG) (χ := χ) X ψ v (theta χ q)) :
    UB (hG := hG) (χ := χ) P ψ (v - ψ (uX - uP)) (theta χ q) := by
  intro y hy hθy
  have huX := D.XG D.uXX
  have hpG : uP - y ∈ hG.L.G := hG.L.G.sub_mem huP hy
  have hpθ : theta χ (uP - y) = 1 / 2 - theta χ y := by
    rw [theta_sub χ (by rw [huPθ]; linarith [hθy.2]), huPθ]
  have h1 := hiff (uP - y) hpG (by rw [hpθ]; constructor <;> linarith [hθy.1, hθy.2])
  rw [sub_sub_cancel] at h1
  have hzG : uX - (uP - y) ∈ hG.L.G := hG.L.G.sub_mem huX hpG
  have hzθ : theta χ (uX - (uP - y)) = theta χ y := by
    apply theta_eq_of_chi χ (theta_nonneg χ y) (theta_lt_one χ y)
    rw [map_sub, map_sub, chi_eq_theta χ uX, chi_eq_theta χ uP, chi_eq_theta χ y, D.uXθ, huPθ]
    abel
  rw [← h1, h _ hzG (by rw [hzθ]; exact hθy), hzθ]
  have : ψ (uX - (uP - y)) = ψ y + ψ (uX - uP) := by
    rw [show uX - (uP - y) = y + (uX - uP) by abel, map_add]
  rw [this]
  constructor
  · intro h'
    rw [show ψ y = (ψ y + ψ (uX - uP)) - ψ (uX - uP) by abel, h']; abel
  · intro h'; rw [h']; abel

end T3Data

end BridgePlan.Windows
