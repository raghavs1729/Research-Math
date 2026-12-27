import P.Bridge.Windows.ThreeTight16

/-!
# Three tight cores, case B (exterior case `t > 1/2`): comparisons, masses, motions (w5 Steps 2–3)

`s = t - 1/2`. Lower parts over `[0,s]`, compared at the opposite end (`ρ = q - u_N`); upper parts
over `[s,1/2]`, compared with `ρ = q`. `masses_ext`: lower masses `s/2`, upper `(1/2-s)/2`;
`low_iff_ext`, `up_iff_ext`: the exact identities; `motion_low_ext` (the lower part of `X` moves down by
entries of `Y` near `uY`), `motion_up_ext` (the upper part moves up by entries of `Y` near `0`).
-/

open Set MeasureTheory Topology Filter
open scoped Pointwise

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace BridgePlan.Windows

local notation "𝕋" => UnitAddCircle

variable {F : FailSeq} {hG : GoodLimit F} {χ : ContinuousAddMonoidHom Amb 𝕋}

namespace T3Data

variable {X Y Z KX KY KZ : Set Amb} {uX uY uZ q : Amb}
  (D : T3Data hG χ X Y Z KX KY KZ uX uY uZ q)
include D

lemma θqu_ext (ht : 1 / 2 < theta χ q) {u : Amb} (hu : theta χ u = 1 / 2) :
    theta χ (q - u) = theta χ q - 1 / 2 := by
  rw [theta_sub χ (by rw [hu]; linarith), hu]

lemma low_le_ext (ht : 1 / 2 < theta χ q) {P₁ P₂ : Set Amb} (hP₁ : IsClosed P₁) {u : Amb}
    (huG : u ∈ hG.L.G) (hu : theta χ u = 1 / 2) (hav : ∀ x ∈ P₁, q - (x + u) ∉ gint hG.L.G P₂) :
    hm hG χ P₁ (Icc 0 (theta χ q - 1 / 2)) + hm hG χ (gint hG.L.G P₂) (Icc 0 (theta χ q - 1 / 2)) ≤
      theta χ q - 1 / 2 := by
  have hqu := D.θqu_ext ht hu
  have := exact_le hG D.surj hP₁.measurableSet (hG.L.G.sub_mem D.qG huG) (P₂ := P₂)
    (a := 0) (b := theta χ q - 1 / 2) le_rfl (by linarith) (by rw [hqu])
    (fun x hx => by rw [show q - u - x = q - (x + u) by abel]; exact hav x hx)
  simp only [hqu, sub_self, sub_zero] at this; exact this

lemma up_le_ext (ht : 1 / 2 < theta χ q) {P₁ P₂ : Set Amb} (hP₁ : IsClosed P₁)
    (hav : ∀ x ∈ P₁, q - x ∉ gint hG.L.G P₂) :
    hm hG χ P₁ (Icc (theta χ q - 1 / 2) (1 / 2)) +
      hm hG χ (gint hG.L.G P₂) (Icc (theta χ q - 1 / 2) (1 / 2)) ≤ 1 - theta χ q := by
  have := exact_le hG D.surj hP₁.measurableSet D.qG (P₂ := P₂) (a := theta χ q - 1 / 2) (b := 1 / 2)
    (by linarith) (by linarith [theta_lt_one χ q]) ht.le hav
  rwa [show theta χ q - (theta χ q - 1 / 2) = 1 / 2 by ring,
    show 1 / 2 - (theta χ q - 1 / 2) = 1 - theta χ q by ring] at this

/-- **Exterior case: all comparisons exact, masses `s/2` and `(1/2 - s)/2`.** -/
theorem masses_ext (ht : 1 / 2 < theta χ q) :
    hm hG χ X (Icc 0 (theta χ q - 1 / 2)) = (theta χ q - 1 / 2) / 2 ∧
    hm hG χ Y (Icc 0 (theta χ q - 1 / 2)) = (theta χ q - 1 / 2) / 2 ∧
    hm hG χ Z (Icc 0 (theta χ q - 1 / 2)) = (theta χ q - 1 / 2) / 2 ∧
    hm hG χ X (Icc (theta χ q - 1 / 2) (1 / 2)) = (1 - theta χ q) / 2 ∧
    hm hG χ Y (Icc (theta χ q - 1 / 2) (1 / 2)) = (1 - theta χ q) / 2 ∧
    hm hG χ Z (Icc (theta χ q - 1 / 2) (1 / 2)) = (1 - theta χ q) / 2 := by
  have h1 := theta_lt_one χ q
  have gY := fun E => hm_gint hG (χ := χ) D.Ycl.measurableSet D.Ynull E
  have gZ := fun E => hm_gint hG (χ := χ) D.Zcl.measurableSet D.Znull E
  have huX := D.XG D.uXX
  have huY := D.YG D.uYY
  have huZ := D.ZG D.uZZ
  have lXZ := D.low_le_ext ht D.Xcl huY D.uYθ (P₂ := Z) (fun x hx => D.TXY x (D.XK hx) uY D.uYY)
  have lYZ := D.low_le_ext ht D.Ycl huX D.uXθ (P₂ := Z) (fun x hx => D.TYX x (D.YK hx) uX D.uXX)
  have lXY := D.low_le_ext ht D.Xcl huZ D.uZθ (P₂ := Y) (fun x hx => D.TXZ x (D.XK hx) uZ D.uZZ)
  have uXZ := D.up_le_ext ht D.Xcl (P₂ := Z) (fun x hx => by simpa using D.TXY x (D.XK hx) 0 D.Y0)
  have uYZ := D.up_le_ext ht D.Ycl (P₂ := Z) (fun x hx => by simpa using D.TYX x (D.YK hx) 0 D.X0)
  have uXY := D.up_le_ext ht D.Xcl (P₂ := Y) (fun x hx => by simpa using D.TXZ x (D.XK hx) 0 D.Z0)
  rw [gY] at lXY uXY
  rw [gZ] at lXZ uXZ lYZ uYZ
  have sX := D.split_mass D.Xcl D.Xmass D.Xband (t := theta χ q - 1 / 2) (by linarith) (by linarith)
  have sY := D.split_mass D.Ycl D.Ymass D.Yband (t := theta χ q - 1 / 2) (by linarith) (by linarith)
  have sZ := D.split_mass D.Zcl D.Zmass D.Zband (t := theta χ q - 1 / 2) (by linarith) (by linarith)
  refine ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith⟩

/-- Lower exactness at the opposite end. -/
lemma low_iff_ext (ht : 1 / 2 < theta χ q) {P₁ P₂ : Set Amb} (hP₁ : IsClosed P₁) (hP₂ : IsClosed P₂)
    {u : Amb} (huG : u ∈ hG.L.G) (hu : theta χ u = 1 / 2)
    (hm₁ : hm hG χ P₁ (Icc 0 (theta χ q - 1 / 2)) = (theta χ q - 1 / 2) / 2)
    (hm₂ : hm hG χ P₂ (Icc 0 (theta χ q - 1 / 2)) = (theta χ q - 1 / 2) / 2)
    (hn₂ : (hG.L.μ : Measure Amb) (P₂ \ gint hG.L.G P₂) = 0)
    (hav : ∀ x ∈ P₁, q - (x + u) ∉ gint hG.L.G P₂) :
    ∀ p ∈ hG.L.G, theta χ p ∈ Ioo 0 (theta χ q - 1 / 2) →
      (p ∈ P₁ ↔ q - (p + u) ∉ gint hG.L.G P₂) := by
  have hqu := D.θqu_ext ht hu
  have hav' : ∀ x ∈ P₁, q - u - x ∉ gint hG.L.G P₂ := fun x hx => by
    rw [show q - u - x = q - (x + u) by abel]; exact hav x hx
  intro p hp hpθ
  refine ⟨fun h => hav p h, fun h => ?_⟩
  refine exact_fill hG D.surj hP₁ hP₂ (hG.L.G.sub_mem D.qG huG) (a := 0) (b := theta χ q - 1 / 2)
    le_rfl (lt_trans hpθ.1 hpθ.2) (by rw [hqu]) hav' ?_ p hp hpθ
    (by rw [show q - u - p = q - (p + u) by abel]; exact h)
  rw [hqu, sub_self, sub_zero, hm_gint hG hP₂.measurableSet hn₂, hm₁, hm₂]; ring

/-- Upper exactness. -/
lemma up_iff_ext (ht : 1 / 2 < theta χ q) {P₁ P₂ : Set Amb} (hP₁ : IsClosed P₁) (hP₂ : IsClosed P₂)
    (hm₁ : hm hG χ P₁ (Icc (theta χ q - 1 / 2) (1 / 2)) = (1 - theta χ q) / 2)
    (hm₂ : hm hG χ P₂ (Icc (theta χ q - 1 / 2) (1 / 2)) = (1 - theta χ q) / 2)
    (hn₂ : (hG.L.μ : Measure Amb) (P₂ \ gint hG.L.G P₂) = 0)
    (hav : ∀ x ∈ P₁, q - x ∉ gint hG.L.G P₂) :
    ∀ p ∈ hG.L.G, theta χ p ∈ Ioo (theta χ q - 1 / 2) (1 / 2) → (p ∈ P₁ ↔ q - p ∉ gint hG.L.G P₂) := by
  intro p hp hpθ
  refine ⟨fun h => hav p h, fun h => ?_⟩
  refine exact_fill hG D.surj hP₁ hP₂ D.qG (a := theta χ q - 1 / 2) (b := 1 / 2) (by linarith)
    (lt_trans hpθ.1 hpθ.2) ht.le hav ?_ p hp hpθ h
  rw [show theta χ q - 1 / 2 = theta χ q - 1 / 2 by ring,
    show theta χ q - (theta χ q - 1 / 2) = 1 / 2 by ring, hm_gint hG hP₂.measurableSet hn₂, hm₁, hm₂]
  ring

/-- **Lower motion** (down, by entries of `Y` near `uY`). -/
lemma motion_low_ext (ht : 1 / 2 < theta χ q) {x y : Amb} (hx : x ∈ X) (hy : y ∈ Y)
    (hθ : theta χ (x + y - uY) ∈ Ioo 0 (theta χ q - 1 / 2)) : x + y - uY ∈ X := by
  obtain ⟨mX, -, mZ, -⟩ := D.masses_ext ht
  have huY := D.YG D.uYY
  refine (D.low_iff_ext ht D.Xcl D.Zcl huY D.uYθ mX mZ D.Znull
    (fun x hx => D.TXY x (D.XK hx) uY D.uYY) (x + y - uY)
    (hG.L.G.sub_mem (hG.L.G.add_mem (D.XG hx) (D.YG hy)) huY) hθ).2 ?_
  rw [show q - (x + y - uY + uY) = q - (x + y) by abel]
  exact D.TXY x (D.XK hx) y hy

/-- **Upper motion** (up, by entries of `Y` near `0`). -/
lemma motion_up_ext (ht : 1 / 2 < theta χ q) {x y : Amb} (hx : x ∈ X) (hy : y ∈ Y)
    (hθ : theta χ (x + y) ∈ Ioo (theta χ q - 1 / 2) (1 / 2)) : x + y ∈ X := by
  obtain ⟨-, -, -, mX, -, mZ⟩ := D.masses_ext ht
  exact (D.up_iff_ext ht D.Xcl D.Zcl mX mZ D.Znull
    (fun x hx => by simpa using D.TXY x (D.XK hx) 0 D.Y0) (x + y)
    (hG.L.G.add_mem (D.XG hx) (D.YG hy)) hθ).2 (D.TXY x (D.XK hx) y hy)

end T3Data

end BridgePlan.Windows
