import P.Bridge.Windows.Semicircles

/-!
# "Three tight sides" (w5 Step C4, at least two tight sides with `c = 1/2`): Step 2, interior case

`T3Data`: three translated tight cores over `[0,1/2]` (points `0` and `u` over the ends), their
translated traces, the forbidden point `q` (`t = θ q`), and the six avoidance relations. In the
interior case `t ≤ 1/2`... here `t < 1/2`: all six comparisons (lower: `ρ = q`, upper: `ρ = q - u`)
are exact, every lower part has mass `t/2` and every upper part `(1/2 - t)/2` (`masses_int`), and the
three lower parts coincide over `(0,t)`, as do the three upper parts over `(t,1/2)`
(`lower_eq`, `upper_eq`): w5 "the three lower parts coincide in `(0,t)*`".
-/

open Set MeasureTheory Topology Filter
open scoped Pointwise

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace BridgePlan.Windows

local notation "𝕋" => UnitAddCircle

variable {F : FailSeq} {hG : GoodLimit F} {χ : ContinuousAddMonoidHom Amb 𝕋}

/-- Three translated tight cores. -/
structure T3Data (hG : GoodLimit F) (χ : ContinuousAddMonoidHom Amb 𝕋) (X Y Z KX KY KZ : Set Amb)
    (uX uY uZ q : Amb) : Prop where
  surj : ∀ y : 𝕋, ∃ g ∈ hG.L.G, χ g = y
  XG : X ⊆ hG.L.G
  YG : Y ⊆ hG.L.G
  ZG : Z ⊆ hG.L.G
  Xcl : IsClosed X
  Ycl : IsClosed Y
  Zcl : IsClosed Z
  Xreg : X ⊆ closure (gint hG.L.G X)
  Yreg : Y ⊆ closure (gint hG.L.G Y)
  Zreg : Z ⊆ closure (gint hG.L.G Z)
  Xnull : (hG.L.μ : Measure Amb) (X \ gint hG.L.G X) = 0
  Ynull : (hG.L.μ : Measure Amb) (Y \ gint hG.L.G Y) = 0
  Znull : (hG.L.μ : Measure Amb) (Z \ gint hG.L.G Z) = 0
  Xmass : Measure.real (hG.L.μ : Measure Amb) X = 1 / 4
  Ymass : Measure.real (hG.L.μ : Measure Amb) Y = 1 / 4
  Zmass : Measure.real (hG.L.μ : Measure Amb) Z = 1 / 4
  XK : X ⊆ KX
  YK : Y ⊆ KY
  ZK : Z ⊆ KZ
  Xband : ∀ x ∈ X, theta χ x ∈ Icc 0 (1 / 2)
  Yband : ∀ x ∈ Y, theta χ x ∈ Icc 0 (1 / 2)
  Zband : ∀ x ∈ Z, theta χ x ∈ Icc 0 (1 / 2)
  X0 : (0 : Amb) ∈ X
  Y0 : (0 : Amb) ∈ Y
  Z0 : (0 : Amb) ∈ Z
  uXX : uX ∈ X
  uXθ : theta χ uX = 1 / 2
  uYY : uY ∈ Y
  uYθ : theta χ uY = 1 / 2
  uZZ : uZ ∈ Z
  uZθ : theta χ uZ = 1 / 2
  qG : q ∈ hG.L.G
  TXY : ∀ a ∈ KX, ∀ b ∈ Y, q - (a + b) ∉ gint hG.L.G Z
  TYX : ∀ a ∈ KY, ∀ b ∈ X, q - (a + b) ∉ gint hG.L.G Z
  TXZ : ∀ a ∈ KX, ∀ b ∈ Z, q - (a + b) ∉ gint hG.L.G Y
  TZX : ∀ a ∈ KZ, ∀ b ∈ X, q - (a + b) ∉ gint hG.L.G Y
  TYZ : ∀ a ∈ KY, ∀ b ∈ Z, q - (a + b) ∉ gint hG.L.G X
  TZY : ∀ a ∈ KZ, ∀ b ∈ Y, q - (a + b) ∉ gint hG.L.G X

namespace T3Data

variable {X Y Z KX KY KZ : Set Amb} {uX uY uZ q : Amb}
  (D : T3Data hG χ X Y Z KX KY KZ uX uY uZ q)
include D

/-- The masses of a tight set over `[0,t]` and `[t,1/2]`. -/
lemma split_mass {P : Set Amb} (hPcl : IsClosed P) (hPm : Measure.real (hG.L.μ : Measure Amb) P = 1 / 4)
    (hPb : ∀ x ∈ P, theta χ x ∈ Icc 0 (1 / 2)) {t : ℝ} (ht0 : 0 ≤ t) (ht : t ≤ 1 / 2) :
    hm hG χ P (Icc 0 t) + hm hG χ P (Icc t (1 / 2)) = 1 / 4 := by
  have htot : hm hG χ P (Icc 0 (1 / 2)) = 1 / 4 := by
    unfold hm; rw [inter_eq_right.2 (fun x hx => hPb x hx), hPm]
  rw [← htot, hm_Icc_split hG D.surj P hPcl.measurableSet ht0 ht]

/-- A comparison inequality at the lower end (`ρ = q`). -/
lemma low_le {P₁ P₂ : Set Amb} (hP₁ : IsClosed P₁) (hav : ∀ x ∈ P₁, q - x ∉ gint hG.L.G P₂) :
    hm hG χ P₁ (Icc 0 (theta χ q)) + hm hG χ (gint hG.L.G P₂) (Icc 0 (theta χ q)) ≤ theta χ q := by
  have := exact_le hG D.surj hP₁.measurableSet D.qG (P₂ := P₂) (a := 0) (b := theta χ q) le_rfl
    (theta_nonneg χ q) le_rfl hav
  simp only [sub_self, sub_zero] at this; exact this

/-- Phase of `q - u` in the interior case. -/
lemma θqu (ht : theta χ q < 1 / 2) {u : Amb} (hu : theta χ u = 1 / 2) :
    theta χ (q - u) = theta χ q + 1 / 2 := by
  rcases theta_sub' (χ := χ) q u with ⟨h, e⟩ | ⟨h, e⟩
  · rw [hu] at h; linarith
  · rw [e, hu]; ring

/-- A comparison inequality at the upper end (`ρ = q - u`). -/
lemma up_le (ht : theta χ q < 1 / 2) {P₁ P₂ : Set Amb} (hP₁ : IsClosed P₁) {u : Amb}
    (huG : u ∈ hG.L.G) (hu : theta χ u = 1 / 2)
    (hav : ∀ x ∈ P₁, q - (x + u) ∉ gint hG.L.G P₂) :
    hm hG χ P₁ (Icc (theta χ q) (1 / 2)) + hm hG χ (gint hG.L.G P₂) (Icc (theta χ q) (1 / 2)) ≤
      1 / 2 - theta χ q := by
  have hqu := D.θqu ht hu
  have := exact_le hG D.surj hP₁.measurableSet (hG.L.G.sub_mem D.qG huG) (P₂ := P₂)
    (a := theta χ q) (b := 1 / 2) (theta_nonneg χ q) ht.le (by rw [hqu]; linarith [theta_nonneg χ q])
    (fun x hx => by rw [sub_sub, add_comm u x]; exact hav x hx)
  rwa [hqu, show theta χ q + 1 / 2 - 1 / 2 = theta χ q by ring,
    show theta χ q + 1 / 2 - theta χ q = 1 / 2 by ring] at this

/-- **Interior case: all comparisons exact, masses `t/2` and `(1/2 - t)/2`.** -/
theorem masses_int (ht : theta χ q < 1 / 2) :
    hm hG χ X (Icc 0 (theta χ q)) = theta χ q / 2 ∧ hm hG χ Y (Icc 0 (theta χ q)) = theta χ q / 2 ∧
    hm hG χ Z (Icc 0 (theta χ q)) = theta χ q / 2 ∧
    hm hG χ X (Icc (theta χ q) (1 / 2)) = (1 / 2 - theta χ q) / 2 ∧
    hm hG χ Y (Icc (theta χ q) (1 / 2)) = (1 / 2 - theta χ q) / 2 ∧
    hm hG χ Z (Icc (theta χ q) (1 / 2)) = (1 / 2 - theta χ q) / 2 := by
  set t := theta χ q
  have ht0 := theta_nonneg χ q
  have gX := fun E => hm_gint hG (χ := χ) D.Xcl.measurableSet D.Xnull E
  have gY := fun E => hm_gint hG (χ := χ) D.Ycl.measurableSet D.Ynull E
  have gZ := fun E => hm_gint hG (χ := χ) D.Zcl.measurableSet D.Znull E
  have lXY := D.low_le D.Xcl (P₂ := Y) (fun x hx => by simpa using D.TXZ x (D.XK hx) 0 D.Z0)
  have lXZ := D.low_le D.Xcl (P₂ := Z) (fun x hx => by simpa using D.TXY x (D.XK hx) 0 D.Y0)
  have lYZ := D.low_le D.Ycl (P₂ := Z) (fun x hx => by simpa using D.TYX x (D.YK hx) 0 D.X0)
  have uXY := D.up_le ht D.Xcl (P₂ := Y) (D.ZG D.uZZ) D.uZθ (fun x hx => D.TXZ x (D.XK hx) uZ D.uZZ)
  have uXZ := D.up_le ht D.Xcl (P₂ := Z) (D.YG D.uYY) D.uYθ (fun x hx => D.TXY x (D.XK hx) uY D.uYY)
  have uYZ := D.up_le ht D.Ycl (P₂ := Z) (D.XG D.uXX) D.uXθ (fun x hx => D.TYX x (D.YK hx) uX D.uXX)
  rw [gY] at lXY uXY
  rw [gZ] at lXZ uXZ lYZ uYZ
  have sX := D.split_mass D.Xcl D.Xmass D.Xband ht0 ht.le
  have sY := D.split_mass D.Ycl D.Ymass D.Yband ht0 ht.le
  have sZ := D.split_mass D.Zcl D.Zmass D.Zband ht0 ht.le
  refine ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith⟩

/-- Lower exactness: over `(0,t)`, `P₁` is the complement of `q - int P₂`. -/
lemma low_iff (ht : theta χ q < 1 / 2) {P₁ P₂ : Set Amb} (hP₁ : IsClosed P₁) (hP₂ : IsClosed P₂)
    (hm₁ : hm hG χ P₁ (Icc 0 (theta χ q)) = theta χ q / 2)
    (hm₂ : hm hG χ P₂ (Icc 0 (theta χ q)) = theta χ q / 2)
    (hn₂ : (hG.L.μ : Measure Amb) (P₂ \ gint hG.L.G P₂) = 0)
    (hav : ∀ x ∈ P₁, q - x ∉ gint hG.L.G P₂) :
    ∀ p ∈ hG.L.G, theta χ p ∈ Ioo 0 (theta χ q) → (p ∈ P₁ ↔ q - p ∉ gint hG.L.G P₂) := by
  intro p hp hpθ
  refine ⟨fun h => hav p h, fun h => ?_⟩
  refine exact_fill hG D.surj hP₁ hP₂ D.qG (a := 0) (b := theta χ q) le_rfl
    (lt_trans hpθ.1 hpθ.2) le_rfl hav ?_ p hp hpθ h
  rw [sub_self, sub_zero, hm_gint hG hP₂.measurableSet hn₂, hm₁, hm₂]; ring

/-- **The three lower parts coincide over `(0,t)`.** -/
theorem lower_eq (ht : theta χ q < 1 / 2) :
    ∀ p ∈ hG.L.G, theta χ p ∈ Ioo 0 (theta χ q) → (p ∈ X ↔ p ∈ Y) ∧ (p ∈ Y ↔ p ∈ Z) := by
  obtain ⟨mX, mY, mZ, -, -, -⟩ := D.masses_int ht
  intro p hp hpθ
  have hXZ := D.low_iff ht D.Xcl D.Zcl mX mZ D.Znull
    (fun x hx => by simpa using D.TXY x (D.XK hx) 0 D.Y0) p hp hpθ
  have hYZ := D.low_iff ht D.Ycl D.Zcl mY mZ D.Znull
    (fun x hx => by simpa using D.TYX x (D.YK hx) 0 D.X0) p hp hpθ
  have hYX := D.low_iff ht D.Ycl D.Xcl mY mX D.Xnull
    (fun x hx => by simpa using D.TYZ x (D.YK hx) 0 D.Z0) p hp hpθ
  have hZX := D.low_iff ht D.Zcl D.Xcl mZ mX D.Xnull
    (fun x hx => by simpa using D.TZY x (D.ZK hx) 0 D.Y0) p hp hpθ
  exact ⟨hXZ.trans hYZ.symm, hYX.trans hZX.symm⟩

/-- Upper exactness, in inward coordinates. -/
lemma up_iff (ht : theta χ q < 1 / 2) {P₁ P₂ : Set Amb} (hP₁ : IsClosed P₁) (hP₂ : IsClosed P₂)
    {u : Amb} (huG : u ∈ hG.L.G) (hu : theta χ u = 1 / 2)
    (hm₁ : hm hG χ P₁ (Icc (theta χ q) (1 / 2)) = (1 / 2 - theta χ q) / 2)
    (hm₂ : hm hG χ P₂ (Icc (theta χ q) (1 / 2)) = (1 / 2 - theta χ q) / 2)
    (hn₂ : (hG.L.μ : Measure Amb) (P₂ \ gint hG.L.G P₂) = 0)
    (hav : ∀ x ∈ P₁, q - (x + u) ∉ gint hG.L.G P₂) :
    ∀ p ∈ hG.L.G, theta χ p ∈ Ioo (theta χ q) (1 / 2) → (p ∈ P₁ ↔ q - u - p ∉ gint hG.L.G P₂) := by
  have hqu := D.θqu ht hu
  have hav' : ∀ x ∈ P₁, q - u - x ∉ gint hG.L.G P₂ := fun x hx => by
    rw [sub_sub, add_comm u x]; exact hav x hx
  intro p hp hpθ
  refine ⟨fun h => hav' p h, fun h => ?_⟩
  refine exact_fill hG D.surj hP₁ hP₂ (hG.L.G.sub_mem D.qG huG) (a := theta χ q) (b := 1 / 2)
    (theta_nonneg χ q) ht (by rw [hqu]; linarith [theta_nonneg χ q]) hav' ?_ p hp hpθ h
  rw [hqu, show theta χ q + 1 / 2 - 1 / 2 = theta χ q by ring,
    show theta χ q + 1 / 2 - theta χ q = 1 / 2 by ring, hm_gint hG hP₂.measurableSet hn₂, hm₁, hm₂]
  ring

/-- **The three upper parts coincide in inward coordinates** (`p` of inward phase in `(0, 1/2 - t)`). -/
theorem upper_eq (ht : theta χ q < 1 / 2) :
    ∀ p ∈ hG.L.G, theta χ p ∈ Ioo 0 (1 / 2 - theta χ q) →
      (uX - p ∈ X ↔ uY - p ∈ Y) ∧ (uY - p ∈ Y ↔ uZ - p ∈ Z) := by
  obtain ⟨-, -, -, mX, mY, mZ⟩ := D.masses_int ht
  intro p hp hpθ
  have hph : ∀ {u : Amb}, theta χ u = 1 / 2 → theta χ (u - p) = 1 / 2 - theta χ p := fun hu => by
    rw [theta_sub χ (by rw [hu]; linarith [hpθ.2, theta_nonneg χ q]), hu]
  have hin : ∀ {u : Amb}, theta χ u = 1 / 2 → theta χ (u - p) ∈ Ioo (theta χ q) (1 / 2) := fun hu => by
    rw [hph hu]; exact ⟨by linarith [hpθ.2], by linarith [hpθ.1]⟩
  have gX := D.XG D.uXX
  have gY := D.YG D.uYY
  have gZ := D.ZG D.uZZ
  have hXZ := D.up_iff ht D.Xcl D.Zcl gY D.uYθ mX mZ D.Znull (fun x hx => D.TXY x (D.XK hx) uY D.uYY)
    (uX - p) (hG.L.G.sub_mem gX hp) (hin D.uXθ)
  have hYZ := D.up_iff ht D.Ycl D.Zcl gX D.uXθ mY mZ D.Znull (fun x hx => D.TYX x (D.YK hx) uX D.uXX)
    (uY - p) (hG.L.G.sub_mem gY hp) (hin D.uYθ)
  have hYX := D.up_iff ht D.Ycl D.Xcl gZ D.uZθ mY mX D.Xnull (fun x hx => D.TYZ x (D.YK hx) uZ D.uZZ)
    (uY - p) (hG.L.G.sub_mem gY hp) (hin D.uYθ)
  have hZX := D.up_iff ht D.Zcl D.Xcl gY D.uYθ mZ mX D.Xnull (fun x hx => D.TZY x (D.ZK hx) uY D.uYY)
    (uZ - p) (hG.L.G.sub_mem gZ hp) (hin D.uZθ)
  have e1 : q - uY - (uX - p) = q - uX - (uY - p) := by abel
  have e2 : q - uZ - (uY - p) = q - uY - (uZ - p) := by abel
  rw [e1] at hXZ
  rw [e2] at hYX
  exact ⟨hXZ.trans hYZ.symm, hYX.trans hZX.symm⟩

end T3Data

end BridgePlan.Windows
