import P.Bridge.Windows.ThreeTight24

/-!
# Three tight cores, case B: the assembly (w5 Step 9)

`caseB1`: one strictly end-dense part makes everything full, and then windows or a remote point.
`extStmt2_of`: case B (`ExtStmt2`) from `RemoteStmtB1` and `ConstExtStmt` (all six profiles constant,
w5 Step 9 "otherwise ... Step 8 applies", then the common shape).
-/

open Set MeasureTheory Topology Filter
open scoped Pointwise ENNReal

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace BridgePlan.Windows

local notation "𝕋" => UnitAddCircle

variable {F : FailSeq} {hG : GoodLimit F} {χ : ContinuousAddMonoidHom Amb 𝕋}

attribute [local instance] compact_kerIn

/-- **Remaining case B1: remote points** (4.7 grid part for the `χ`-band shape). -/
def RemoteStmtB1 (F : FailSeq) : Prop :=
  ∀ (hG : GoodLimit F), hG.α = 1 / 4 → ∀ (χ : ContinuousAddMonoidHom Amb 𝕋) (X Y Z KX KY KZ : Set Amb)
    (uX uY uZ q : Amb) (D : T3Data hG χ X Y Z KX KY KZ uX uY uZ q), Link D → 1 / 2 < theta χ q →
    (theta χ q - 1 / 2 < 1 / 6 ∨ 1 / 3 < theta χ q - 1 / 2) →
    (∀ P ∈ ({X, Y, Z} : Set (Set Amb)), ∀ x ∈ hG.L.G,
      theta χ x ∈ Ioo 0 ((theta χ q - 1 / 2) / 2) ∪ Ioo (1 / 4 + (theta χ q - 1 / 2) / 2) (1 / 2) →
        x ∈ P) →
    (∃ κ, (κ ∈ KX ∨ κ ∈ KY ∨ κ ∈ KZ) ∧ theta χ (q - κ) = 0) → False

/-- **Remaining case B2: all six exterior profiles constant** (w5 Steps 8–9, then the common shape). -/
def ConstExtStmt (F : FailSeq) : Prop :=
  ∀ (hG : GoodLimit F), hG.α = 1 / 4 → ∀ (χ : ContinuousAddMonoidHom Amb 𝕋) (X Y Z KX KY KZ : Set Amb)
    (uX uY uZ q : Amb) (D : T3Data hG χ X Y Z KX KY KZ uX uY uZ q), Link D → 1 / 2 < theta χ q →
    CL (hG := hG) (χ := χ) q X → CL (hG := hG) (χ := χ) q Y → CL (hG := hG) (χ := χ) q Z →
    CU (hG := hG) (χ := χ) q X → CU (hG := hG) (χ := χ) q Y → CU (hG := hG) (χ := χ) q Z → False

namespace T3Data

variable {X Y Z KX KY KZ : Set Amb} {uX uY uZ q : Amb}
  (D : T3Data hG χ X Y Z KX KY KZ uX uY uZ q)
include D

/-- **Case B1.** -/
theorem caseB1 (hHT : ¬ HalfTurn F) (hRem : RemoteStmtB1 F) (hα : hG.α = 1 / 4) (hL : Link D)
    (ht : 1 / 2 < theta χ q)
    (hsome : SL (hG := hG) (χ := χ) q X ∨ SL (hG := hG) (χ := χ) q Y ∨ SL (hG := hG) (χ := χ) q Z ∨
      SU (hG := hG) (χ := χ) q X ∨ SU (hG := hG) (χ := χ) q Y ∨ SU (hG := hG) (χ := χ) q Z) :
    False := by
  have ht1 := theta_lt_one χ q
  set s := theta χ q - 1 / 2 with hs
  obtain ⟨mXl, mYl, mZl, mXu, mYu, mZu⟩ := D.masses_ext ht
  have huX := D.XG D.uXX
  have huY := D.YG D.uYY
  have huZ := D.ZG D.uZZ
  -- the propagation steps
  have fU_YX := fun hb => D.fullU_of_big ht D.Ycl D.Zcl D.YG D.YK D.X0 D.Znull D.TYX mYu mZu hb
  have fU_ZX := fun hb => D.fullU_of_big ht D.Zcl D.Ycl D.ZG D.ZK D.X0 D.Ynull D.TZX mZu mYu hb
  have fU_XY := fun hb => D.fullU_of_big ht D.Xcl D.Zcl D.XG D.XK D.Y0 D.Znull D.TXY mXu mZu hb
  have fU_ZY := fun hb => D.fullU_of_big ht D.Zcl D.Xcl D.ZG D.ZK D.Y0 D.Xnull D.TZY mZu mXu hb
  have fU_XZ := fun hb => D.fullU_of_big ht D.Xcl D.Ycl D.XG D.XK D.Z0 D.Ynull D.TXZ mXu mYu hb
  have fU_YZ := fun hb => D.fullU_of_big ht D.Ycl D.Xcl D.YG D.YK D.Z0 D.Xnull D.TYZ mYu mXu hb
  have fL_YX := fun hb =>
    D.fullL_of_big ht D.Ycl D.Zcl D.YG D.YK D.uXX huX D.uXθ D.Znull D.TYX mYl mZl hb
  have fL_ZX := fun hb =>
    D.fullL_of_big ht D.Zcl D.Ycl D.ZG D.ZK D.uXX huX D.uXθ D.Ynull D.TZX mZl mYl hb
  have fL_XY := fun hb =>
    D.fullL_of_big ht D.Xcl D.Zcl D.XG D.XK D.uYY huY D.uYθ D.Znull D.TXY mXl mZl hb
  have fL_ZY := fun hb =>
    D.fullL_of_big ht D.Zcl D.Xcl D.ZG D.ZK D.uYY huY D.uYθ D.Xnull D.TZY mZl mXl hb
  have fL_XZ := fun hb =>
    D.fullL_of_big ht D.Xcl D.Ycl D.XG D.XK D.uZZ huZ D.uZθ D.Ynull D.TXZ mXl mYl hb
  have fL_YZ := fun hb =>
    D.fullL_of_big ht D.Ycl D.Xcl D.YG D.YK D.uZZ huZ D.uZθ D.Xnull D.TYZ mYl mXl hb
  have bU_X := fun hf => D.bigU_of_full ht D.Xcl D.Zcl D.XG D.YG D.XK D.Y0 D.Yreg D.Yband D.Znull
    D.TXY mXu mZu huX D.uXθ hf
  have bU_Y := fun hf => D.bigU_of_full ht D.Ycl D.Zcl D.YG D.XG D.YK D.X0 D.Xreg D.Xband D.Znull
    D.TYX mYu mZu huY D.uYθ hf
  have bU_Z := fun hf => D.bigU_of_full ht D.Zcl D.Ycl D.ZG D.XG D.ZK D.X0 D.Xreg D.Xband D.Ynull
    D.TZX mZu mYu huZ D.uZθ hf
  have bL_X := fun hf => D.bigL_of_full ht D.Xcl D.Zcl D.XG D.YG D.XK D.Yreg D.Yband D.Znull D.TXY
    D.uYY D.uYθ mXl mZl hf
  have bL_Y := fun hf => D.bigL_of_full ht D.Ycl D.Zcl D.YG D.XG D.YK D.Xreg D.Xband D.Znull D.TYX
    D.uXX D.uXθ mYl mZl hf
  have bL_Z := fun hf => D.bigL_of_full ht D.Zcl D.Ycl D.ZG D.XG D.ZK D.Xreg D.Xband D.Ynull D.TZX
    D.uXX D.uXθ mZl mYl hf
  -- strict ⇒ big
  have sL_X := fun hs' => D.bigL_of_strict ht D.Xcl D.Zcl D.XG D.YG D.XK D.Yreg D.Yband D.Znull D.TXY
    D.uYY D.uYθ mXl mZl hs'
  have sL_Y := fun hs' => D.bigL_of_strict ht D.Ycl D.Zcl D.YG D.XG D.YK D.Xreg D.Xband D.Znull D.TYX
    D.uXX D.uXθ mYl mZl hs'
  have sL_Z := fun hs' => D.bigL_of_strict ht D.Zcl D.Ycl D.ZG D.XG D.ZK D.Xreg D.Xband D.Ynull D.TZX
    D.uXX D.uXθ mZl mYl hs'
  have sU_X := fun hs' => D.bigU_of_strict ht D.Xcl D.Zcl D.XG D.YG D.XK D.Y0 D.Yreg D.Yband D.Znull
    D.TXY mXu mZu huX D.uXθ hs'
  have sU_Y := fun hs' => D.bigU_of_strict ht D.Ycl D.Zcl D.YG D.XG D.YK D.X0 D.Xreg D.Xband D.Znull
    D.TYX mYu mZu huY D.uYθ hs'
  have sU_Z := fun hs' => D.bigU_of_strict ht D.Zcl D.Ycl D.ZG D.XG D.ZK D.X0 D.Xreg D.Xband D.Ynull
    D.TZX mZu mYu huZ D.uZθ hs'
  -- all six full
  obtain ⟨FLX, FLY, FLZ, FUX, FUY, FUZ⟩ : FullL (hG := hG) (χ := χ) q X ∧ FullL (hG := hG) (χ := χ) q Y ∧
      FullL (hG := hG) (χ := χ) q Z ∧ FullU (hG := hG) (χ := χ) q X ∧
      FullU (hG := hG) (χ := χ) q Y ∧ FullU (hG := hG) (χ := χ) q Z := by
    have fromBL : (ENNReal.ofReal (1 / 2) < haarH (kerIn hG.L.G χ) (fibre (kerIn hG.L.G χ) 0 X)) ∧
        (ENNReal.ofReal (1 / 2) < haarH (kerIn hG.L.G χ) (fibre (kerIn hG.L.G χ) 0 Y)) ∧
        (ENNReal.ofReal (1 / 2) < haarH (kerIn hG.L.G χ) (fibre (kerIn hG.L.G χ) 0 Z)) → (FullU (hG := hG) (χ := χ) q X ∧ FullU (hG := hG) (χ := χ) q Y ∧ FullU (hG := hG) (χ := χ) q Z) :=
      fun ⟨a, b, c⟩ => ⟨fU_XY b, fU_YX a, fU_ZX a⟩
    have fromBU : (ENNReal.ofReal (1 / 2) < haarH (kerIn hG.L.G χ) (fibre (kerIn hG.L.G χ) uX X)) ∧
        (ENNReal.ofReal (1 / 2) < haarH (kerIn hG.L.G χ) (fibre (kerIn hG.L.G χ) uY Y)) ∧
        (ENNReal.ofReal (1 / 2) < haarH (kerIn hG.L.G χ) (fibre (kerIn hG.L.G χ) uZ Z)) → (FullL (hG := hG) (χ := χ) q X ∧ FullL (hG := hG) (χ := χ) q Y ∧ FullL (hG := hG) (χ := χ) q Z) :=
      fun ⟨a, b, c⟩ => ⟨fL_XY b, fL_YX a, fL_ZX a⟩
    -- from all FullL: all BigL, all FullU
    have finish : (FullL (hG := hG) (χ := χ) q X ∧ FullL (hG := hG) (χ := χ) q Y ∧ FullL (hG := hG) (χ := χ) q Z) → FullL (hG := hG) (χ := χ) q X ∧ FullL (hG := hG) (χ := χ) q Y ∧
        FullL (hG := hG) (χ := χ) q Z ∧ (FullU (hG := hG) (χ := χ) q X ∧ FullU (hG := hG) (χ := χ) q Y ∧ FullU (hG := hG) (χ := χ) q Z) := fun ⟨a, b, c⟩ =>
      ⟨a, b, c, fromBL ⟨bL_X a, bL_Y b, bL_Z c⟩⟩
    have finishU : (FullU (hG := hG) (χ := χ) q X ∧ FullU (hG := hG) (χ := χ) q Y ∧ FullU (hG := hG) (χ := χ) q Z) → FullL (hG := hG) (χ := χ) q X ∧ FullL (hG := hG) (χ := χ) q Y ∧
        FullL (hG := hG) (χ := χ) q Z ∧ (FullU (hG := hG) (χ := χ) q X ∧ FullU (hG := hG) (χ := χ) q Y ∧ FullU (hG := hG) (χ := χ) q Z) := fun ⟨a, b, c⟩ =>
      finish (fromBU ⟨bU_X a, bU_Y b, bU_Z c⟩)
    rcases hsome with h | h | h | h | h | h
    · have := sL_X h
      obtain ⟨a, b, c, d, e, f⟩ := finish ⟨fL_XY (bU_Y (fU_YX this)), fL_YZ (bU_Z (fU_ZX this)),
        fL_ZY (bU_Y (fU_YX this))⟩
      exact ⟨a, b, c, d, e, f⟩
    · have := sL_Y h
      obtain ⟨a, b, c, d, e, f⟩ := finish ⟨fL_XZ (bU_Z (fU_ZY this)), fL_YX (bU_X (fU_XY this)),
        fL_ZX (bU_X (fU_XY this))⟩
      exact ⟨a, b, c, d, e, f⟩
    · have := sL_Z h
      obtain ⟨a, b, c, d, e, f⟩ := finish ⟨fL_XY (bU_Y (fU_YZ this)), fL_YX (bU_X (fU_XZ this)),
        fL_ZX (bU_X (fU_XZ this))⟩
      exact ⟨a, b, c, d, e, f⟩
    · have := sU_X h
      obtain ⟨a, b, c, d, e, f⟩ := finishU ⟨fU_XY (bL_Y (fL_YX this)), fU_YZ (bL_Z (fL_ZX this)),
        fU_ZY (bL_Y (fL_YX this))⟩
      exact ⟨a, b, c, d, e, f⟩
    · have := sU_Y h
      obtain ⟨a, b, c, d, e, f⟩ := finishU ⟨fU_XZ (bL_Z (fL_ZY this)), fU_YX (bL_X (fL_XY this)),
        fU_ZX (bL_X (fL_XY this))⟩
      exact ⟨a, b, c, d, e, f⟩
    · have := sU_Z h
      obtain ⟨a, b, c, d, e, f⟩ := finishU ⟨fU_XY (bL_Y (fL_YZ this)), fU_YX (bL_X (fL_XZ this)),
        fU_ZX (bL_X (fL_XZ this))⟩
      exact ⟨a, b, c, d, e, f⟩
  -- the bands
  have hs0 : 0 < s := by rw [hs]; linarith
  have hs1 : s < 1 / 2 := by rw [hs]; linarith
  have bXl := D.band_low_of_full ht D.Xcl D.Zcl D.XG D.YG D.XK D.Yreg D.Yband D.Znull D.TXY D.uYY
    D.uYθ mXl mZl FLX
  have bYl := D.band_low_of_full ht D.Ycl D.Zcl D.YG D.XG D.YK D.Xreg D.Xband D.Znull D.TYX D.uXX
    D.uXθ mYl mZl FLY
  have bZl := D.band_low_of_full ht D.Zcl D.Ycl D.ZG D.XG D.ZK D.Xreg D.Xband D.Ynull D.TZX D.uXX
    D.uXθ mZl mYl FLZ
  have bXu := D.band_up_of_full ht D.Xcl D.Zcl D.XG D.YG D.XK D.Y0 D.Yreg D.Yband D.Znull D.TXY
    mXu mZu FUX
  have bYu := D.band_up_of_full ht D.Ycl D.Zcl D.YG D.XG D.YK D.X0 D.Xreg D.Xband D.Znull D.TYX
    mYu mZu FUY
  have bZu := D.band_up_of_full ht D.Zcl D.Ycl D.ZG D.XG D.ZK D.X0 D.Xreg D.Xband D.Ynull D.TZX
    mZu mYu FUZ
  have hB : ∀ {P : Set Amb}, (∀ x ∈ hG.L.G, theta χ x ∈ Ioo 0 (s / 2) → x ∈ P) →
      (∀ x ∈ hG.L.G, theta χ x ∈ Ioo (1 / 4 + s / 2) (1 / 2) → x ∈ P) →
      ∀ x ∈ hG.L.G, theta χ x ∈ Ioo 0 (s / 2) ∪ Ioo (1 / 4 + s / 2) (1 / 2) → x ∈ P :=
    fun h1 h2 x hx hθ => hθ.elim (h1 x hx) (h2 x hx)
  have BX := hB bXl bXu
  have BY := hB bYl bYu
  have BZ := hB bZl bZu
  obtain ⟨hKXG, hKYG, hKZG⟩ := hL.K_sub hα
  have hz : ∀ {K : Set Amb}, K ⊆ hG.L.G → ∀ κ ∈ K, q - κ ∈ hG.L.G := fun hK κ hκ =>
    hG.L.G.sub_mem D.qG (hK hκ)
  have JX : ∀ κ ∈ KX, theta χ (q - κ) = 0 ∨ theta χ (q - κ) ∈ Icc s (1 / 4 + s / 2) ∨
      theta χ (q - κ) ∈ Icc (1 / 2 + s / 2) (1 / 2 + s) := fun κ hκ =>
    lift_B D.surj hs0 hs1 BY BZ (hz hKXG κ hκ)
      (by rintro ⟨y, hy, z, hz', hyz⟩
          apply D.TXY κ hκ y (gint_subset hy)
          have : q - (κ + y) = z := by
            calc q - (κ + y) = (q - κ) - y := by abel
              _ = (y + z) - y := by rw [← show y + z = q - κ from hyz]
              _ = z := by abel
          rw [this]; exact hz')
  have JY : ∀ κ ∈ KY, theta χ (q - κ) = 0 ∨ theta χ (q - κ) ∈ Icc s (1 / 4 + s / 2) ∨
      theta χ (q - κ) ∈ Icc (1 / 2 + s / 2) (1 / 2 + s) := fun κ hκ =>
    lift_B D.surj hs0 hs1 BX BZ (hz hKYG κ hκ)
      (by rintro ⟨x, hx, z, hz', hxz⟩
          apply D.TYX κ hκ x (gint_subset hx)
          have : q - (κ + x) = z := by
            calc q - (κ + x) = (q - κ) - x := by abel
              _ = (x + z) - x := by rw [← show x + z = q - κ from hxz]
              _ = z := by abel
          rw [this]; exact hz')
  have JZ : ∀ κ ∈ KZ, theta χ (q - κ) = 0 ∨ theta χ (q - κ) ∈ Icc s (1 / 4 + s / 2) ∨
      theta χ (q - κ) ∈ Icc (1 / 2 + s / 2) (1 / 2 + s) := fun κ hκ =>
    lift_B D.surj hs0 hs1 BX BY (hz hKZG κ hκ)
      (by rintro ⟨x, hx, y, hy, hxy⟩
          apply D.TZY κ hκ y (gint_subset hy)
          have : q - (κ + y) = x := by
            calc q - (κ + y) = (q - κ) - y := by abel
              _ = (x + y) - y := by rw [← show x + y = q - κ from hxy]
              _ = x := by abel
          rw [this]; exact hx)
  by_cases hmid : 1 / 6 ≤ s ∧ s ≤ 1 / 3
  · -- the character `3χ`
    have hw : ∀ {K : Set Amb}, (∀ κ ∈ K, theta χ (q - κ) = 0 ∨ theta χ (q - κ) ∈ Icc s (1 / 4 + s / 2) ∨
        theta χ (q - κ) ∈ Icc (1 / 2 + s / 2) (1 / 2 + s)) → InWindow (triple χ '' K) (1 / 2) := by
      intro K hK
      refine window_of_lifts' (triple χ) (q := q) (α := 3 * s) fun κ hκ => ?_
      have e : triple χ (q - κ) = ((3 * theta χ (q - κ) : ℝ) : 𝕋) := by
        show 3 • χ (q - κ) = _
        rw [chi_eq_theta χ (q - κ), ← AddCircle.coe_nsmul, nsmul_eq_mul, Nat.cast_ofNat]
      rw [e]
      rcases hK κ hκ with h0 | h1 | h2
      · refine ⟨1, ⟨by linarith [hmid.2], by linarith [hmid.1]⟩, ?_⟩
        rw [h0, mul_zero, AddCircle.coe_zero, show ((1 : ℝ) : 𝕋) = 0 from AddCircle.coe_period (p := (1:ℝ))]
      · exact ⟨3 * theta χ (q - κ), ⟨by linarith [h1.1], by linarith [h1.2, hmid.1]⟩, rfl⟩
      · refine ⟨3 * theta χ (q - κ) - (1 : ℕ), ⟨by push_cast; linarith [h2.1, hmid.2],
          by push_cast; linarith [h2.2]⟩, ?_⟩
        rw [coe_sub_nat]
    obtain ⟨g₆, hg₆, hχg₆⟩ := D.surj ((1 / 6 : ℝ) : 𝕋)
    have hnt : ∃ g ∈ hG.L.G, triple χ g ≠ 0 := ⟨g₆, hg₆, by
      show 3 • χ g₆ ≠ 0
      rw [hχg₆, ← AddCircle.coe_nsmul, nsmul_eq_mul, Nat.cast_ofNat,
        show (3 : ℝ) * (1 / 6) = 1 / 2 by norm_num]
      exact half_ne_zero⟩
    exact hL.no_windows hHT ⟨triple χ, hnt⟩ ⟨hw JX, hw JY, hw JZ⟩
  · by_cases hrem : ∃ κ, (κ ∈ KX ∨ κ ∈ KY ∨ κ ∈ KZ) ∧ theta χ (q - κ) = 0
    · refine hRem hG hα χ X Y Z KX KY KZ uX uY uZ q D hL ht ?_ ?_ hrem
      · by_contra h; push_neg at h; exact hmid ⟨by linarith [h.1], by linarith [h.2]⟩
      · rintro P (rfl | rfl | rfl)
        · exact BX
        · exact BY
        · exact BZ
    · push_neg at hrem
      have hw : ∀ {K : Set Amb}, (∀ κ ∈ K, theta χ (q - κ) ≠ 0) →
          (∀ κ ∈ K, theta χ (q - κ) = 0 ∨ theta χ (q - κ) ∈ Icc s (1 / 4 + s / 2) ∨
            theta χ (q - κ) ∈ Icc (1 / 2 + s / 2) (1 / 2 + s)) → InWindow (χ '' K) (1 / 2) := by
        intro K hK hJ
        refine window_of_lifts' χ (q := q) (α := s) fun κ hκ => ⟨theta χ (q - κ), ?_,
          chi_eq_theta χ (q - κ)⟩
        rcases hJ κ hκ with h0 | h1 | h2
        · exact absurd h0 (hK κ hκ)
        · exact ⟨h1.1, by linarith [h1.2]⟩
        · exact ⟨by linarith [h2.1], by linarith [h2.2]⟩
      exact hL.no_windows hHT D.char
        ⟨hw (fun κ hκ => hrem κ (Or.inl hκ)) JX, hw (fun κ hκ => hrem κ (Or.inr (Or.inl hκ))) JY,
          hw (fun κ hκ => hrem κ (Or.inr (Or.inr hκ))) JZ⟩

end T3Data

/-- **Case B from the remote statement B1 and the constant case B2.** -/
theorem extStmt2_of (hHT : ¬ HalfTurn F) (hRem : RemoteStmtB1 F) (hCE : ConstExtStmt F) :
    ExtStmt2 F := by
  intro hG hα χ X Y Z KX KY KZ uX uY uZ q D hL ht
  obtain ⟨mXl, mYl, mZl, mXu, mYu, mZu⟩ := D.masses_ext ht
  have dXl := D.dich_low_ext ht D.Xcl D.Zcl D.XG D.YG D.XK D.Yreg D.Yband D.Znull D.TXY D.uYY D.uYθ
    mXl mZl
  have dYl := D.dich_low_ext ht D.Ycl D.Zcl D.YG D.XG D.YK D.Xreg D.Xband D.Znull D.TYX D.uXX D.uXθ
    mYl mZl
  have dZl := D.dich_low_ext ht D.Zcl D.Ycl D.ZG D.XG D.ZK D.Xreg D.Xband D.Ynull D.TZX D.uXX D.uXθ
    mZl mYl
  have dXu := D.dich_up_ext ht D.Xcl D.Zcl D.XG D.YG D.XK D.Y0 D.Yreg D.Yband D.Znull D.TXY mXu mZu
  have dYu := D.dich_up_ext ht D.Ycl D.Zcl D.YG D.XG D.YK D.X0 D.Xreg D.Xband D.Znull D.TYX mYu mZu
  have dZu := D.dich_up_ext ht D.Zcl D.Ycl D.ZG D.XG D.ZK D.X0 D.Xreg D.Xband D.Ynull D.TZX mZu mYu
  rcases dXl with a | a
  swap; · exact D.caseB1 hHT hRem hα hL ht (Or.inl a)
  rcases dYl with b | b
  swap; · exact D.caseB1 hHT hRem hα hL ht (Or.inr (Or.inl b))
  rcases dZl with c | c
  swap; · exact D.caseB1 hHT hRem hα hL ht (Or.inr (Or.inr (Or.inl c)))
  rcases dXu with d | d
  swap; · exact D.caseB1 hHT hRem hα hL ht (Or.inr (Or.inr (Or.inr (Or.inl d))))
  rcases dYu with e | e
  swap; · exact D.caseB1 hHT hRem hα hL ht (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl e)))))
  rcases dZu with f | f
  swap; · exact D.caseB1 hHT hRem hα hL ht (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr f)))))
  exact hCE hG hα χ X Y Z KX KY KZ uX uY uZ q D hL ht a b c d e f

/-- **4.2–4.7 `no_semicircles_at_four` from the three remaining statements.** -/
theorem no_semicircles_at_four_of4 (hHT : ¬ HalfTurn F) (hPD : PairDiam F) (hNI : NoIntIsoStmt)
    (hRA : RemoteStmt F) (hRB : RemoteStmtB1 F) (hCE : ConstExtStmt F) (hG : GoodLimit F)
    (hα : hG.α = 1 / 4) (χ : Character hG.L.G) :
    ¬ ∀ i : Fin 3, InWindow (χ.χ '' hG.Cr.core i) (1 / 2) :=
  no_semicircles_at_four_of3 hHT hPD hNI (constStmt2_of hHT hNI hRA) (extStmt2_of hHT hRB hCE) hG hα χ

end BridgePlan.Windows
