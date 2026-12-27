import P.Bridge.Windows.ThreeTight30

/-!
# Three tight cores, case B2: the contradiction (w5 Steps 8–9 exterior, 4.7 continuous part)

`caseB2`: with all six exterior profiles constant, every side attains every phase, its slices have mass
`1/2`, its lower and upper parts are `ψ`-bands with offsets `a_P`, `b_P` (one `ψ`, `half_unique`); equal
offsets are a full band (`no_single`, `no_full_band'`); otherwise `b_P = a_P + 1/2`, `lift_J2` puts
`ψ(q - κ) - (a + a')` in `{0, s} ∪ [1/2, 1/2+s/2] ∪ [3/4+s/2, 1)`, and `3ψ` (`s ∈ [1/6,1/3]`) or `ψ`
(no remote point) gives windows; the remote point is `RemoteStmtB2`.
-/

open Set MeasureTheory Topology Filter
open scoped Pointwise ENNReal

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace BridgePlan.Windows

local notation "𝕋" => UnitAddCircle

variable {F : FailSeq} {hG : GoodLimit F} {χ : ContinuousAddMonoidHom Amb 𝕋}

attribute [local instance] compact_kerIn

/-- **Windows from shifted lifts.** -/
lemma window_of_lifts_c (ρ : ContinuousAddMonoidHom Amb 𝕋) {K : Set Amb} {q : Amb} (c : 𝕋) {α : ℝ}
    (h : ∀ κ ∈ K, ∃ s ∈ Icc α (α + 1 / 2), ρ (q - κ) = c + (s : 𝕋)) : InWindow (ρ '' K) (1 / 2) := by
  refine ⟨lift (ρ q - c) - α - 1 / 2, ?_⟩
  rintro _ ⟨κ, hκ, rfl⟩
  obtain ⟨s, hs, hse⟩ := h κ hκ
  refine ⟨lift (ρ q - c) - s, ⟨by linarith [hs.2], by linarith [hs.1]⟩, ?_⟩
  have : ρ κ = ρ q - ρ (q - κ) := by rw [map_sub]; abel
  rw [this, hse, AddCircle.coe_sub, coe_lift]; abel

/-- **Remaining case B2: remote points** (4.7 grid part for the exterior `ψ`-band shape). -/
def RemoteStmtB2 (F : FailSeq) : Prop :=
  ∀ (hG : GoodLimit F), hG.α = 1 / 4 → ∀ (χ : ContinuousAddMonoidHom Amb 𝕋) (X Y Z KX KY KZ : Set Amb)
    (uX uY uZ q : Amb) (D : T3Data hG χ X Y Z KX KY KZ uX uY uZ q), Link D → 1 / 2 < theta χ q →
    (theta χ q - 1 / 2 < 1 / 6 ∨ 1 / 3 < theta χ q - 1 / 2) →
    ∀ ψ : ContinuousAddMonoidHom Amb 𝕋, (∀ g ∈ hG.L.G, 2 • ψ g = χ g) → ∀ aX aY aZ : 𝕋,
      2 • aX = 0 → 2 • aY = 0 → 2 • aZ = 0 →
      (LB (hG := hG) (χ := χ) X ψ aX (theta χ q - 1 / 2) ∧
        UB (hG := hG) (χ := χ) X ψ (aX + ((1 / 2 : ℝ) : 𝕋)) (theta χ q - 1 / 2)) →
      (LB (hG := hG) (χ := χ) Y ψ aY (theta χ q - 1 / 2) ∧
        UB (hG := hG) (χ := χ) Y ψ (aY + ((1 / 2 : ℝ) : 𝕋)) (theta χ q - 1 / 2)) →
      (LB (hG := hG) (χ := χ) Z ψ aZ (theta χ q - 1 / 2) ∧
        UB (hG := hG) (χ := χ) Z ψ (aZ + ((1 / 2 : ℝ) : 𝕋)) (theta χ q - 1 / 2)) →
      (∃ κ, (κ ∈ KX ∧ ψ (q - κ) = aY + aZ + ((theta χ q - 1 / 2 : ℝ) : 𝕋)) ∨
        (κ ∈ KY ∧ ψ (q - κ) = aX + aZ + ((theta χ q - 1 / 2 : ℝ) : 𝕋)) ∨
        (κ ∈ KZ ∧ ψ (q - κ) = aX + aY + ((theta χ q - 1 / 2 : ℝ) : 𝕋))) → False

/-- Constant lower and upper profiles: constant on `[0,1/2]`. -/
lemma const_all {q : Amb} (hsurj : ∀ y : 𝕋, ∃ g ∈ hG.L.G, χ g = y) {P : Set Amb}
    (hP : MeasurableSet P) (ht : 1 / 2 < theta χ q) (hCL : CL (hG := hG) (χ := χ) q P)
    (hCU : CU (hG := hG) (χ := χ) q P) :
    ∀ a b, 0 ≤ a → a ≤ b → b ≤ 1 / 2 → hm hG χ P (Icc a b) = (b - a) / 2 := by
  intro a b ha hab hb
  rcases le_total b (theta χ q - 1 / 2) with h1 | h1
  · exact hCL a b ha hab h1
  rcases le_total (theta χ q - 1 / 2) a with h2 | h2
  · exact hCU a b h2 hab hb
  rw [hm_Icc_split hG hsurj P hP h2 h1, hCL a _ ha h2 le_rfl, hCU _ b le_rfl h1 hb]; ring

/-- Constant profiles: every phase is attained. -/
lemma phases_of_const (hsurj : ∀ y : 𝕋, ∃ g ∈ hG.L.G, χ g = y) {P : Set Amb} (hP : IsClosed P)
    (hc : ∀ a b, 0 ≤ a → a ≤ b → b ≤ 1 / 2 → hm hG χ P (Icc a b) = (b - a) / 2) :
    ∀ w ∈ Ioo 0 (1 / 2 : ℝ), ∃ y ∈ P, theta χ y = w := by
  intro w hw
  refine phase_mem_gen (hG := hG) hP hw.1 (by linarith [hw.2]) fun δ hδ hδw => ?_
  have hm1 := min_le_left w (1 - w)
  set a := max 0 (w - δ)
  set b := min (1 / 2) (w + δ)
  have hab : a < b := by apply max_lt <;> apply lt_min <;> linarith [hw.1, hw.2]
  have := hc a b (le_max_left _ _) hab.le (min_le_left _ _)
  have hmono := hm_mono hG (χ := χ) (le_refl P) (Icc_subset_Icc (le_max_right 0 (w - δ))
    (min_le_right (1 / 2) (w + δ)))
  linarith

/-- **Case B2 from its remote statement.** -/
theorem constExtStmt_of (hHT : ¬ HalfTurn F) (hNI : NoIntIsoStmt) (hRem : RemoteStmtB2 F) :
    ConstExtStmt F := by
  intro hG hα χ X Y Z KX KY KZ uX uY uZ q D hL ht hCLX hCLY hCLZ hCUX hCUY hCUZ
  have ht1 := theta_lt_one χ q
  set s := theta χ q - 1 / 2 with hs
  have hs0 : 0 < s := by rw [hs]; linarith
  have hs1 : s < 1 / 2 := by rw [hs]; linarith
  have hsurj := D.surj
  obtain ⟨mXl, mYl, mZl, mXu, mYu, mZu⟩ := D.masses_ext ht
  have huX := D.XG D.uXX
  have huY := D.YG D.uYY
  have huZ := D.ZG D.uZZ
  obtain ⟨r, gX, gY, gZ, hgX, hgY, hgZ, hX, hY, hZ, -, -, -⟩ := id hL
  obtain ⟨hKXG, hKYG, hKZG⟩ := hL.K_sub hα
  have phX := phases_of_const hsurj D.Xcl (const_all hsurj D.Xcl.measurableSet ht hCLX hCUX)
  have phY := phases_of_const hsurj D.Ycl (const_all hsurj D.Ycl.measurableSet ht hCLY hCUY)
  have phZ := phases_of_const hsurj D.Zcl (const_all hsurj D.Zcl.measurableSet ht hCLZ hCUZ)
  -- slices of mass `1/2` of the helpers
  have hXu_half := D.half_up_ext ht D.Xcl D.Zcl D.XG D.YG D.XK D.Y0 D.Znull D.TXY mXu mZu phY hCUX
  have hXl_half := D.half_low_ext ht D.Xcl D.Zcl D.XG D.YG D.XK D.Znull D.TXY D.uYY D.uYθ mXl mZl
    phY hCLX
  have hYu_half := D.half_up_ext ht D.Ycl D.Zcl D.YG D.XG D.YK D.X0 D.Znull D.TYX mYu mZu phX hCUY
  have hYl_half := D.half_low_ext ht D.Ycl D.Zcl D.YG D.XG D.YK D.Znull D.TYX D.uXX D.uXθ mYl mZl
    phX hCLY
  -- the six bands
  obtain ⟨ψ, hψ, aX, hLX⟩ := D.shape_low_ext ht D.Xcl D.Zcl D.XG D.YG D.XK D.Ycl D.Znull D.TXY D.uYY
    D.uYθ mXl mZl phX phY hCLX hYu_half
  obtain ⟨ψ₂, hψ₂, aY, hLY⟩ := D.shape_low_ext ht D.Ycl D.Zcl D.YG D.XG D.YK D.Xcl D.Znull D.TYX D.uXX
    D.uXθ mYl mZl phY phX hCLY hXu_half
  obtain ⟨ψ₃, hψ₃, aZ, hLZ⟩ := D.shape_low_ext ht D.Zcl D.Ycl D.ZG D.XG D.ZK D.Xcl D.Ynull D.TZX D.uXX
    D.uXθ mZl mYl phZ phX hCLZ hXu_half
  obtain ⟨ψ₄, hψ₄, bX, hUX⟩ := D.shape_up_ext ht D.Xcl D.Zcl D.XG D.YG D.XK D.Ycl D.Y0 D.Znull D.TXY
    mXu mZu phX phY hCUX hYl_half
  obtain ⟨ψ₅, hψ₅, bY, hUY⟩ := D.shape_up_ext ht D.Ycl D.Zcl D.YG D.XG D.YK D.Xcl D.X0 D.Znull D.TYX
    mYu mZu phY phX hCUY hXl_half
  obtain ⟨ψ₆, hψ₆, bZ, hUZ⟩ := D.shape_up_ext ht D.Zcl D.Ycl D.ZG D.XG D.ZK D.Xcl D.X0 D.Ynull D.TZX
    mZu mYu phZ phX hCUZ hXl_half
  have hu : ∀ {ψ' : ContinuousAddMonoidHom Amb 𝕋}, (∀ g ∈ hG.L.G, 2 • ψ' g = χ g) →
      ∀ x ∈ hG.L.G, ψ' x = ψ x := fun {ψ'} hψ' x hx => (half_unique hG.L.connected χ ψ ψ' hψ hψ' x hx).symm
  have LX : LB (hG := hG) (χ := χ) X ψ aX s := hLX
  have LY : LB (hG := hG) (χ := χ) Y ψ aY s := fun x hx hθ => by rw [← hu hψ₂ x hx]; exact hLY x hx hθ
  have LZ : LB (hG := hG) (χ := χ) Z ψ aZ s := fun x hx hθ => by rw [← hu hψ₃ x hx]; exact hLZ x hx hθ
  have UX : UB (hG := hG) (χ := χ) X ψ bX s := fun x hx hθ => by rw [← hu hψ₄ x hx]; exact hUX x hx hθ
  have UY : UB (hG := hG) (χ := χ) Y ψ bY s := fun x hx hθ => by rw [← hu hψ₅ x hx]; exact hUY x hx hθ
  have UZ : UB (hG := hG) (χ := χ) Z ψ bZ s := fun x hx hθ => by rw [← hu hψ₆ x hx]; exact hUZ x hx hθ
  -- offsets are two-torsion
  have tv : ∀ {P : Set Amb} {v : 𝕋} {lo hi : ℝ}, P ⊆ hG.L.G → (∀ w ∈ Ioo 0 (1 / 2 : ℝ), ∃ y ∈ P, theta χ y = w) →
      0 ≤ lo → lo < hi → hi ≤ 1 / 2 →
      (∀ x ∈ hG.L.G, theta χ x ∈ Ioo lo hi → (x ∈ P ↔ ψ x = ((theta χ x / 2 : ℝ) : 𝕋) + v)) → 2 • v = 0 := by
    intro P v lo hi hPG hph hlo hlh hhi hB
    obtain ⟨x, hx, hxθ⟩ := hph ((lo + hi) / 2) ⟨by linarith, by linarith⟩
    exact two_v hG χ hψ (hPG hx) ((hB x (hPG hx) (by rw [hxθ]; constructor <;> linarith)).1 hx)
  have taX := tv D.XG phX le_rfl hs0 hs1.le LX
  have taY := tv D.YG phY le_rfl hs0 hs1.le LY
  have taZ := tv D.ZG phZ le_rfl hs0 hs1.le LZ
  have tbX := tv D.XG phX hs0.le hs1 le_rfl UX
  have tbY := tv D.YG phY hs0.le hs1 le_rfl UY
  have tbZ := tv D.ZG phZ hs0.le hs1 le_rfl UZ
  set h : 𝕋 := ((1 / 2 : ℝ) : 𝕋) with hh
  -- upper offsets are the lower ones plus `1/2`
  have hoff : ∀ {P : Set Amb} {i : Fin 3} {g : Amb} {a b : 𝕋}, IsClosed P →
      P ⊆ closure (gint hG.L.G P) → (∀ x ∈ P, theta χ x ∈ Icc 0 (1 / 2)) → g ∈ hG.L.G →
      P = σ r g ⁻¹' hG.Cr.core i → 2 • a = 0 → 2 • b = 0 → LB (hG := hG) (χ := χ) P ψ a s →
      UB (hG := hG) (χ := χ) P ψ b s → b = a + h := by
    intro P i g a b hPcl hPreg hPb hg hP ha hb hLP hUP
    have h2 : 2 • (b - a) = 0 := by rw [smul_sub, hb, ha, sub_self]
    rcases two_torsion' h2 with h0 | h1
    · exfalso
      rw [sub_eq_zero] at h0
      subst h0
      exact no_single hHT hNI hα hsurj hPcl hPreg hPb hg hP hψ hb hs0.le hs1 hLP hUP
    · rw [hh, ← h1]; abel
  have eX := hoff D.Xcl D.Xreg D.Xband hgX hX taX tbX LX UX
  have eY := hoff D.Ycl D.Yreg D.Yband hgY hY taY tbY LY UY
  have eZ := hoff D.Zcl D.Zreg D.Zband hgZ hZ taZ tbZ LZ UZ
  rw [eX] at UX
  rw [eY] at UY
  rw [eZ] at UZ
  have hah : ∀ {a : 𝕋}, 2 • a = 0 → 2 • (a + h) = 0 := fun {a} ha => by
    rw [smul_add, ha, zero_add, hh, ← AddCircle.coe_nsmul, nsmul_eq_mul, Nat.cast_ofNat,
      show (2 : ℝ) * (1 / 2) = 1 by norm_num, AddCircle.coe_period]
  have hsub : ∀ {P : Set Amb} {a : 𝕋}, 2 • a = 0 → LB (hG := hG) (χ := χ) P ψ a s →
      UB (hG := hG) (χ := χ) P ψ (a + h) s → (hG.L.G : Set Amb) ∩ ψ ⁻¹' arcs2 a s ⊆ P := by
    intro P a ha hLP hUP x ⟨hx, hx'⟩
    rcases hx' with h1 | h2
    · exact LB_sub hψ ha hs1.le hLP ⟨hx, h1⟩
    · exact UB_sub hψ (hah ha) hs0.le hUP ⟨hx, h2⟩
  have sX := hsub taX LX UX
  have sY := hsub taY LY UY
  have sZ := hsub taZ LZ UZ
  have hψs := psi_surj hψ hsurj
  have hz : ∀ {K : Set Amb}, K ⊆ hG.L.G → ∀ κ ∈ K, q - κ ∈ hG.L.G := fun hK κ hκ =>
    hG.L.G.sub_mem D.qG (hK hκ)
  have JX : ∀ κ ∈ KX, lift (ψ (q - κ) - (aY + aZ)) = 0 ∨ lift (ψ (q - κ) - (aY + aZ)) = s ∨
      lift (ψ (q - κ) - (aY + aZ)) ∈ Icc (1 / 2) (1 / 2 + s / 2) ∨
      3 / 4 + s / 2 ≤ lift (ψ (q - κ) - (aY + aZ)) := fun κ hκ =>
    lift_J2 hψs taY taZ hs0 hs1 sY sZ (hz hKXG κ hκ)
      (by rintro ⟨y, hy, z, hz', hyz⟩
          apply D.TXY κ hκ y (gint_subset hy)
          have : q - (κ + y) = z := by
            calc q - (κ + y) = (q - κ) - y := by abel
              _ = (y + z) - y := by rw [← show y + z = q - κ from hyz]
              _ = z := by abel
          rw [this]; exact hz')
  have JY : ∀ κ ∈ KY, lift (ψ (q - κ) - (aX + aZ)) = 0 ∨ lift (ψ (q - κ) - (aX + aZ)) = s ∨
      lift (ψ (q - κ) - (aX + aZ)) ∈ Icc (1 / 2) (1 / 2 + s / 2) ∨
      3 / 4 + s / 2 ≤ lift (ψ (q - κ) - (aX + aZ)) := fun κ hκ =>
    lift_J2 hψs taX taZ hs0 hs1 sX sZ (hz hKYG κ hκ)
      (by rintro ⟨x, hx, z, hz', hxz⟩
          apply D.TYX κ hκ x (gint_subset hx)
          have : q - (κ + x) = z := by
            calc q - (κ + x) = (q - κ) - x := by abel
              _ = (x + z) - x := by rw [← show x + z = q - κ from hxz]
              _ = z := by abel
          rw [this]; exact hz')
  have JZ : ∀ κ ∈ KZ, lift (ψ (q - κ) - (aX + aY)) = 0 ∨ lift (ψ (q - κ) - (aX + aY)) = s ∨
      lift (ψ (q - κ) - (aX + aY)) ∈ Icc (1 / 2) (1 / 2 + s / 2) ∨
      3 / 4 + s / 2 ≤ lift (ψ (q - κ) - (aX + aY)) := fun κ hκ =>
    lift_J2 hψs taX taY hs0 hs1 sX sY (hz hKZG κ hκ)
      (by rintro ⟨x, hx, y, hy, hxy⟩
          apply D.TZY κ hκ y (gint_subset hy)
          have : q - (κ + y) = x := by
            calc q - (κ + y) = (q - κ) - y := by abel
              _ = (x + y) - y := by rw [← show x + y = q - κ from hxy]
              _ = x := by abel
          rw [this]; exact hx)
  have hc2 : ∀ {a b : 𝕋}, 2 • a = 0 → 2 • b = 0 → 2 • (a + b) = 0 := fun ha hb => by
    rw [smul_add, ha, hb, add_zero]
  have hrep : ∀ {c : 𝕋} {κ : Amb}, ψ (q - κ) = c + ((lift (ψ (q - κ) - c) : ℝ) : 𝕋) := fun {c κ} => by
    rw [coe_lift]; abel
  by_cases hmid : 1 / 6 ≤ s ∧ s ≤ 1 / 3
  · -- the character `3ψ`
    have hw : ∀ {K : Set Amb} {c : 𝕋}, 2 • c = 0 → (∀ κ ∈ K, lift (ψ (q - κ) - c) = 0 ∨
        lift (ψ (q - κ) - c) = s ∨ lift (ψ (q - κ) - c) ∈ Icc (1 / 2) (1 / 2 + s / 2) ∨
        3 / 4 + s / 2 ≤ lift (ψ (q - κ) - c)) → InWindow (triple ψ '' K) (1 / 2) := by
      intro K c hc hK
      refine window_of_lifts_c (triple ψ) (q := q) c (α := 1 / 2) fun κ hκ => ?_
      set f := lift (ψ (q - κ) - c) with hf
      have hf1 := lift_lt_one (ψ (q - κ) - c)
      have e : triple ψ (q - κ) = c + ((3 * f : ℝ) : 𝕋) := by
        show 3 • ψ (q - κ) = _
        rw [hrep (c := c), smul_add, show (3 : ℕ) • c = c + 2 • c by
          rw [show (3 : ℕ) = 1 + 2 from rfl, add_nsmul, one_nsmul], hc, add_zero, ← hf,
          ← AddCircle.coe_nsmul, nsmul_eq_mul, Nat.cast_ofNat]
      rw [e]
      have hJ := hK κ hκ
      rw [← hf] at hJ
      rcases hJ with h0 | h1 | h2 | h3
      · refine ⟨1, ⟨by norm_num, by norm_num⟩, ?_⟩
        rw [h0, mul_zero, AddCircle.coe_zero, show ((1 : ℝ) : 𝕋) = 0 from AddCircle.coe_period (p := (1:ℝ))]
      · exact ⟨3 * f, ⟨by rw [h1]; linarith [hmid.1], by rw [h1]; linarith [hmid.2]⟩, rfl⟩
      · refine ⟨3 * f - (1 : ℕ), ⟨by push_cast; linarith [h2.1], by push_cast; linarith [h2.2, hmid.2]⟩, ?_⟩
        rw [coe_sub_nat]
      · refine ⟨3 * f - (2 : ℕ), ⟨by push_cast; linarith [hmid.1], by push_cast; linarith⟩, ?_⟩
        rw [coe_sub_nat]
    obtain ⟨g₆, hg₆, hψg₆⟩ := hψs ((1 / 6 : ℝ) : 𝕋)
    have hnt : ∃ g ∈ hG.L.G, triple ψ g ≠ 0 := ⟨g₆, hg₆, by
      show 3 • ψ g₆ ≠ 0
      rw [hψg₆, ← AddCircle.coe_nsmul, nsmul_eq_mul, Nat.cast_ofNat,
        show (3 : ℝ) * (1 / 6) = 1 / 2 by norm_num]
      exact half_ne_zero⟩
    exact hL.no_windows hHT ⟨triple ψ, hnt⟩ ⟨hw (hc2 taY taZ) JX, hw (hc2 taX taZ) JY,
      hw (hc2 taX taY) JZ⟩
  · by_cases hrem : ∃ κ, (κ ∈ KX ∧ ψ (q - κ) = aY + aZ + ((s : ℝ) : 𝕋)) ∨
        (κ ∈ KY ∧ ψ (q - κ) = aX + aZ + ((s : ℝ) : 𝕋)) ∨
        (κ ∈ KZ ∧ ψ (q - κ) = aX + aY + ((s : ℝ) : 𝕋))
    · refine hRem hG hα χ X Y Z KX KY KZ uX uY uZ q D hL ht ?_ ψ hψ aX aY aZ taX taY taZ
        ⟨LX, UX⟩ ⟨LY, UY⟩ ⟨LZ, UZ⟩ hrem
      by_contra h; push_neg at h; exact hmid ⟨by linarith [h.1], by linarith [h.2]⟩
    · push_neg at hrem
      have hw : ∀ {K : Set Amb} {c : 𝕋}, (∀ κ ∈ K, ψ (q - κ) ≠ c + ((s : ℝ) : 𝕋)) →
          (∀ κ ∈ K, lift (ψ (q - κ) - c) = 0 ∨ lift (ψ (q - κ) - c) = s ∨
            lift (ψ (q - κ) - c) ∈ Icc (1 / 2) (1 / 2 + s / 2) ∨ 3 / 4 + s / 2 ≤ lift (ψ (q - κ) - c)) →
          InWindow (ψ '' K) (1 / 2) := by
        intro K c hK hJ
        refine window_of_lifts_c ψ (q := q) c (α := 1 / 2) fun κ hκ => ?_
        set f := lift (ψ (q - κ) - c) with hf
        have hf1 := lift_lt_one (ψ (q - κ) - c)
        have e : ψ (q - κ) = c + ((f : ℝ) : 𝕋) := hrep
        rw [e]
        have hJ' := hJ κ hκ
        rw [← hf] at hJ'
        rcases hJ' with h0 | h1 | h2 | h3
        · refine ⟨1, ⟨by norm_num, by norm_num⟩, ?_⟩
          rw [h0, AddCircle.coe_zero, show ((1 : ℝ) : 𝕋) = 0 from AddCircle.coe_period (p := (1:ℝ))]
        · exact absurd (by rw [e, h1]) (hK κ hκ)
        · exact ⟨f, ⟨h2.1, by linarith [h2.2]⟩, rfl⟩
        · exact ⟨f, ⟨by linarith, by linarith⟩, rfl⟩
      exact hL.no_windows hHT ⟨ψ, psi_nontrivial hψ hsurj⟩
        ⟨hw (fun κ hκ => (hrem κ).1 hκ) JX, hw (fun κ hκ => (hrem κ).2.1 hκ) JY,
          hw (fun κ hκ => (hrem κ).2.2 hκ) JZ⟩

/-- **4.2–4.7 `no_semicircles_at_four` from the three remote statements** (the grid
part of 4.7 for the three shapes: case A, case B1, case B2). -/
theorem no_semicircles_at_four_of5 (hHT : ¬ HalfTurn F) (hPD : PairDiam F) (hNI : NoIntIsoStmt)
    (hRA : RemoteStmt F) (hRB1 : RemoteStmtB1 F) (hRB2 : RemoteStmtB2 F) (hG : GoodLimit F)
    (hα : hG.α = 1 / 4) (χ : Character hG.L.G) :
    ¬ ∀ i : Fin 3, InWindow (χ.χ '' hG.Cr.core i) (1 / 2) :=
  no_semicircles_at_four_of4 hHT hPD hNI hRA hRB1 (constExtStmt_of hHT hNI hRB2) hG hα χ

end BridgePlan.Windows
