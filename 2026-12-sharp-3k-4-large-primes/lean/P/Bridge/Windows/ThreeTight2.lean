import P.Bridge.Windows.ThreeTight1

/-!
# Three tight cores, interior case: motions and monotone profile of the lower part (w5 Steps 3, 5)

`motion_low`: `p ∈ X`, `y ∈ Y`, `θ(p + y) ∈ (0,t)` give `p + y ∈ X`. `profile_mono_low`: the masses of
`X` over intervals of a fixed length inside `[0,t)` do not decrease to the right (w5: "every fibre
density profile is nondecreasing"), proved with multiples of points of `Y` of small phase and the
translation invariance of `μ` (no limit in `G`).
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

/-- **Motion of the lower part of `X`** by points of `Y`. -/
lemma motion_low (ht : theta χ q < 1 / 2) {p y : Amb} (hp : p ∈ X) (hy : y ∈ Y)
    (hθ : theta χ (p + y) ∈ Ioo 0 (theta χ q)) : p + y ∈ X := by
  obtain ⟨mX, -, mZ, -, -, -⟩ := D.masses_int ht
  exact (D.low_iff ht D.Xcl D.Zcl mX mZ D.Znull
    (fun x hx => by simpa using D.TXY x (D.XK hx) 0 D.Y0) (p + y)
    (hG.L.G.add_mem (D.XG hp) (D.YG hy)) hθ).2 (D.TXY p (D.XK hp) y hy)

/-- Iterated motion. -/
lemma motion_iter (ht : theta χ q < 1 / 2) {y : Amb} (hy : y ∈ Y) {w : ℝ} (hw : theta χ y = w)
    (hw0 : 0 < w) {p : Amb} (hp : p ∈ X) :
    ∀ k : ℕ, theta χ p + k * w < theta χ q → p + k • y ∈ X ∧ theta χ (p + k • y) = theta χ p + k * w := by
  intro k
  induction k with
  | zero => intro _; simp [hp]
  | succ k ih =>
    intro hk
    have hk' : theta χ p + k * w < theta χ q := by push_cast at hk; nlinarith
    obtain ⟨hX, hθ⟩ := ih hk'
    have hθ' : theta χ (p + k • y + y) = theta χ p + (k + 1) * w := by
      rw [theta_add χ (by rw [hθ, hw]; push_cast at hk; linarith [ht]), hθ, hw]; ring
    rw [succ_nsmul, ← add_assoc]
    refine ⟨D.motion_low ht hX hy ⟨by rw [hθ']; nlinarith [theta_nonneg χ p, (Nat.cast_nonneg k : (0:ℝ) ≤ k)],
      by rw [hθ']; push_cast at hk; linarith⟩, ?_⟩
    rw [hθ']; push_cast; ring

/-- **Monotone profile of the lower part** (w5 Step 5). -/
theorem profile_mono_low (ht : theta χ q < 1 / 2) {a b h : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hh : 0 < h)
    (hbt : b + h < theta χ q) :
    hm hG χ X (Icc a (a + h)) ≤ hm hG χ X (Icc b (b + h)) := by
  set t := theta χ q
  have hYb := gint_band' D.surj le_rfl D.Yband
  -- it suffices to have `≤ ... + ε` for every `ε > 0`
  refine le_of_forall_pos_lt_add fun ε hε => ?_
  obtain ⟨y, hy, hyθ⟩ := small_int D.surj D.Y0 D.Yreg hYb (ε := min ε (t - b - h)) (lt_min hε (by linarith))
  have hyY := gint_subset hy
  set w := theta χ y with hwdef
  have hw0 : 0 < w := hyθ.1
  have hwε : w < ε := lt_of_lt_of_le hyθ.2 (min_le_left _ _)
  set n := ⌊(b - a) / w⌋₊
  have hn1 : (n : ℝ) * w ≤ b - a := by
    have := Nat.floor_le (div_nonneg (by linarith : (0:ℝ) ≤ b - a) hw0.le)
    rw [le_div_iff₀ hw0] at this; exact this
  have hn2 : b - a < (n + 1) * w := by
    have := Nat.lt_floor_add_one ((b - a) / w)
    rw [div_lt_iff₀ hw0] at this; linarith
  have hn0 : (0:ℝ) ≤ n := Nat.cast_nonneg n
  -- translation by `n • y`
  have hyG := D.YG hyY
  have hgG : n • y ∈ hG.L.G := hG.L.G.nsmul_mem hyG n
  have hsub : theta χ ⁻¹' Icc a (a + h) ∩ X ⊆
      (fun x => x + n • y) ⁻¹' (theta χ ⁻¹' Icc (a + n * w) (a + n * w + h) ∩ X) := by
    rintro p ⟨hpθ, hp⟩
    obtain ⟨hX, hθ⟩ := D.motion_iter ht hyY rfl hw0 hp n (by linarith [hpθ.2])
    exact ⟨by rw [mem_preimage, hθ]; exact ⟨by linarith [hpθ.1], by linarith [hpθ.2]⟩, hX⟩
  have h1 : hm hG χ X (Icc a (a + h)) ≤ hm hG χ X (Icc (a + n * w) (a + n * w + h)) := by
    unfold hm
    calc _ ≤ Measure.real (hG.L.μ : Measure Amb)
          ((fun x => x + n • y) ⁻¹' (theta χ ⁻¹' Icc (a + n * w) (a + n * w + h) ∩ X)) :=
          measureReal_mono hsub (measure_ne_top _ _)
      _ = _ := measureReal_translate hG ((measurable_theta χ measurableSet_Icc).inter
          D.Xcl.measurableSet) hgG
  -- the shifted interval differs from `[b, b+h]` by at most `w`
  have h2 : hm hG χ X (Icc (a + n * w) (a + n * w + h)) ≤
      hm hG χ X (Icc (a + n * w) b) + hm hG χ X (Icc b (b + h)) := by
    have hs := hm_Icc_split hG D.surj X D.Xcl.measurableSet (a := a + n * w) (b := b) (c := b + h)
      (by linarith) (by linarith)
    rw [← hs]; exact hm_mono hG le_rfl (Icc_subset_Icc le_rfl (by linarith))
  have h3 := hm_le_len' hG D.surj X (a := a + n * w) (b := b) (by nlinarith) (by linarith) (by linarith)
  linarith

end T3Data

end BridgePlan.Windows
