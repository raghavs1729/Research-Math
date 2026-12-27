import P.Bridge.Windows.ThreeTight3
import P.Bridge.Windows.ProfileConvex

/-!
# Three tight cores, interior case: profiles of the lower and upper parts (w5 Steps 5–6)

`profile_mono_gen`: a set with motions of arbitrarily small positive phase has a shift-monotone
profile. In the interior case (`θq < 1/2`): the lower profile of `X` (`m a b = hm X [a,b]` on `[0,t]`)
and the upper profile in inward coordinates (`hm X [1/2 - b, 1/2 - a]` on `[0, 1/2 - t]`) satisfy the
hypotheses of `Profile.Hyp`; and the masses of `Y` and `Z` over any interval of `[0,1/2]` are those of
`X` (the parts coincide: Step 2).
-/

open Set MeasureTheory Topology Filter
open scoped Pointwise

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace BridgePlan.Windows

local notation "𝕋" => UnitAddCircle

variable {F : FailSeq} {hG : GoodLimit F} {χ : ContinuousAddMonoidHom Amb 𝕋}

/-- **Monotone profile from motions.** -/
lemma profile_mono_gen (hsurj : ∀ y : 𝕋, ∃ g ∈ hG.L.G, χ g = y) {P : Set Amb} (hPm : MeasurableSet P)
    {β : ℝ} (hβ : β ≤ 1)
    (hmot : ∀ ε > 0, ∃ g ∈ hG.L.G, 0 < theta χ g ∧ theta χ g < ε ∧
      ∀ x ∈ P, theta χ x + theta χ g < β → x + g ∈ P)
    {a b h : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hh : 0 < h) (hbt : b + h < β) :
    hm hG χ P (Icc a (a + h)) ≤ hm hG χ P (Icc b (b + h)) := by
  refine le_of_forall_pos_lt_add fun ε hε => ?_
  obtain ⟨y, hyG, hw0, hwε', hmv⟩ := hmot (min ε (β - b - h)) (lt_min hε (by linarith))
  set w := theta χ y with hwdef
  have hwε : w < ε := lt_of_lt_of_le hwε' (min_le_left _ _)
  have hit : ∀ k : ℕ, ∀ x ∈ P, theta χ x + k * w < β →
      x + k • y ∈ P ∧ theta χ (x + k • y) = theta χ x + k * w := by
    intro k
    induction k with
    | zero => intro x hx _; simp [hx]
    | succ k ih =>
      intro x hx hk
      have hk0 : (0:ℝ) ≤ k := Nat.cast_nonneg k
      have hk' : theta χ x + k * w < β := by push_cast at hk; nlinarith
      obtain ⟨hX, hθ⟩ := ih x hx hk'
      have hθ' : theta χ (x + k • y + y) = theta χ x + (k + 1) * w := by
        rw [theta_add χ (by rw [hθ]; push_cast at hk; linarith), hθ]; ring
      rw [succ_nsmul, ← add_assoc]
      refine ⟨hmv _ hX (by rw [hθ]; push_cast at hk; linarith), ?_⟩
      rw [hθ']; push_cast; ring
  set n := ⌊(b - a) / w⌋₊
  have hn1 : (n : ℝ) * w ≤ b - a := by
    have := Nat.floor_le (div_nonneg (by linarith : (0:ℝ) ≤ b - a) hw0.le)
    rw [le_div_iff₀ hw0] at this; exact this
  have hn2 : b - a < (n + 1) * w := by
    have := Nat.lt_floor_add_one ((b - a) / w)
    rw [div_lt_iff₀ hw0] at this; linarith
  have hn0 : (0:ℝ) ≤ n := Nat.cast_nonneg n
  have hgG : n • y ∈ hG.L.G := hG.L.G.nsmul_mem hyG n
  have hsub : theta χ ⁻¹' Icc a (a + h) ∩ P ⊆
      (fun x => x + n • y) ⁻¹' (theta χ ⁻¹' Icc (a + n * w) (a + n * w + h) ∩ P) := by
    rintro p ⟨hpθ, hp⟩
    obtain ⟨hX, hθ⟩ := hit n p hp (by linarith [hpθ.2])
    exact ⟨by rw [mem_preimage, hθ]; exact ⟨by linarith [hpθ.1], by linarith [hpθ.2]⟩, hX⟩
  have h1 : hm hG χ P (Icc a (a + h)) ≤ hm hG χ P (Icc (a + n * w) (a + n * w + h)) := by
    unfold hm
    calc _ ≤ Measure.real (hG.L.μ : Measure Amb)
          ((fun x => x + n • y) ⁻¹' (theta χ ⁻¹' Icc (a + n * w) (a + n * w + h) ∩ P)) :=
          measureReal_mono hsub (measure_ne_top _ _)
      _ = _ := measureReal_translate hG ((measurable_theta χ measurableSet_Icc).inter hPm) hgG
  have h2 : hm hG χ P (Icc (a + n * w) (a + n * w + h)) ≤
      hm hG χ P (Icc (a + n * w) b) + hm hG χ P (Icc b (b + h)) := by
    have hs := hm_Icc_split hG hsurj P hPm (a := a + n * w) (b := b) (c := b + h)
      (by linarith) (by linarith)
    rw [← hs]; exact hm_mono hG le_rfl (Icc_subset_Icc le_rfl (by linarith))
  have h3 := hm_le_len' hG hsurj P (a := a + n * w) (b := b) (by nlinarith) (by linarith) (by linarith)
  linarith

namespace T3Data

variable {X Y Z KX KY KZ : Set Amb} {uX uY uZ q : Amb}
  (D : T3Data hG χ X Y Z KX KY KZ uX uY uZ q)
include D

/-- The lower profile of `X` satisfies the profile hypotheses on `[0,t]`. -/
lemma hyp_low (ht : theta χ q < 1 / 2) :
    Profile.Hyp (fun a b => hm hG χ X (Icc a b)) (theta χ q) where
  add := fun a b c ha hab hbc hcD => hm_Icc_split hG D.surj X D.Xcl.measurableSet hab hbc
  nn := fun a b _ _ _ => measureReal_nonneg
  len := fun a b ha hab hb => hm_le_len' hG D.surj X ha hab (by linarith)
  mono := fun a b h ha hab hh hb => D.profile_mono_low ht ha hab hh hb

/-- The upper part of `X` in inward coordinates. -/
def PU (_D : T3Data hG χ X Y Z KX KY KZ uX uY uZ q) : Set Amb := (fun x => uX - x) ⁻¹' X

lemma PU_meas : MeasurableSet D.PU :=
  D.Xcl.measurableSet.preimage (measurable_const.sub measurable_id)

/-- Masses of the inward upper part are masses of `X`. -/
lemma hmU {a b : ℝ} (ha : 0 ≤ a) (hb : b ≤ 1 / 2) :
    hm hG χ D.PU (Icc a b) = hm hG χ X (Icc (1 / 2 - b) (1 / 2 - a)) := by
  have hb' : b ≤ theta χ uX := D.uXθ ▸ hb
  have := hm_reflect hG D.surj D.Xcl.measurableSet (D.XG D.uXX) (a := a) (b := b) ha hb'
  rw [D.uXθ] at this; exact this

/-- Motions of the inward upper part of `X` (by points of `Y` near the end). -/
lemma motion_up (ht : theta χ q < 1 / 2) {ε : ℝ} (hε : 0 < ε) :
    ∃ g ∈ hG.L.G, 0 < theta χ g ∧ theta χ g < ε ∧
      ∀ x ∈ D.PU, theta χ x + theta χ g < 1 / 2 - theta χ q → x + g ∈ D.PU := by
  obtain ⟨-, -, -, mX, -, mZ⟩ := D.masses_int ht
  have hYb := gint_band' D.surj le_rfl D.Yband
  obtain ⟨y, hy, hyθ⟩ := near_half hG D.surj D.uYY D.uYθ D.Yreg hYb hε
  have hyY := gint_subset hy
  have hyG := D.YG hyY
  have huY := D.YG D.uYY
  have huX := D.XG D.uXX
  have hgθ : theta χ (uY - y) = 1 / 2 - theta χ y := by
    rw [theta_sub χ (by rw [D.uYθ]; linarith [hyθ.2]), D.uYθ]
  refine ⟨uY - y, hG.L.G.sub_mem huY hyG, by rw [hgθ]; linarith [hyθ.2],
    by rw [hgθ]; linarith [hyθ.1], fun x hx hxθ => ?_⟩
  have hx : uX - x ∈ X := hx
  have hpθ := D.Xband _ hx
  have hxG : x ∈ hG.L.G := by
    have := hG.L.G.sub_mem huX (D.XG hx); simpa using this
  have hxθ' : theta χ x = 1 / 2 - theta χ (uX - x) := by
    have h := theta_sub χ (x := uX) (y := uX - x) (by rw [D.uXθ]; exact hpθ.2)
    rw [D.uXθ] at h; simpa using h
  have hg0 : 0 < theta χ (uY - y) := by rw [hgθ]; linarith [hyθ.2]
  have hsum : theta χ (x + (uY - y)) = theta χ x + theta χ (uY - y) :=
    theta_add χ (by linarith [theta_nonneg χ q])
  set p' := uX - (x + (uY - y)) with hp'
  have hp'G : p' ∈ hG.L.G := hG.L.G.sub_mem huX (hG.L.G.add_mem hxG (hG.L.G.sub_mem huY hyG))
  have hp'θ : theta χ p' = 1 / 2 - theta χ (x + (uY - y)) := by
    rw [hp', theta_sub χ (by rw [D.uXθ, hsum]; linarith [theta_nonneg χ q]), D.uXθ]
  have hiff := D.up_iff ht D.Xcl D.Zcl huY D.uYθ mX mZ D.Znull
    (fun x hx => D.TXY x (D.XK hx) uY D.uYY) p' hp'G
    (by rw [hp'θ, hsum]; constructor <;> linarith [theta_nonneg χ x])
  show uX - (x + (uY - y)) ∈ X
  refine hiff.2 ?_
  have : q - uY - p' = q - ((uX - x) + y) := by rw [hp']; abel
  rw [this]; exact D.TXY _ (D.XK hx) y hyY

/-- The upper profile (inward coordinates) satisfies the profile hypotheses on `[0, 1/2 - t]`. -/
lemma hyp_up (ht : theta χ q < 1 / 2) :
    Profile.Hyp (fun a b => hm hG χ D.PU (Icc a b)) (1 / 2 - theta χ q) where
  add := fun a b c ha hab hbc hcD => hm_Icc_split hG D.surj D.PU D.PU_meas hab hbc
  nn := fun a b _ _ _ => measureReal_nonneg
  len := fun a b ha hab hb => hm_le_len' hG D.surj D.PU ha hab (by linarith [theta_nonneg χ q])
  mono := fun a b h ha hab hh hb => profile_mono_gen D.surj D.PU_meas
    (by linarith [theta_nonneg χ q]) (fun ε hε => D.motion_up ht hε) ha hab hh hb

/-- Masses of a set agreeing with `X` over `(0,t)` and, in inward coordinates, over `(t,1/2)`. -/
lemma hm_eq_of (ht : theta χ q < 1 / 2) {P : Set Amb} (hPm : MeasurableSet P) (hPG : P ⊆ hG.L.G)
    {uP : Amb} (huP : uP ∈ hG.L.G) (huPθ : theta χ uP = 1 / 2)
    (hlow : ∀ p ∈ hG.L.G, theta χ p ∈ Ioo 0 (theta χ q) → (p ∈ X ↔ p ∈ P))
    (hup : ∀ p ∈ hG.L.G, theta χ p ∈ Ioo 0 (1 / 2 - theta χ q) → (uX - p ∈ X ↔ uP - p ∈ P))
    {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1 / 2) :
    hm hG χ P (Icc a b) = hm hG χ X (Icc a b) := by
  set t := theta χ q with htdef
  have hXm := D.Xcl.measurableSet
  have huX := D.XG D.uXX
  -- the two pieces
  have hL : ∀ a b, 0 ≤ a → a ≤ b → b ≤ t → hm hG χ P (Icc a b) = hm hG χ X (Icc a b) := by
    intro a b ha hab hb
    rcases hab.eq_or_lt with rfl | hab'
    · rw [Icc_self, hm_singleton hG D.surj, hm_singleton hG D.surj]
    rw [← hm_Ioo_eq_Icc hG D.surj P hPm hab', ← hm_Ioo_eq_Icc hG D.surj X hXm hab']
    unfold hm; congr 1; ext x; constructor
    · rintro ⟨hxθ, hx⟩
      exact ⟨hxθ, (hlow x (hPG hx) ⟨by linarith [hxθ.1], by linarith [hxθ.2]⟩).2 hx⟩
    · rintro ⟨hxθ, hx⟩
      exact ⟨hxθ, (hlow x (D.XG hx) ⟨by linarith [hxθ.1], by linarith [hxθ.2]⟩).1 hx⟩
  have hU : ∀ a b, t ≤ a → a ≤ b → b ≤ 1 / 2 → hm hG χ P (Icc a b) = hm hG χ X (Icc a b) := by
    intro a b ha hab hb
    rcases hab.eq_or_lt with rfl | hab'
    · rw [Icc_self, hm_singleton hG D.surj, hm_singleton hG D.surj]
    rw [← hm_Ioo_eq_Icc hG D.surj P hPm hab', ← hm_Ioo_eq_Icc hG D.surj X hXm hab']
    have hdG : uX - uP ∈ hG.L.G := hG.L.G.sub_mem huX huP
    have hθd : ∀ x : Amb, theta χ (x + (uX - uP)) = theta χ x := fun x => by
      apply theta_eq_of_chi χ (theta_nonneg χ x) (theta_lt_one χ x)
      rw [map_add, map_sub, chi_eq_theta χ uX, chi_eq_theta χ uP, D.uXθ, huPθ, sub_self, add_zero,
        chi_eq_theta χ x]
    have hset : theta χ ⁻¹' Ioo a b ∩ P =
        (fun x => x + (uX - uP)) ⁻¹' (theta χ ⁻¹' Ioo a b ∩ X) := by
      ext x
      simp only [mem_inter_iff, mem_preimage]
      rw [hθd x]
      constructor
      · rintro ⟨hxθ, hx⟩
        refine ⟨hxθ, ?_⟩
        have hxG := hPG hx
        have hpθ : theta χ (uP - x) = 1 / 2 - theta χ x := by
          rw [theta_sub χ (by rw [huPθ]; linarith [hxθ.2]), huPθ]
        have := (hup (uP - x) (hG.L.G.sub_mem huP hxG) (by rw [hpθ]; constructor <;> linarith [hxθ.1, hxθ.2])).2
          (by simpa using hx)
        have e : uX - (uP - x) = x + (uX - uP) := by abel
        rwa [e] at this
      · rintro ⟨hxθ, hx⟩
        refine ⟨hxθ, ?_⟩
        have hxG : x ∈ hG.L.G := by
          have := hG.L.G.sub_mem (D.XG hx) hdG; simpa using this
        have hpθ : theta χ (uP - x) = 1 / 2 - theta χ x := by
          rw [theta_sub χ (by rw [huPθ]; linarith [hxθ.2]), huPθ]
        have e : uX - (uP - x) = x + (uX - uP) := by abel
        have := (hup (uP - x) (hG.L.G.sub_mem huP hxG) (by rw [hpθ]; constructor <;> linarith [hxθ.1, hxθ.2])).1
          (by rw [e]; exact hx)
        simpa using this
    unfold hm
    rw [hset, measureReal_translate hG ((measurable_theta χ measurableSet_Ioo).inter hXm) hdG]
  rcases le_total b t with hbt | htb
  · exact hL a b ha hab hbt
  rcases le_total t a with hta | hat
  · exact hU a b hta hab hb
  rw [hm_Icc_split hG D.surj P hPm hat htb, hm_Icc_split hG D.surj X hXm hat htb,
    hL a t ha hat le_rfl, hU t b le_rfl htb hb]

lemma hmY (ht : theta χ q < 1 / 2) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1 / 2) :
    hm hG χ Y (Icc a b) = hm hG χ X (Icc a b) :=
  D.hm_eq_of ht D.Ycl.measurableSet D.YG (D.YG D.uYY) D.uYθ
    (fun p hp hpθ => (D.lower_eq ht p hp hpθ).1) (fun p hp hpθ => (D.upper_eq ht p hp hpθ).1) ha hab hb

lemma hmZ (ht : theta χ q < 1 / 2) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1 / 2) :
    hm hG χ Z (Icc a b) = hm hG χ X (Icc a b) :=
  D.hm_eq_of ht D.Zcl.measurableSet D.ZG (D.ZG D.uZZ) D.uZθ
    (fun p hp hpθ => (D.lower_eq ht p hp hpθ).1.trans (D.lower_eq ht p hp hpθ).2)
    (fun p hp hpθ => (D.upper_eq ht p hp hpθ).1.trans (D.upper_eq ht p hp hpθ).2) ha hab hb

end T3Data

end BridgePlan.Windows
