import P.Bridge.Windows.ThreeTight17

/-!
# Three tight cores, case B: profiles (w5 Steps 3, 5 in the exterior case)

`profile_anti_gen`: downward motions of arbitrarily small phase give a nonincreasing profile.
`motion_low_gen`, `motion_up_gen`: the exterior motions of any side (from its avoidance relation).
`dich_low_ext`, `dich_up_ext`: each exterior part has a constant profile `1/2` or is strictly denser
than `1/2` on every interval at its end (`0` for lower parts, `1/2` for upper parts).
-/

open Set MeasureTheory Topology Filter
open scoped Pointwise

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace BridgePlan.Windows

local notation "𝕋" => UnitAddCircle

variable {F : FailSeq} {hG : GoodLimit F} {χ : ContinuousAddMonoidHom Amb 𝕋}

/-- **Nonincreasing profile from downward motions.** -/
lemma profile_anti_gen (hsurj : ∀ y : 𝕋, ∃ g ∈ hG.L.G, χ g = y) {P : Set Amb} (hPm : MeasurableSet P)
    {β : ℝ} (hβ : β ≤ 1)
    (hmot : ∀ ε > 0, ∃ g ∈ hG.L.G, ∃ w : ℝ, 0 < w ∧ w < ε ∧
      ∀ x ∈ P, theta χ x ∈ Ioo w β → x + g ∈ P ∧ theta χ (x + g) = theta χ x - w)
    {a b h : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hh : 0 < h) (hbt : b + h ≤ β) :
    hm hG χ P (Icc b (b + h)) ≤ hm hG χ P (Icc a (a + h)) := by
  rcases hab.eq_or_lt with rfl | hab'
  · exact le_rfl
  refine le_of_forall_pos_lt_add fun ε hε => ?_
  obtain ⟨g, hgG, w, hw0, hwε', hmv⟩ := hmot (min ε (1 - a - h)) (lt_min hε (by linarith))
  have hwε : w < ε := lt_of_lt_of_le hwε' (min_le_left _ _)
  have hw1 : w < 1 - a - h := lt_of_lt_of_le hwε' (min_le_right _ _)
  set n := ⌊(b - a) / w⌋₊
  have hn1 : (n : ℝ) * w ≤ b - a := by
    have := Nat.floor_le (div_nonneg (by linarith : (0:ℝ) ≤ b - a) hw0.le)
    rw [le_div_iff₀ hw0] at this; exact this
  have hn2 : b - a < (n + 1) * w := by
    have := Nat.lt_floor_add_one ((b - a) / w)
    rw [div_lt_iff₀ hw0] at this; linarith
  have hn0 : (0:ℝ) ≤ n := Nat.cast_nonneg n
  have hit : ∀ k : ℕ, k ≤ n → ∀ x ∈ P, theta χ x ∈ Ioo b (b + h) →
      x + k • g ∈ P ∧ theta χ (x + k • g) = theta χ x - k * w := by
    intro k
    induction k with
    | zero => intro _ x hx _; simp [hx]
    | succ k ih =>
      intro hk x hx hxθ
      have hk' : k ≤ n := Nat.le_of_succ_le hk
      have hkn : (k : ℝ) + 1 ≤ n := by exact_mod_cast hk
      obtain ⟨hX, hθ⟩ := ih hk' x hx hxθ
      have hin : theta χ (x + k • g) ∈ Ioo w β := by
        rw [hθ]; constructor <;> nlinarith [hxθ.1, hxθ.2]
      obtain ⟨hX', hθ'⟩ := hmv _ hX hin
      rw [succ_nsmul, ← add_assoc]
      refine ⟨hX', ?_⟩
      rw [hθ', hθ]; push_cast; ring
  have hgG' : n • g ∈ hG.L.G := hG.L.G.nsmul_mem hgG n
  have hsub : theta χ ⁻¹' Ioo b (b + h) ∩ P ⊆
      (fun x => x + n • g) ⁻¹' (theta χ ⁻¹' Icc (b - n * w) (b - n * w + h) ∩ P) := by
    rintro x ⟨hxθ, hx⟩
    obtain ⟨hX, hθ⟩ := hit n le_rfl x hx hxθ
    exact ⟨by rw [mem_preimage, hθ]; exact ⟨by linarith [hxθ.1], by linarith [hxθ.2]⟩, hX⟩
  have h1 : hm hG χ P (Ioo b (b + h)) ≤ hm hG χ P (Icc (b - n * w) (b - n * w + h)) := by
    unfold hm
    calc _ ≤ Measure.real (hG.L.μ : Measure Amb)
          ((fun x => x + n • g) ⁻¹' (theta χ ⁻¹' Icc (b - n * w) (b - n * w + h) ∩ P)) :=
          measureReal_mono hsub (measure_ne_top _ _)
      _ = _ := measureReal_translate hG ((measurable_theta χ measurableSet_Icc).inter hPm) hgG'
  rw [hm_Ioo_eq_Icc hG hsurj P hPm (by linarith)] at h1
  have h2 : hm hG χ P (Icc (b - n * w) (b - n * w + h)) ≤
      hm hG χ P (Icc a (a + h)) + hm hG χ P (Icc (a + h) (b - n * w + h)) := by
    have hs := hm_Icc_split hG hsurj P hPm (a := a) (b := a + h) (c := b - n * w + h)
      (by linarith) (by linarith)
    rw [← hs]; exact hm_mono hG le_rfl (Icc_subset_Icc (by linarith) le_rfl)
  have h3 := hm_le_len' hG hsurj P (a := a + h) (b := b - n * w + h) (by linarith) (by linarith)
    (by nlinarith)
  linarith

namespace T3Data

variable {X Y Z KX KY KZ : Set Amb} {uX uY uZ q : Amb}
  (D : T3Data hG χ X Y Z KX KY KZ uX uY uZ q)
include D

/-- **Exterior lower motion of a side** `P` (helper `N`, third side `L`). -/
lemma motion_low_gen (ht : 1 / 2 < theta χ q) {P N L KP : Set Amb} (hP : IsClosed P)
    (hL : IsClosed L) (hPG : P ⊆ hG.L.G) (hNG : N ⊆ hG.L.G) (hPK : P ⊆ KP)
    (hLn : (hG.L.μ : Measure Amb) (L \ gint hG.L.G L) = 0)
    (hT : ∀ a ∈ KP, ∀ b ∈ N, q - (a + b) ∉ gint hG.L.G L) {u : Amb} (hu : u ∈ N)
    (huθ : theta χ u = 1 / 2)
    (hmP : hm hG χ P (Icc 0 (theta χ q - 1 / 2)) = (theta χ q - 1 / 2) / 2)
    (hmL : hm hG χ L (Icc 0 (theta χ q - 1 / 2)) = (theta χ q - 1 / 2) / 2)
    {x y : Amb} (hx : x ∈ P) (hy : y ∈ N)
    (hθ : theta χ (x + y - u) ∈ Ioo 0 (theta χ q - 1 / 2)) : x + y - u ∈ P := by
  have huG := hNG hu
  refine (D.low_iff_ext ht hP hL huG huθ hmP hmL hLn (fun x hx => hT x (hPK hx) u hu) (x + y - u)
    (hG.L.G.sub_mem (hG.L.G.add_mem (hPG hx) (hNG hy)) huG) hθ).2 ?_
  rw [show q - (x + y - u + u) = q - (x + y) by abel]
  exact hT x (hPK hx) y hy

/-- **Exterior upper motion of a side.** -/
lemma motion_up_gen (ht : 1 / 2 < theta χ q) {P N L KP : Set Amb} (hP : IsClosed P)
    (hL : IsClosed L) (hPG : P ⊆ hG.L.G) (hNG : N ⊆ hG.L.G) (hPK : P ⊆ KP) (hN0 : (0 : Amb) ∈ N)
    (hLn : (hG.L.μ : Measure Amb) (L \ gint hG.L.G L) = 0)
    (hT : ∀ a ∈ KP, ∀ b ∈ N, q - (a + b) ∉ gint hG.L.G L)
    (hmP : hm hG χ P (Icc (theta χ q - 1 / 2) (1 / 2)) = (1 - theta χ q) / 2)
    (hmL : hm hG χ L (Icc (theta χ q - 1 / 2) (1 / 2)) = (1 - theta χ q) / 2)
    {x y : Amb} (hx : x ∈ P) (hy : y ∈ N)
    (hθ : theta χ (x + y) ∈ Ioo (theta χ q - 1 / 2) (1 / 2)) : x + y ∈ P :=
  (D.up_iff_ext ht hP hL hmP hmL hLn (fun x hx => by simpa using hT x (hPK hx) 0 hN0) (x + y)
    (hG.L.G.add_mem (hPG hx) (hNG hy)) hθ).2 (hT x (hPK hx) y hy)

/-- The reflected profile of an exterior lower part. -/
theorem hyp_low_ext (ht : 1 / 2 < theta χ q) {P N L KP : Set Amb} (hP : IsClosed P)
    (hL : IsClosed L) (hPG : P ⊆ hG.L.G) (hNG : N ⊆ hG.L.G) (hPK : P ⊆ KP)
    (hNreg : N ⊆ closure (gint hG.L.G N)) (hNb : ∀ x ∈ N, theta χ x ∈ Icc 0 (1 / 2))
    (hLn : (hG.L.μ : Measure Amb) (L \ gint hG.L.G L) = 0)
    (hT : ∀ a ∈ KP, ∀ b ∈ N, q - (a + b) ∉ gint hG.L.G L) {u : Amb} (hu : u ∈ N)
    (huθ : theta χ u = 1 / 2)
    (hmP : hm hG χ P (Icc 0 (theta χ q - 1 / 2)) = (theta χ q - 1 / 2) / 2)
    (hmL : hm hG χ L (Icc 0 (theta χ q - 1 / 2)) = (theta χ q - 1 / 2) / 2) :
    Profile.Hyp (fun a b => hm hG χ P (Icc (theta χ q - 1 / 2 - b) (theta χ q - 1 / 2 - a)))
      (theta χ q - 1 / 2) := by
  set s := theta χ q - 1 / 2 with hs
  have h1 := theta_lt_one χ q
  have hs1 : s < 1 / 2 := by rw [hs]; linarith
  have hPm := hP.measurableSet
  have huG := hNG hu
  -- motions
  have hmot : ∀ ε > 0, ∃ g ∈ hG.L.G, ∃ w : ℝ, 0 < w ∧ w < ε ∧
      ∀ x ∈ P, theta χ x ∈ Ioo w s → x + g ∈ P ∧ theta χ (x + g) = theta χ x - w := by
    intro ε hε
    obtain ⟨y, hy, hyθ⟩ := near_half hG D.surj hu huθ hNreg (gint_band' D.surj le_rfl hNb) hε
    have hyN := gint_subset hy
    have hyG := hNG hyN
    refine ⟨y - u, hG.L.G.sub_mem hyG huG, 1 / 2 - theta χ y, by linarith [hyθ.2],
      by linarith [hyθ.1], fun x hx hxθ => ?_⟩
    have hθ : theta χ (x + (y - u)) = theta χ x - (1 / 2 - theta χ y) := by
      apply theta_eq_of_chi χ (by linarith [hxθ.1]) (by linarith [hxθ.2, hs1, hyθ.2])
      rw [map_add, map_sub, chi_eq_theta χ x, chi_eq_theta χ y, chi_eq_theta χ u, huθ,
        ← AddCircle.coe_sub, ← AddCircle.coe_add]
      congr 1; ring
    refine ⟨?_, hθ⟩
    rw [show x + (y - u) = x + y - u by abel]
    refine D.motion_low_gen ht hP hL hPG hNG hPK hLn hT hu huθ hmP hmL hx hyN ?_
    rw [show x + y - u = x + (y - u) by abel, hθ]
    constructor <;> linarith [hxθ.1, hxθ.2, hyθ.2]
  exact
    { add := fun a b c ha hab hbc hcD => by
        rw [hm_Icc_split hG D.surj P hPm (b := s - b) (by linarith) (by linarith), add_comm]
      nn := fun a b _ _ _ => measureReal_nonneg
      len := fun a b ha hab hb => by
        have := hm_le_len' hG D.surj P (a := s - b) (b := s - a) (by linarith) (by linarith)
          (by linarith)
        linarith
      mono := fun a b h ha hab hh hb => by
        have := profile_anti_gen D.surj hPm (β := s) (by linarith) hmot (a := s - b - h)
          (b := s - a - h) (h := h) (by linarith) (by linarith) hh (by linarith)
        rw [show s - a - h + h = s - a by ring, show s - b - h + h = s - b by ring] at this
        rw [show s - (a + h) = s - a - h by ring, show s - (b + h) = s - b - h by ring]
        exact this }

/-- **Dichotomy for an exterior lower part.** -/
theorem dich_low_ext (ht : 1 / 2 < theta χ q) {P N L KP : Set Amb} (hP : IsClosed P)
    (hL : IsClosed L) (hPG : P ⊆ hG.L.G) (hNG : N ⊆ hG.L.G) (hPK : P ⊆ KP)
    (hNreg : N ⊆ closure (gint hG.L.G N)) (hNb : ∀ x ∈ N, theta χ x ∈ Icc 0 (1 / 2))
    (hLn : (hG.L.μ : Measure Amb) (L \ gint hG.L.G L) = 0)
    (hT : ∀ a ∈ KP, ∀ b ∈ N, q - (a + b) ∉ gint hG.L.G L) {u : Amb} (hu : u ∈ N)
    (huθ : theta χ u = 1 / 2)
    (hmP : hm hG χ P (Icc 0 (theta χ q - 1 / 2)) = (theta χ q - 1 / 2) / 2)
    (hmL : hm hG χ L (Icc 0 (theta χ q - 1 / 2)) = (theta χ q - 1 / 2) / 2) :
    (∀ a b, 0 ≤ a → a ≤ b → b ≤ theta χ q - 1 / 2 → hm hG χ P (Icc a b) = (b - a) / 2) ∨
      (∀ e, 0 < e → e < theta χ q - 1 / 2 → e < 2 * hm hG χ P (Icc 0 e)) := by
  set s := theta χ q - 1 / 2 with hs
  have hH := D.hyp_low_ext ht hP hL hPG hNG hPK hNreg hNb hLn hT hu huθ hmP hmL
  rw [← hs] at hH
  rcases hH.dichotomy (by linarith) (by rw [sub_self, sub_zero]; exact hmP) with h | h
  · left
    intro a b ha hab hb
    have := h (s - b) (s - a) (by linarith) (by linarith) (by linarith)
    rw [show s - (s - a) = a by ring, show s - (s - b) = b by ring] at this
    rw [this]; ring
  · right
    intro e he hes
    have := h (s - e) (by linarith) (by linarith)
    rw [sub_self, show s - (s - e) = e by ring] at this
    linarith

/-- The shifted profile of an exterior upper part. -/
theorem hyp_up_ext (ht : 1 / 2 < theta χ q) {P N L KP : Set Amb} (hP : IsClosed P)
    (hL : IsClosed L) (hPG : P ⊆ hG.L.G) (hNG : N ⊆ hG.L.G) (hPK : P ⊆ KP) (hN0 : (0 : Amb) ∈ N)
    (hNreg : N ⊆ closure (gint hG.L.G N)) (hNb : ∀ x ∈ N, theta χ x ∈ Icc 0 (1 / 2))
    (hLn : (hG.L.μ : Measure Amb) (L \ gint hG.L.G L) = 0)
    (hT : ∀ a ∈ KP, ∀ b ∈ N, q - (a + b) ∉ gint hG.L.G L)
    (hmP : hm hG χ P (Icc (theta χ q - 1 / 2) (1 / 2)) = (1 - theta χ q) / 2)
    (hmL : hm hG χ L (Icc (theta χ q - 1 / 2) (1 / 2)) = (1 - theta χ q) / 2) :
    Profile.Hyp (fun a b => hm hG χ P (Icc (theta χ q - 1 / 2 + a) (theta χ q - 1 / 2 + b)))
      (1 / 2 - (theta χ q - 1 / 2)) := by
  set s := theta χ q - 1 / 2 with hs
  have h1 := theta_lt_one χ q
  have hPm := hP.measurableSet
  set P' := P ∩ theta χ ⁻¹' Ioo s (1 / 2) with hP'
  have hP'm : MeasurableSet P' := hPm.inter (measurable_theta χ measurableSet_Ioo)
  have hmot : ∀ ε > 0, ∃ g ∈ hG.L.G, 0 < theta χ g ∧ theta χ g < ε ∧
      ∀ x ∈ P', theta χ x + theta χ g < 1 / 2 → x + g ∈ P' := by
    intro ε hε
    obtain ⟨y, hy, hyθ⟩ := small_int D.surj hN0 hNreg (gint_band' D.surj le_rfl hNb) hε
    have hyN := gint_subset hy
    refine ⟨y, hNG hyN, hyθ.1, hyθ.2, fun x ⟨hx, hxθ⟩ hlt => ?_⟩
    have hθ : theta χ (x + y) = theta χ x + theta χ y := theta_add χ (by linarith)
    have hθ' : theta χ (x + y) ∈ Ioo s (1 / 2) := by
      rw [hθ]; constructor <;> linarith [hxθ.1, hyθ.1]
    exact ⟨D.motion_up_gen ht hP hL hPG hNG hPK hN0 hLn hT hmP hmL hx hyN hθ', hθ'⟩
  have hconv : ∀ a b, s ≤ a → a < b → b ≤ 1 / 2 → hm hG χ P' (Icc a b) = hm hG χ P (Icc a b) := by
    intro a b ha hab hb
    rw [← hm_Ioo_eq_Icc hG D.surj P' hP'm hab, ← hm_Ioo_eq_Icc hG D.surj P hPm hab]
    unfold hm; congr 1; ext x
    simp only [mem_inter_iff, mem_preimage, hP', mem_Ioo]
    constructor
    · rintro ⟨hxθ, hx, -⟩; exact ⟨hxθ, hx⟩
    · rintro ⟨hxθ, hx⟩
      exact ⟨hxθ, hx, by linarith [hxθ.1], by linarith [hxθ.2]⟩
  exact
    { add := fun a b c ha hab hbc hcD => by
        rw [hm_Icc_split hG D.surj P hPm (b := s + b) (by linarith) (by linarith)]
      nn := fun a b _ _ _ => measureReal_nonneg
      len := fun a b ha hab hb => by
        have := hm_le_len' hG D.surj P (a := s + a) (b := s + b) (by linarith) (by linarith)
          (by linarith)
        linarith
      mono := fun a b h ha hab hh hb => by
        have := profile_mono_gen D.surj hP'm (β := 1 / 2) (by norm_num) hmot (a := s + a)
          (b := s + b) (h := h) (by linarith) (by linarith) hh (by linarith)
        rw [hconv _ _ (by linarith) (by linarith) (by linarith),
          hconv _ _ (by linarith) (by linarith) (by linarith)] at this
        rw [show s + (a + h) = s + a + h by ring, show s + (b + h) = s + b + h by ring]
        exact this }

/-- **Dichotomy for an exterior upper part.** -/
theorem dich_up_ext (ht : 1 / 2 < theta χ q) {P N L KP : Set Amb} (hP : IsClosed P)
    (hL : IsClosed L) (hPG : P ⊆ hG.L.G) (hNG : N ⊆ hG.L.G) (hPK : P ⊆ KP) (hN0 : (0 : Amb) ∈ N)
    (hNreg : N ⊆ closure (gint hG.L.G N)) (hNb : ∀ x ∈ N, theta χ x ∈ Icc 0 (1 / 2))
    (hLn : (hG.L.μ : Measure Amb) (L \ gint hG.L.G L) = 0)
    (hT : ∀ a ∈ KP, ∀ b ∈ N, q - (a + b) ∉ gint hG.L.G L)
    (hmP : hm hG χ P (Icc (theta χ q - 1 / 2) (1 / 2)) = (1 - theta χ q) / 2)
    (hmL : hm hG χ L (Icc (theta χ q - 1 / 2) (1 / 2)) = (1 - theta χ q) / 2) :
    (∀ a b, theta χ q - 1 / 2 ≤ a → a ≤ b → b ≤ 1 / 2 → hm hG χ P (Icc a b) = (b - a) / 2) ∨
      (∀ e, 0 < e → e < 1 - theta χ q → e < 2 * hm hG χ P (Icc (1 / 2 - e) (1 / 2))) := by
  set s := theta χ q - 1 / 2 with hs
  have h1 := theta_lt_one χ q
  have hH := D.hyp_up_ext ht hP hL hPG hNG hPK hN0 hNreg hNb hLn hT hmP hmL
  rw [← hs] at hH
  rcases hH.dichotomy (by linarith) (by
      rw [add_zero, show s + (1 / 2 - s) = 1 / 2 by ring, hmP]; ring) with h | h
  · left
    intro a b ha hab hb
    have := h (a - s) (b - s) (by linarith) (by linarith) (by linarith)
    rw [show s + (a - s) = a by ring, show s + (b - s) = b by ring] at this
    rw [this]; ring
  · right
    intro e he hes
    have := h (1 / 2 - s - e) (by linarith) (by linarith)
    rw [show s + (1 / 2 - s - e) = 1 / 2 - e by ring, show s + (1 / 2 - s) = 1 / 2 by ring] at this
    linarith

end T3Data

end BridgePlan.Windows
