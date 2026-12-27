import P.Bridge.HalfA.Gap
import P.Bridge.HalfA.Hi
import P.Bridge.HalfA.Block
import P.Bridge.HalfA.Smooth

-- ===== HighCost =====

/-!
# Shift costs in high coordinates (LIMITFORMS l.27–29, 35–41; TIPS (3))

`V_i = L_i − S_i`. In `[0, Q]` (`Q = q'`) the sides `V_Y`, `V_Z` avoid `Q − V_X`; a shift `u ∈ V_X` costs
`wcost V_Y u ≤ u + σ_hi(Y, Z) + (L_Y − Q)₊`, `σ_hi(Y, Z) = Q + 1 − |V_Y ∩ [0,Q]| − |V_Z ∩ [0,Q]|`.
-/

open Finset

namespace BridgePlan.HalfA

namespace LiftCfg

variable {p : ℕ} {c : LiftCfg p}

/-- High coordinates of side `i`. -/
theorem hi_cost {X Y Z : Fin 3} (hXY : X ≠ Y) (hXZ : X ≠ Z) (hYZ : Y ≠ Z)
    (hq' : c.q' = c.L X + c.L Y + c.L Z - p - c.q) (hQ : 0 ≤ c.q') {u : ℤ} (hu : u ∈ c.V X) :
    (Blocks.wcost (c.V Y) u : ℤ) ≤ u + c.sigHi Y Z + max 0 (c.L Y - c.q') := by
  classical
  set Y' := (c.V Y).filter (· ≤ c.q')
  set Z' := (c.V Z).filter (· ≤ c.q')
  have hu0 := (V_range hu).1
  have hsh := Blocks.shift_exits Y' Z' c.q' u hu0 hQ
    (fun y hy => ⟨(V_range (mem_filter.1 hy).1).1, (mem_filter.1 hy).2⟩)
    (fun z hz => ⟨(V_range (mem_filter.1 hz).1).1, (mem_filter.1 hz).2⟩)
    (fun y hy z hz => hi_avoid hXY hXZ hYZ hq' hu (mem_filter.1 hy).1 (mem_filter.1 hz).1)
    (fun y hy z hz => by
      have := hi_avoid hXY hXZ hYZ hq' (zero_mem_V X) (mem_filter.1 hy).1 (mem_filter.1 hz).1
      simpa using this)
  rw [Blocks.wcost_eq]
  have hsub : (c.V Y).filter (fun y => y + u ∉ c.V Y) ⊆
      Y'.filter (fun y => y + u ∉ Y') ∪ (c.V Y).filter (fun y => c.q' < y) := by
    intro y hy
    rw [mem_filter] at hy
    by_cases h : y ≤ c.q'
    · exact mem_union_left _ (mem_filter.2 ⟨mem_filter.2 ⟨hy.1, h⟩, fun h' => hy.2 (mem_filter.1 h').1⟩)
    · exact mem_union_right _ (mem_filter.2 ⟨hy.1, by omega⟩)
  have htop : (((c.V Y).filter (fun y => c.q' < y)).card : ℤ) ≤ max 0 (c.L Y - c.q') := by
    have : (c.V Y).filter (fun y => c.q' < y) ⊆ Icc (c.q' + 1) (c.L Y) := fun y hy => by
      rw [mem_filter] at hy; have := V_range hy.1; exact mem_Icc.2 ⟨by omega, this.2⟩
    have h := card_le_card this
    rw [Int.card_Icc] at h
    have : ((c.L Y + 1 - (c.q' + 1)).toNat : ℤ) ≤ max 0 (c.L Y - c.q') := by
      rcases le_total 0 (c.L Y - c.q') with h0 | h0
      · rw [max_eq_right h0, show c.L Y + 1 - (c.q' + 1) = c.L Y - c.q' by ring, Int.toNat_of_nonneg h0]
      · rw [max_eq_left h0]; omega
    have : (((c.V Y).filter (fun y => c.q' < y)).card : ℤ) ≤ ((c.L Y + 1 - (c.q' + 1)).toNat : ℤ) := by
      exact_mod_cast h
    omega
  have hc := card_le_card hsub
  have hc' : (((c.V Y).filter (fun y => y + u ∉ c.V Y)).card : ℤ) ≤
      (Y'.filter (fun y => y + u ∉ Y')).card + ((c.V Y).filter (fun y => c.q' < y)).card := by
    exact_mod_cast hc.trans (card_union_le _ _)
  unfold sigHi
  have : (Y'.card : ℤ) = ((c.V Y).filter (· ≤ c.q')).card := rfl
  have : (Z'.card : ℤ) = ((c.V Z).filter (· ≤ c.q')).card := rfl
  omega

end LiftCfg

end BridgePlan.HalfA

-- ===== StepTwo =====

/-!
# A common step on two sides (TIPS (3); LIMITFORMS l.41; SMOOTH "Returning from the quotient")

Shifts from `S = H_Y ∩ [0, M]` (`M ≤ 2W`, `W ≤ 5(|S| − 1)`) cost at most `B` on `V_Z` and `V_X`; then one
`1 ≤ g ≤ 10` gives `wcost V_T (jg) ≤ (39 + j/(|S| − 1)) · 2B` on both, for all `j ≥ 0`.
-/

namespace BridgePlan.HalfA

namespace LiftCfg

open Finset
open scoped Pointwise

variable {p : ℕ} {c : LiftCfg p}

theorem ediv_anti {j a b : ℤ} (hj : 0 ≤ j) (hb : 0 < b) (hab : b ≤ a) : j / a ≤ j / b := by
  apply Int.le_ediv_of_mul_le hb
  have ha : 0 < a := lt_of_lt_of_le hb hab
  have h1 : j / a * a ≤ j := Int.ediv_mul_le j (ne_of_gt ha)
  have h0 : 0 ≤ j / a := Int.ediv_nonneg hj ha.le
  nlinarith

theorem card_le_of_dvd (S : Finset ℤ) (hne : S.Nonempty) {g : ℤ} (hg : 1 ≤ g)
    (hgS : ∀ s ∈ S, ∀ s' ∈ S, g ∣ s - s') : (S.card : ℤ) - 1 ≤ (S.max' hne - S.min' hne) / g := by
  classical
  set a := S.min' hne
  set b := S.max' hne
  have hab : ∀ s ∈ S, a ≤ s ∧ s ≤ b := fun s hs => ⟨min'_le _ _ hs, le_max' _ _ hs⟩
  have hmap : S.image (fun s => (s - a) / g) ⊆ Icc 0 ((b - a) / g) := by
    intro k hk
    obtain ⟨s, hs, rfl⟩ := mem_image.1 hk
    have := hab s hs
    exact mem_Icc.2 ⟨Int.ediv_nonneg (by omega) (by omega), Int.ediv_le_ediv (by omega) (by omega)⟩
  have hinj : Set.InjOn (fun s => (s - a) / g) S := by
    intro s hs s' hs' h
    simp only at h
    obtain ⟨k, hk⟩ := hgS s hs a (min'_mem _ _)
    obtain ⟨k', hk'⟩ := hgS s' hs' a (min'_mem _ _)
    rw [hk, hk', Int.mul_ediv_cancel_left _ (by omega), Int.mul_ediv_cancel_left _ (by omega)] at h
    have : s - a = s' - a := by rw [hk, hk', h]
    omega
  have h := card_le_card hmap
  rw [card_image_of_injOn hinj, Int.card_Icc] at h
  have h0 : 0 ≤ (b - a) / g := Int.ediv_nonneg (by have := hab a (min'_mem _ _); omega) (by omega)
  have : ((((b - a) / g + 1 - 0).toNat : ℕ) : ℤ) = (b - a) / g + 1 := by
    rw [sub_zero]; exact Int.toNat_of_nonneg (by omega)
  have : (S.card : ℤ) ≤ (b - a) / g + 1 := by rw [← this]; exact_mod_cast h
  omega

theorem step_two {Y Z X : Fin 3} (M W : ℤ) (hW1 : 1 ≤ W) (hS2 : 2 ≤ (c.defic Y 0 M).card) (hM : M ≤ 2 * W)
    (hW : W ≤ 5 * (((c.defic Y 0 M).card : ℤ) - 1)) (B : ℤ) (hB0 : 0 ≤ B)
    (hB : ∀ u ∈ c.defic Y 0 M, (Blocks.wcost (c.V Z) u : ℤ) ≤ B ∧ (Blocks.wcost (c.V X) u : ℤ) ≤ B) :
    ∃ g : ℤ, 1 ≤ g ∧ g ≤ 10 ∧ ∀ j : ℤ, 0 ≤ j →
      (Blocks.wcost (c.V Z) (j * g) : ℤ) ≤ (39 + j / (((c.defic Y 0 M).card : ℤ) - 1)) * (2 * B) ∧
      (Blocks.wcost (c.V X) (j * g) : ℤ) ≤ (39 + j / (((c.defic Y 0 M).card : ℤ) - 1)) * (2 * B) := by
  classical
  set S := c.defic Y 0 M
  set v : ℤ → ℤ := fun u => max (Blocks.wcost (c.V Z) u : ℤ) (Blocks.wcost (c.V X) u)
  have hv0 : v 0 ≤ 0 := by simp [v, Blocks.wcost_zero]
  have hadd : ∀ a b, v (a + b) ≤ v a + v b := by
    intro a b
    have h1 := Blocks.wcost_add (c.V Z) a b; have h2 := Blocks.wcost_add (c.V X) a b
    simp only [v]
    apply max_le
    · have : (Blocks.wcost (c.V Z) (a + b) : ℤ) ≤ Blocks.wcost (c.V Z) a + Blocks.wcost (c.V Z) b := by
        exact_mod_cast h1
      linarith [le_max_left (Blocks.wcost (c.V Z) a : ℤ) (Blocks.wcost (c.V X) a),
        le_max_left (Blocks.wcost (c.V Z) b : ℤ) (Blocks.wcost (c.V X) b)]
    · have : (Blocks.wcost (c.V X) (a + b) : ℤ) ≤ Blocks.wcost (c.V X) a + Blocks.wcost (c.V X) b := by
        exact_mod_cast h2
      linarith [le_max_right (Blocks.wcost (c.V Z) a : ℤ) (Blocks.wcost (c.V X) a),
        le_max_right (Blocks.wcost (c.V Z) b : ℤ) (Blocks.wcost (c.V X) b)]
  have hBS : ∀ d ∈ S - S, v d ≤ 2 * B := by
    intro d hd
    obtain ⟨s, hs, s', hs', rfl⟩ := mem_sub.1 hd
    have e1 := hadd s (-s')
    rw [← sub_eq_add_neg] at e1
    have hneg : v (-s') = v s' := by simp only [v, Blocks.wcost_neg]
    have b1 := hB s hs; have b2 := hB s' hs'
    have : v s ≤ B := max_le b1.1 b1.2
    have : v s' ≤ B := max_le b2.1 b2.2
    linarith
  have hne : S.Nonempty := card_pos.1 (by omega)
  have hdiam : S.max' (card_pos.1 (by omega)) - S.min' (card_pos.1 (by omega)) ≤ 2 * W := by
    have h1 : ∀ s ∈ S, 0 ≤ s ∧ s ≤ M := fun s hs => by
      simp only [S, defic, mem_filter] at hs; exact hs.2
    have := h1 _ (max'_mem S (card_pos.1 (by omega))); have := h1 _ (min'_mem S (card_pos.1 (by omega)))
    omega
  obtain ⟨g, hg1, hg10, hgS, hj⟩ := smooth_cost S hS2 W hW1 hdiam hW v hv0 hadd (2 * B) (by omega) hBS
  refine ⟨g, hg1, hg10, fun j hj0 => ?_⟩
  have hmono : j / ((S.max' (card_pos.1 (by omega)) - S.min' (card_pos.1 (by omega))) / g) ≤
      j / ((S.card : ℤ) - 1) :=
    ediv_anti hj0 (by omega) (card_le_of_dvd S (card_pos.1 (by omega)) hg1 hgS)
  have h := hj j hj0
  have hfac : (39 + j / ((S.max' (card_pos.1 (by omega)) - S.min' (card_pos.1 (by omega))) / g)) * (2 * B) ≤
      (39 + j / ((S.card : ℤ) - 1)) * (2 * B) := by nlinarith
  exact ⟨le_trans (le_max_left _ _) (h.trans hfac), le_trans (le_max_right _ _) (h.trans hfac)⟩

end LiftCfg

end BridgePlan.HalfA

-- ===== StepPos =====

/-!
# The common step for `q > 0` (TIPS (2), (3); LIMITFORMS l.35–41), finite form

With `E_0 ≥ 3`, all `D_i ≤ 2E_0`, the strip charge `E_0 ≤ |H_1 ∩ [0, D_2]| + |H_2 ∩ [0, D_1]|`, high slacks
`≤ σ` and margins `L_i − q' ≤ m`: for the larger charge set `S` (side `Y ∈ {1, 2}`, `2|S| ≥ E_0`) there is
`1 ≤ g ≤ 10` with `wcost V_T (jg) ≤ (39 + j/(|S| − 1)) · 2(2E_0 + σ + m)` on both other sides `T`.
-/

namespace BridgePlan.HalfA

namespace LiftCfg

open Finset

variable {p : ℕ} {c : LiftCfg p}


theorem step_pos (hq0 : 0 ≤ c.q) (hqY : c.q ≤ c.L 1) (hD : ∀ i, 0 ≤ c.D i) (hq' : c.D 2 + c.D 1 < c.q')
    (hE3 : 3 ≤ c.E 0) (hDE : ∀ i, c.D i ≤ 2 * c.E 0) (σ m : ℤ) (hσ0 : 0 ≤ σ) (hσ : ∀ i j, i ≠ j → c.sigHi i j ≤ σ)
    (hm0 : 0 ≤ m) (hm : ∀ i, c.L i - c.q' ≤ m) :
    ∃ Y : Fin 3, ∃ M : ℤ, (Y = 1 ∨ Y = 2) ∧ M ≤ 2 * c.E 0 ∧ c.E 0 ≤ 2 * ((c.defic Y 0 M).card : ℤ) ∧
      ∃ g : ℤ, 1 ≤ g ∧ g ≤ 10 ∧ ∀ T : Fin 3, T ≠ Y → ∀ j : ℤ, 0 ≤ j →
        (Blocks.wcost (c.V T) (j * g) : ℤ) ≤
          (39 + j / (((c.defic Y 0 M).card : ℤ) - 1)) * (2 * (2 * c.E 0 + σ + m)) := by
  have hch := c.strip_charge hq0 hqY hD hq'
  have hQ : 0 ≤ c.q' := by have := hD 1; have := hD 2; omega
  have e : c.q' = c.L 0 + c.L 1 + c.L 2 - p - c.q := rfl
  have hmx : ∀ i, max 0 (c.L i - c.q') ≤ m := fun i => max_le hm0 (hm i)
  set B := 2 * c.E 0 + σ + m
  rcases le_total ((c.defic 2 0 (c.D 1)).card) ((c.defic 1 0 (c.D 2)).card) with hle | hle
  · -- source side `1`
    have hS : c.E 0 ≤ 2 * ((c.defic 1 0 (c.D 2)).card : ℤ) := by
      have : ((c.defic 2 0 (c.D 1)).card : ℤ) ≤ (c.defic 1 0 (c.D 2)).card := by exact_mod_cast hle
      omega
    have hB : ∀ u ∈ c.defic 1 0 (c.D 2), (Blocks.wcost (c.V 2) u : ℤ) ≤ B ∧
        (Blocks.wcost (c.V 0) u : ℤ) ≤ B := by
      intro u hu
      obtain ⟨huV, hu0, huM⟩ := defic_sub_V hu
      have h1 := hi_cost (X := 1) (Y := 2) (Z := 0) (by decide) (by decide) (by decide)
        (by rw [e]; ring) hQ huV
      have h2 := hi_cost (X := 1) (Y := 0) (Z := 2) (by decide) (by decide) (by decide)
        (by rw [e]; ring) hQ huV
      have := hσ 2 0 (by decide); have := hσ 0 2 (by decide); have := hmx 2; have := hmx 0; have := hDE 2
      constructor <;> omega
    obtain ⟨g, hg1, hg10, hj⟩ := step_two (Y := 1) (Z := 2) (X := 0) (c.D 2) (c.E 0) (by omega)
      (by omega) (hDE 2) (by omega) B (by omega) hB
    refine ⟨1, c.D 2, Or.inl rfl, hDE 2, hS, g, hg1, hg10, fun T hT j hj0 => ?_⟩
    fin_cases T
    · exact (hj j hj0).2
    · exact absurd rfl hT
    · exact (hj j hj0).1
  · -- source side `2`
    have hS : c.E 0 ≤ 2 * ((c.defic 2 0 (c.D 1)).card : ℤ) := by
      have : ((c.defic 1 0 (c.D 2)).card : ℤ) ≤ (c.defic 2 0 (c.D 1)).card := by exact_mod_cast hle
      omega
    have hB : ∀ u ∈ c.defic 2 0 (c.D 1), (Blocks.wcost (c.V 0) u : ℤ) ≤ B ∧
        (Blocks.wcost (c.V 1) u : ℤ) ≤ B := by
      intro u hu
      obtain ⟨huV, hu0, huM⟩ := defic_sub_V hu
      have h1 := hi_cost (X := 2) (Y := 0) (Z := 1) (by decide) (by decide) (by decide)
        (by rw [e]; ring) hQ huV
      have h2 := hi_cost (X := 2) (Y := 1) (Z := 0) (by decide) (by decide) (by decide)
        (by rw [e]; ring) hQ huV
      have := hσ 0 1 (by decide); have := hσ 1 0 (by decide); have := hmx 0; have := hmx 1; have := hDE 1
      constructor <;> omega
    obtain ⟨g, hg1, hg10, hj⟩ := step_two (Y := 2) (Z := 0) (X := 1) (c.D 1) (c.E 0) (by omega)
      (by omega) (hDE 1) (by omega) B (by omega) hB
    refine ⟨2, c.D 1, Or.inr rfl, hDE 1, hS, g, hg1, hg10, fun T hT j hj0 => ?_⟩
    fin_cases T
    · exact (hj j hj0).1
    · exact (hj j hj0).2
    · exact absurd rfl hT

/-- The common step for `q = −t < 0` (LIMITFORMS l.31–32 charge, SMOOTH l.44–47). -/
theorem step_neg (hq : c.q < 0) (hD : ∀ i, 0 ≤ c.D i) (hq' : c.D 2 + c.D 1 - 2 * c.q < c.q')
    (hE3 : 3 ≤ c.E 0) (hDE : ∀ i, c.D i ≤ 2 * c.E 0) (σ m : ℤ) (hσ0 : 0 ≤ σ) (hσ : ∀ i j, i ≠ j → c.sigHi i j ≤ σ)
    (hm0 : 0 ≤ m) (hm : ∀ i, c.L i - c.q' ≤ m) :
    ∃ Y : Fin 3, ∃ M : ℤ, (Y = 1 ∨ Y = 2) ∧ M ≤ 2 * c.E 0 - c.q - 1 ∧
      c.E 0 - c.q - 1 ≤ 2 * ((c.defic Y 0 M).card : ℤ) ∧
      ∃ g : ℤ, 1 ≤ g ∧ g ≤ 10 ∧ ∀ T : Fin 3, T ≠ Y → ∀ j : ℤ, 0 ≤ j →
        (Blocks.wcost (c.V T) (j * g) : ℤ) ≤
          (39 + j / (((c.defic Y 0 M).card : ℤ) - 1)) * (2 * (2 * c.E 0 - c.q - 1 + σ + m)) := by
  have hch := c.strip_charge_neg hq hD hq'
  have hQ : 0 ≤ c.q' := by have := hD 1; have := hD 2; omega
  have e : c.q' = c.L 0 + c.L 1 + c.L 2 - p - c.q := rfl
  have hmx : ∀ i, max 0 (c.L i - c.q') ≤ m := fun i => max_le hm0 (hm i)
  set B := 2 * c.E 0 - c.q - 1 + σ + m
  rcases le_total ((c.defic 2 0 (c.D 1 - c.q - 1)).card) ((c.defic 1 0 (c.D 2 - c.q - 1)).card) with hle | hle
  · have hS : c.E 0 - c.q - 1 ≤ 2 * ((c.defic 1 0 (c.D 2 - c.q - 1)).card : ℤ) := by
      have : ((c.defic 2 0 (c.D 1 - c.q - 1)).card : ℤ) ≤ (c.defic 1 0 (c.D 2 - c.q - 1)).card := by
        exact_mod_cast hle
      omega
    have hB : ∀ u ∈ c.defic 1 0 (c.D 2 - c.q - 1), (Blocks.wcost (c.V 2) u : ℤ) ≤ B ∧
        (Blocks.wcost (c.V 0) u : ℤ) ≤ B := by
      intro u hu
      obtain ⟨huV, hu0, huM⟩ := defic_sub_V hu
      have h1 := hi_cost (X := 1) (Y := 2) (Z := 0) (by decide) (by decide) (by decide)
        (by rw [e]; ring) hQ huV
      have h2 := hi_cost (X := 1) (Y := 0) (Z := 2) (by decide) (by decide) (by decide)
        (by rw [e]; ring) hQ huV
      have := hσ 2 0 (by decide); have := hσ 0 2 (by decide); have := hmx 2; have := hmx 0; have := hDE 2
      constructor <;> omega
    obtain ⟨g, hg1, hg10, hj⟩ := step_two (Y := 1) (Z := 2) (X := 0) (c.D 2 - c.q - 1) (c.E 0 - c.q - 1)
      (by omega) (by omega) (by have := hDE 2; omega) (by omega) B (by omega) hB
    refine ⟨1, c.D 2 - c.q - 1, Or.inl rfl, by have := hDE 2; omega, hS, g, hg1, hg10, fun T hT j hj0 => ?_⟩
    fin_cases T
    · exact (hj j hj0).2
    · exact absurd rfl hT
    · exact (hj j hj0).1
  · have hS : c.E 0 - c.q - 1 ≤ 2 * ((c.defic 2 0 (c.D 1 - c.q - 1)).card : ℤ) := by
      have : ((c.defic 1 0 (c.D 2 - c.q - 1)).card : ℤ) ≤ (c.defic 2 0 (c.D 1 - c.q - 1)).card := by
        exact_mod_cast hle
      omega
    have hB : ∀ u ∈ c.defic 2 0 (c.D 1 - c.q - 1), (Blocks.wcost (c.V 0) u : ℤ) ≤ B ∧
        (Blocks.wcost (c.V 1) u : ℤ) ≤ B := by
      intro u hu
      obtain ⟨huV, hu0, huM⟩ := defic_sub_V hu
      have h1 := hi_cost (X := 2) (Y := 0) (Z := 1) (by decide) (by decide) (by decide)
        (by rw [e]; ring) hQ huV
      have h2 := hi_cost (X := 2) (Y := 1) (Z := 0) (by decide) (by decide) (by decide)
        (by rw [e]; ring) hQ huV
      have := hσ 0 1 (by decide); have := hσ 1 0 (by decide); have := hmx 0; have := hmx 1; have := hDE 1
      constructor <;> omega
    obtain ⟨g, hg1, hg10, hj⟩ := step_two (Y := 2) (Z := 0) (X := 1) (c.D 1 - c.q - 1) (c.E 0 - c.q - 1)
      (by omega) (by omega) (by have := hDE 1; omega) (by omega) B (by omega) hB
    refine ⟨2, c.D 1 - c.q - 1, Or.inr rfl, by have := hDE 1; omega, hS, g, hg1, hg10, fun T hT j hj0 => ?_⟩
    fin_cases T
    · exact (hj j hj0).1
    · exact (hj j hj0).2
    · exact absurd rfl hT

end LiftCfg

end BridgePlan.HalfA


-- ===== StepAny =====

/-!
# Rotation and the step at the maximal `E` (any index)

`LiftCfg.rot` (`S_i ↦ S_{i+1}`, same `q`) preserves `r`, `P`, `q'` and shifts `E`, `D`, `defic`, `V`,
`σ_hi`; `step_any_pos`, `step_any_neg`: `step_pos`, `step_neg` with the charge at any index `X`.
-/

namespace BridgePlan.HalfA

namespace LiftCfg

open Finset

variable {p : ℕ} (c : LiftCfg p)


variable {c}

/-- `step_pos` with the charge at index `X`. -/
theorem step_any_pos (X : Fin 3) (hq0 : 0 ≤ c.q) (hqY : c.q ≤ c.L (X + 1)) (hD : ∀ i, 0 ≤ c.D i)
    (hq' : c.D (X + 2) + c.D (X + 1) < c.q') (hE3 : 3 ≤ c.E X) (hDE : ∀ i, c.D i ≤ 2 * c.E X) (σ m : ℤ)
    (hσ0 : 0 ≤ σ) (hσ : ∀ i j, i ≠ j → c.sigHi i j ≤ σ) (hm0 : 0 ≤ m) (hm : ∀ i, c.L i - c.q' ≤ m) :
    ∃ Y : Fin 3, ∃ M : ℤ, Y ≠ X ∧ M ≤ 2 * c.E X ∧ c.E X ≤ 2 * ((c.defic Y 0 M).card : ℤ) ∧
      ∃ g : ℤ, 1 ≤ g ∧ g ≤ 10 ∧ ∀ T : Fin 3, T ≠ Y → ∀ j : ℤ, 0 ≤ j →
        (Blocks.wcost (c.V T) (j * g) : ℤ) ≤
          (39 + j / (((c.defic Y 0 M).card : ℤ) - 1)) * (2 * (2 * c.E X + σ + m)) := by
  fin_cases X
  · obtain ⟨Y, M, hY, hM, h1, g, hg1, hg10, hT⟩ := step_pos hq0 hqY hD hq' hE3 hDE σ m hσ0 hσ hm0 hm
    exact ⟨Y, M, by rcases hY with rfl | rfl <;> decide, hM, h1, g, hg1, hg10, hT⟩
  · have := step_pos (c := c.rot) hq0 hqY (fun i => by rw [rot_D]; exact hD _)
      (by rw [rot_D, rot_D, rot_q']; exact hq') (by rw [rot_E]; exact hE3)
      (fun i => by rw [rot_D, rot_E]; exact hDE _) σ m hσ0 (fun i j hij => by rw [rot_sigHi]; exact hσ _ _ (fun h => hij (add_right_cancel h))) hm0
      (fun i => by rw [rot_q']; exact hm _)
    obtain ⟨Y, M, hY, hM, h1, g, hg1, hg10, hT⟩ := this
    rw [rot_E] at hM h1 hT
    refine ⟨Y + 1, M, by rcases hY with rfl | rfl <;> decide, hM, h1, g, hg1, hg10, fun T hTY j hj => ?_⟩
    have := hT (T - 1) (by intro h; apply hTY; rw [← h, sub_add_cancel]) j hj
    rwa [rot_V, sub_add_cancel] at this
  · have := step_pos (c := c.rot.rot) hq0 hqY (fun i => by rw [rot_D, rot_D]; exact hD _)
      (by rw [rot_D, rot_D, rot_D, rot_D, rot_q', rot_q']; exact hq')
      (by rw [rot_E, rot_E]; exact hE3)
      (fun i => by rw [rot_D, rot_D, rot_E, rot_E]; exact hDE _) σ m hσ0
      (fun i j hij => by rw [rot_sigHi, rot_sigHi]; exact hσ _ _ (fun h => hij (add_right_cancel (add_right_cancel h)))) hm0
      (fun i => by rw [rot_q', rot_q']; exact hm _)
    obtain ⟨Y, M, hY, hM, h1, g, hg1, hg10, hT⟩ := this
    rw [rot_E, rot_E] at hM h1 hT
    refine ⟨Y + 1 + 1, M, by rcases hY with rfl | rfl <;> decide, hM, h1, g, hg1, hg10, fun T hTY j hj => ?_⟩
    have := hT (T - 1 - 1) (by intro h; apply hTY; rw [← h, sub_add_cancel, sub_add_cancel]) j hj
    rwa [rot_V, rot_V, sub_add_cancel, sub_add_cancel] at this

/-- `step_neg` with the charge at index `X`. -/
theorem step_any_neg (X : Fin 3) (hq : c.q < 0) (hD : ∀ i, 0 ≤ c.D i)
    (hq' : c.D (X + 2) + c.D (X + 1) - 2 * c.q < c.q') (hE3 : 3 ≤ c.E X) (hDE : ∀ i, c.D i ≤ 2 * c.E X)
    (σ m : ℤ) (hσ0 : 0 ≤ σ) (hσ : ∀ i j, i ≠ j → c.sigHi i j ≤ σ) (hm0 : 0 ≤ m) (hm : ∀ i, c.L i - c.q' ≤ m) :
    ∃ Y : Fin 3, ∃ M : ℤ, Y ≠ X ∧ M ≤ 2 * c.E X - c.q - 1 ∧
      c.E X - c.q - 1 ≤ 2 * ((c.defic Y 0 M).card : ℤ) ∧
      ∃ g : ℤ, 1 ≤ g ∧ g ≤ 10 ∧ ∀ T : Fin 3, T ≠ Y → ∀ j : ℤ, 0 ≤ j →
        (Blocks.wcost (c.V T) (j * g) : ℤ) ≤
          (39 + j / (((c.defic Y 0 M).card : ℤ) - 1)) * (2 * (2 * c.E X - c.q - 1 + σ + m)) := by
  fin_cases X
  · obtain ⟨Y, M, hY, hM, h1, g, hg1, hg10, hT⟩ := step_neg hq hD hq' hE3 hDE σ m hσ0 hσ hm0 hm
    exact ⟨Y, M, by rcases hY with rfl | rfl <;> decide, hM, h1, g, hg1, hg10, hT⟩
  · have := step_neg (c := c.rot) hq (fun i => by rw [rot_D]; exact hD _)
      (by rw [rot_D, rot_D, rot_q']; exact hq') (by rw [rot_E]; exact hE3)
      (fun i => by rw [rot_D, rot_E]; exact hDE _) σ m hσ0 (fun i j hij => by rw [rot_sigHi]; exact hσ _ _ (fun h => hij (add_right_cancel h))) hm0
      (fun i => by rw [rot_q']; exact hm _)
    obtain ⟨Y, M, hY, hM, h1, g, hg1, hg10, hT⟩ := this
    rw [rot_E] at hM h1 hT
    refine ⟨Y + 1, M, by rcases hY with rfl | rfl <;> decide, hM, h1, g, hg1, hg10, fun T hTY j hj => ?_⟩
    have := hT (T - 1) (by intro h; apply hTY; rw [← h, sub_add_cancel]) j hj
    rwa [rot_V, sub_add_cancel] at this
  · have := step_neg (c := c.rot.rot) hq (fun i => by rw [rot_D, rot_D]; exact hD _)
      (by rw [rot_D, rot_D, rot_D, rot_D, rot_q', rot_q']; exact hq')
      (by rw [rot_E, rot_E]; exact hE3)
      (fun i => by rw [rot_D, rot_D, rot_E, rot_E]; exact hDE _) σ m hσ0
      (fun i j hij => by rw [rot_sigHi, rot_sigHi]; exact hσ _ _ (fun h => hij (add_right_cancel (add_right_cancel h)))) hm0
      (fun i => by rw [rot_q', rot_q']; exact hm _)
    obtain ⟨Y, M, hY, hM, h1, g, hg1, hg10, hT⟩ := this
    rw [rot_E, rot_E] at hM h1 hT
    refine ⟨Y + 1 + 1, M, by rcases hY with rfl | rfl <;> decide, hM, h1, g, hg1, hg10, fun T hTY j hj => ?_⟩
    have := hT (T - 1 - 1) (by intro h; apply hTY; rw [← h, sub_add_cancel, sub_add_cancel]) j hj
    rwa [rot_V, rot_V, sub_add_cancel, sub_add_cancel] at this


/-- **The step at one index** (TIPS (3); LIMITFORMS l.35–41): at the index `X` of the maximal `E`
(`E_X ≥ 3`, all `E_i ≥ 3 − E_X`, `D ≥ 0`, `D_i ≤ 2E_X`, `q'` beyond the charge strips), there are a
source side `Y ≠ X`, `1 ≤ g ≤ 10`, `K ≥ 1` with `E_X ≤ 6K` (resp. `E_X − q − 1 ≤ 6K` for `q < 0`) and
`wcost V_T (jg) ≤ (39 + j/K) · B` on both `T ≠ Y`, `B = 2(7E_X + 3 + 2|q|)`. -/
theorem index_step (X : Fin 3) (hD : ∀ i, 0 ≤ c.D i) (hE3 : 3 ≤ c.E X) (hEl : ∀ i, 3 - c.E X ≤ c.E i)
    (hDE : ∀ i, c.D i ≤ 2 * c.E X) (hqL : c.q ≤ c.L (X + 1))
    (hq' : c.D (X + 2) + c.D (X + 1) + 2 * |c.q| < c.q') :
    ∃ Y : Fin 3, Y ≠ X ∧ ∃ g K : ℤ, 1 ≤ g ∧ g ≤ 10 ∧ 1 ≤ K ∧ c.E X - c.q - 1 ≤ 6 * K ∧ c.E X ≤ 6 * K ∧
      K ≤ 2 * c.E X + |c.q| ∧ ∀ T : Fin 3, T ≠ Y → ∀ j : ℤ, 0 ≤ j →
        (Blocks.wcost (c.V T) (j * g) : ℤ) ≤ (39 + j / K) * (2 * (7 * c.E X + 3 + 2 * |c.q|)) := by
  have hq1 := le_abs_self c.q; have hq2 := neg_abs_le c.q
  set σ := 4 * c.E X + 2 + |c.q| + c.E X
  have hσ0 : 0 ≤ σ := by omega
  have hσ : ∀ i j, i ≠ j → c.sigHi i j ≤ σ := by
    intro i j hij
    -- `{i, j} = {Z+1, Z+2}` for the third index `Z`
    have key : ∀ Z : Fin 3, c.sigHi (Z + 1) (Z + 2) ≤ σ := by
      intro Z
      have := sigHi_le_all hD Z
      have h1 := hDE (Z + 1); have h2 := hDE (Z + 2); have h3 := hEl Z
      have : max 0 (-c.q - 1) ≤ |c.q| := max_le (abs_nonneg _) (by omega)
      omega
    have : (i = (i + 2) + 1 ∧ j = (i + 2) + 2) ∨ (j = (i + 1) + 1 ∧ i = (i + 1) + 2) := by
      fin_cases i <;> fin_cases j <;> simp_all <;> decide
    rcases this with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · have := key (i + 2); rw [← h2, ← h1] at this; exact this
    · have := key (i + 1); rw [← h1, ← h2] at this; rw [sigHi_symm]; exact this
  set m := max 0 c.q
  have hm : ∀ i, c.L i - c.q' ≤ m := fun i => by rw [margin_le]; have := hD i; exact le_trans (by omega) (le_max_right _ _)
  rcases le_or_gt 0 c.q with hq0 | hq0
  · obtain ⟨Y, M, hYX, hM, hS, g, hg1, hg10, hT⟩ := step_any_pos X hq0 hqL hD (by omega) hE3 hDE σ m hσ0 hσ
      (le_max_left _ _) hm
    have hc := defic_card_le (c := c) Y M
    have : max 0 (M + 1) ≤ 2 * c.E X + 1 := max_le (by omega) (by omega)
    refine ⟨Y, hYX, g, ((c.defic Y 0 M).card : ℤ) - 1, hg1, hg10, by omega, by omega, by omega, by omega,
      fun T hTY j hj => (hT T hTY j hj).trans ?_⟩
    have hj0 : 0 ≤ j / (((c.defic Y 0 M).card : ℤ) - 1) := Int.ediv_nonneg hj (by omega)
    have : 2 * (2 * c.E X + σ + m) ≤ 2 * (7 * c.E X + 3 + 2 * |c.q|) := by
      have : m ≤ |c.q| := max_le (abs_nonneg _) hq1
      omega
    nlinarith
  · have hm0 : m = 0 := max_eq_left hq0.le
    obtain ⟨Y, M, hYX, hM, hS, g, hg1, hg10, hT⟩ := step_any_neg X hq0 hD (by omega) hE3 hDE σ m hσ0 hσ
      (le_max_left _ _) hm
    have hc := defic_card_le (c := c) Y M
    have : max 0 (M + 1) ≤ 2 * c.E X + |c.q| + 1 := max_le (by omega) (by omega)
    refine ⟨Y, hYX, g, ((c.defic Y 0 M).card : ℤ) - 1, hg1, hg10, by omega, by omega, by omega, by omega,
      fun T hTY j hj => (hT T hTY j hj).trans ?_⟩
    have hj0 : 0 ≤ j / (((c.defic Y 0 M).card : ℤ) - 1) := Int.ediv_nonneg hj (by omega)
    have : 2 * (2 * c.E X - c.q - 1 + σ + m) ≤ 2 * (7 * c.E X + 3 + 2 * |c.q|) := by omega
    nlinarith

open scoped Pointwise in
/-- Three projection collisions of the pair `(i+1, i+2)` force `D_i ≥ 2` (TIPS l.13). -/
theorem D_ge_two (i : Fin 3)
    (h : 3 ≤ ((c.S (i + 1) + c.S (i + 2)).filter (fun s => s + (p : ℤ) ∈ c.S (i + 1) + c.S (i + 2))).card) :
    2 ≤ c.D i := by
  have hsub : (c.S (i + 1) + c.S (i + 2)).filter (fun s => s + (p : ℤ) ∈ c.S (i + 1) + c.S (i + 2)) ⊆
      Icc 0 (c.D i) := by
    intro s hs
    rw [mem_filter] at hs
    obtain ⟨hs1, hp⟩ := hs
    obtain ⟨y, hy, z, hz, rfl⟩ := mem_add.1 hs1
    obtain ⟨y', hy', z', hz', he⟩ := mem_add.1 hp
    have := c.sub _ y hy; have := c.sub _ z hz; have := c.sub _ y' hy'; have := c.sub _ z' hz'
    have hD := c.D_eq i
    exact mem_Icc.2 ⟨by omega, by omega⟩
  have := card_le_card hsub
  rw [Int.card_Icc] at this
  omega

/-- `max E ≥ 3` (TIPS l.13–15): some `D_i ≥ 2`, `D_i = E_{i+1} + E_{i+2} − 3 − e_i`, `e ≥ 0`. -/
theorem E_ge_three (he : ∀ j, 0 ≤ c.ee j) {i : Fin 3} (hD2 : 2 ≤ c.D i) : 3 ≤ c.maxE := by
  have h := c.D_from_E i
  have := he i
  have h1 : c.E (i + 1) ≤ c.maxE := by
    unfold maxE
    fin_cases i
    · exact le_trans (le_max_left _ _) (le_max_right _ _)
    · exact le_trans (le_max_right _ _) (le_max_right _ _)
    · exact le_max_left _ _
  have h2 : c.E (i + 2) ≤ c.maxE := by
    unfold maxE
    fin_cases i
    · exact le_trans (le_max_right _ _) (le_max_right _ _)
    · exact le_max_left _ _
    · exact le_trans (le_max_left _ _) (le_max_right _ _)
  omega

end LiftCfg

end BridgePlan.HalfA

