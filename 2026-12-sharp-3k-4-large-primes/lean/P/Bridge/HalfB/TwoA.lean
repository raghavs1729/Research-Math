import P.Bridge.HalfB.SepPop

/-!
# Block `HalfB`: Lemma w8b-twosides, the setting and the slack from clusters

w8b-s4.tex, Lemma w8b-twosides (beginning). At one index with the scale `w` of `Gap.lean`
(`Out.Good c w m`, `1000 m (w + W + 1) ≤ p`) and the cut `N = 8w + 16W + 16` (`Out.tsN`):
* `out_down`: below an outlier, by at most `w`, an element of the same side is again an outlier
  (the remark of Lemma w8b-oneside: no element of another range there);
* `out_int`: outliers and their windows of width `w` lie in the interior;
* `slack_clusters`: if `Y ≠ X` has outliers, `d_X ≥ h_X − 1` (the holes of `Y` in `J − H_X`, `J` the
  outliers of `Y`, are slack positions of the pair `(Y, Z)`; Cauchy–Davenport in `ℤ`).
-/

open Finset
open scoped Pointwise

namespace BridgePlan.HalfB

open LowDensity HalfAI

namespace Two

variable {p : ℕ}

/-- The setting of Lemma w8b-twosides at one index. -/
structure TS (c : LiftCfg p) (w : ℤ) (m : ℕ) : Prop where
  good : Out.Good c w m
  w0 : 0 ≤ w
  m1 : 1 ≤ m
  size : 1000 * (m : ℤ) * (w + c.W + 1) ≤ p

/-- `y` is an outlier of side `V`. -/
def IsOut (c : LiftCfg p) (w : ℤ) (V : Fin 3) (y : ℤ) : Prop :=
  y ∈ c.S V ∧ w < 4 * y - p ∧ w < c.L V - y

variable {c : LiftCfg p} {w : ℤ} {m : ℕ}

theorem TS.W1 (hT : TS c w m) : 1 ≤ c.W := LiftCfg.W_toConfig c ▸ c.toConfig.W_pos

theorem TS.mid (hT : TS c w m) {V : Fin 3} {y : ℤ} (hy : IsOut c w V y) : Out.Mid p m y := by
  rcases hT.good.cls V y hy.1 with h | h | h
  · have := hy.2.1; omega
  · have := hy.2.2; omega
  · exact h

/-- Linear consequences of the middle window and the size condition. -/
theorem TS.mid_lin (hT : TS c w m) {V : Fin 3} {y : ℤ} (hy : IsOut c w V y) :
    (p : ℤ) + 400 * (w + c.W + 1) ≤ 4 * y ∧ 2 * y + 200 * (w + c.W + 1) ≤ p := by
  obtain ⟨h1, h2⟩ := hT.mid hy
  have hs := hT.size
  have hm : (1 : ℤ) ≤ m := by exact_mod_cast hT.m1
  have hW := hT.W1; have hw := hT.w0
  constructor
  · -- `m (4y − p) ≥ 4p ≥ m · 400 (w + W + 1)`
    have : (m : ℤ) * (400 * (w + c.W + 1)) ≤ m * (4 * y - p) := by nlinarith
    have := le_of_mul_le_mul_left this (by omega : (0 : ℤ) < m)
    linarith
  · have : (m : ℤ) * (200 * (w + c.W + 1)) ≤ m * (p - 2 * y) := by nlinarith
    have := le_of_mul_le_mul_left this (by omega : (0 : ℤ) < m)
    linarith

/-- Below an outlier by at most `w`: the outlier inequalities persist. -/
theorem TS.out_down (hT : TS c w m) {V : Fin 3} {y j : ℤ} (hy : IsOut c w V y) (hj0 : 0 ≤ j)
    (hjw : j ≤ w) : w < 4 * (y - j) - p ∧ w < c.L V - (y - j) := by
  have := hT.mid_lin hy
  have hW := hT.W1
  exact ⟨by linarith, by linarith [hy.2.2]⟩

/-- Outliers and their windows of width `w` lie in the interior of the cut `N`. -/
theorem TS.out_int [PlanHyps] [Fact p.Prime] {A B C : Finset (ZMod p)} (h : Extremal A B C)
    (hl : c.IsLiftOf (side A B C)) (hT : TS c w m) {V : Fin 3} {y : ℤ} (hy : IsOut c w V y) :
    y ≤ c.L V - Out.tsN c w - 1 ∧ Out.tsN c w + 1 - c.toConfig.m V ≤ y - w := by
  have hlin := hT.mid_lin hy
  have hL := abs_le.1 (hT.good.hL V)
  have hq := abs_le.1 (hT.good.hq)
  have hD0 := D_nonneg h c hl V
  have hDW := D_le_W h c hl V
  have hKW : c.toConfig.W = c.W := LiftCfg.W_toConfig c
  rw [hKW] at hDW
  have hm : c.toConfig.m V = c.toConfig.D V - c.q := rfl
  have hW := hT.W1; have hw := hT.w0
  have := abs_nonneg c.q
  unfold Out.tsN
  constructor <;> linarith

/-- **Slack from clusters**: if `Y ≠ X` has outliers, `d_X ≥ h_X − 1`. -/
theorem TS.slack_clusters [PlanHyps] [Fact p.Prime] {A B C : Finset (ZMod p)} (h : Extremal A B C)
    (hl : c.IsLiftOf (side A B C)) (hT : TS c w m) {X Y Z : Fin 3} (hXY : X ≠ Y) (hYZ : Y ≠ Z)
    (hXZ : X ≠ Z) (hY : ∃ y, IsOut c w Y y) :
    c.toConfig.h (Out.tsN c w) X - 1 ≤ c.toConfig.d (Out.tsN c w) X := by
  classical
  set K := c.toConfig with hK
  set N := Out.tsN c w with hN
  obtain ⟨y0, hy0⟩ := hY
  set J := (c.S Y).filter (fun y => w < 4 * y - p ∧ w < c.L Y - y) with hJ
  have hJne : J.Nonempty := ⟨y0, mem_filter.2 ⟨hy0.1, hy0.2.1, hy0.2.2⟩⟩
  have hJout : ∀ y ∈ J, IsOut c w Y y := fun y hy => by
    obtain ⟨h1, h2, h3⟩ := mem_filter.1 hy; exact ⟨h1, h2, h3⟩
  set Hn := (K.H N X).image (fun v => -v) with hHn
  have hHnc : Hn.card = (K.H N X).card := card_image_of_injective _ neg_injective
  have hHne : Hn.Nonempty := ⟨-0, mem_image.2 ⟨0, Config.zero_mem_H (by
    unfold Out.tsN at hN; have := hT.w0; have := hT.W1; omega) X, rfl⟩⟩
  have hCD := cauchy_davenport_add_of_linearOrder_isCancelAdd hJne hHne
  -- the elements of `Y` in `J − H_X` are outliers
  have hsub : (J + Hn).filter (· ∈ c.S Y) ⊆ J := by
    intro u hu
    obtain ⟨huJ, huS⟩ := mem_filter.1 hu
    obtain ⟨y, hy, v', hv', rfl⟩ := mem_add.1 huJ
    obtain ⟨v, hv, rfl⟩ := mem_image.1 hv'
    have hvw := Out.H_le_w hT.m1 hT.good hT.w0 hT.size X hv
    have hv0 := Config.H_nonneg hv
    have := hT.out_down (hJout y hy) hv0 hvw
    exact mem_filter.2 ⟨huS, by simpa [sub_eq_add_neg] using this.1, by
      simpa [sub_eq_add_neg] using this.2⟩
  -- the holes are slack positions
  set Hl := (J + Hn).filter (· ∉ c.S Y) with hHl
  have hsplit := card_filter_add_card_filter_not (s := J + Hn) (fun u => u ∈ c.S Y)
  have hHlD : Hl.image (fun u => K.L Y - u) ⊆ K.Dset N Y Z := by
    intro x hx
    obtain ⟨u, hu, rfl⟩ := mem_image.1 hx
    obtain ⟨huJ, huS⟩ := mem_filter.1 hu
    obtain ⟨y, hy, v', hv', rfl⟩ := mem_add.1 huJ
    obtain ⟨v, hv, rfl⟩ := mem_image.1 hv'
    have hvw := Out.H_le_w hT.m1 hT.good hT.w0 hT.size X hv
    have hv0 := Config.H_nonneg hv
    have hyo := hJout y hy
    have hint := hT.out_int h hl hyo
    have hv1 : 1 ≤ v := by
      rcases eq_or_lt_of_le hv0 with e | e
      · exfalso; apply huS; rw [← e]; simpa using hyo.1
      · omega
    have := Config.slack_pos (K := K) hXY hYZ hXZ (v := y) (h := v) hyo.1 hint.1 hv1 (K.mem_H.1 hv).1
      (by linarith [hint.2]) (by rw [sub_eq_add_neg]; exact huS)
    simpa [sub_eq_add_neg] using this
  have hcard := card_le_card hHlD
  rw [card_image_of_injective _ (sub_right_injective)] at hcard
  have hcard' : (Hl.card : ℤ) ≤ (K.Dset N Y Z).card := by exact_mod_cast hcard
  rw [K.card_D N hXY hYZ hXZ] at hcard'
  have hJ' : (((J + Hn).filter (· ∈ c.S Y)).card : ℤ) ≤ J.card := by exact_mod_cast card_le_card hsub
  have hJ1 : 1 ≤ J.card := card_pos.2 hJne
  have : ((J + Hn).card : ℤ) + 1 ≥ J.card + Hn.card := by
    have : J.card + Hn.card ≤ (J + Hn).card + 1 := by omega
    exact_mod_cast this
  have hs' : (((J + Hn).filter (· ∈ c.S Y)).card : ℤ) + Hl.card = (J + Hn).card := by
    exact_mod_cast hsplit
  unfold Config.h
  rw [← hHnc]
  linarith

/-- With outliers on two sides, every side has a partner with outliers: `ε_X = d_X − h_X + 1 ≥ 0`. -/
theorem TS.eps_nonneg [PlanHyps] [Fact p.Prime] {A B C : Finset (ZMod p)} (h : Extremal A B C)
    (hl : c.IsLiftOf (side A B C)) (hT : TS c w m) {i j : Fin 3} (hij : i ≠ j)
    (hi : ∃ y, IsOut c w i y) (hj : ∃ y, IsOut c w j y) (X : Fin 3) :
    c.toConfig.h (Out.tsN c w) X - 1 ≤ c.toConfig.d (Out.tsN c w) X := by
  by_cases hXi : X = i
  · subst hXi
    obtain ⟨Z, hZ1, hZ2⟩ := Config.third3 X j
    exact hT.slack_clusters h hl hij (Ne.symm hZ2) (Ne.symm hZ1) hj
  · obtain ⟨Z, hZ1, hZ2⟩ := Config.third3 X i
    exact hT.slack_clusters h hl hXi (Ne.symm hZ2) (Ne.symm hZ1) hi

end Two

end BridgePlan.HalfB
