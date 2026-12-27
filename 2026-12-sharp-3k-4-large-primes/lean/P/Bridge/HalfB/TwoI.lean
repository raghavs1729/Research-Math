import P.Bridge.HalfB.TwoH

/-!
# Block `HalfB`: Lemma w8b-twosides, case (d): slack sets of clusters

For a side `Y` with outliers, `Jo Y` is the set of its outliers, `holes Y H` the holes of `Y` in
`Jo Y − H`, and `slackT Y H` their deficits. With `H = H_X` (`X ≠ Y`) these are slack positions of the
pair `(Y, Z)` (`slack_sub`), at least `h_X − 1` of them (`slack_card`); the elements of `Y` in
`Jo Y − H_X` are exactly `Jo Y` (`split`). This is the first paragraph of the proof of Lemma
w8b-twosides, kept as sets so that the case (d) can compare them.
-/

open Finset
open scoped Pointwise

namespace BridgePlan.HalfB

open LowDensity HalfAI

namespace Two

variable {p : ℕ} {c : LiftCfg p} {w : ℤ} {m : ℕ}

/-- The outliers of `Y`. -/
def Jo (c : LiftCfg p) (w : ℤ) (Y : Fin 3) : Finset ℤ :=
  (c.S Y).filter (fun y => w < 4 * y - p ∧ w < c.L Y - y)

/-- The holes of `Y` in `Jo Y − H`. -/
def holes (c : LiftCfg p) (w : ℤ) (Y : Fin 3) (H : Finset ℤ) : Finset ℤ :=
  (Jo c w Y + H.image (fun v => -v)).filter (· ∉ c.S Y)

/-- Their deficits. -/
def slackT (c : LiftCfg p) (w : ℤ) (Y : Fin 3) (H : Finset ℤ) : Finset ℤ :=
  (holes c w Y H).image (fun u => c.L Y - u)

theorem mem_Jo {Y : Fin 3} {y : ℤ} : y ∈ Jo c w Y ↔ IsOut c w Y y := by
  simp only [Jo, mem_filter, IsOut]

theorem card_slackT (Y : Fin 3) (H : Finset ℤ) : (slackT c w Y H).card = (holes c w Y H).card :=
  card_image_of_injective _ sub_right_injective

/-- An element of `Jo Y − H` with `H ⊆ [0, w]`: in the outlier region, and its deficit is interior. -/
theorem TS.mem_sub [PlanHyps] [Fact p.Prime] {A B C : Finset (ZMod p)} (h : Extremal A B C)
    (hl : c.IsLiftOf (side A B C)) (hT : TS c w m) {Y : Fin 3} {H : Finset ℤ}
    (hH : ∀ v ∈ H, 0 ≤ v ∧ v ≤ w) {u : ℤ} (hu : u ∈ Jo c w Y + H.image (fun v => -v)) :
    (w < 4 * u - p ∧ w < c.L Y - u) ∧ c.L Y - u ∈ c.toConfig.J (Out.tsN c w) := by
  obtain ⟨y, hy, v', hv', rfl⟩ := mem_add.1 hu
  obtain ⟨v, hv, rfl⟩ := mem_image.1 hv'
  have hyo := mem_Jo.1 hy
  obtain ⟨hv0, hvw⟩ := hH v hv
  have hreg := hT.out_down hyo hv0 hvw
  have hint := hT.out_int h hl hyo
  have hQ : c.toConfig.L Y + c.toConfig.m Y = c.toConfig.Qs := by
    have := c.toConfig.L_sub_Qs Y; linarith
  have hLY : c.toConfig.L Y = c.L Y := rfl
  refine ⟨by simpa [sub_eq_add_neg] using hreg, ?_⟩
  simp only [Config.J, mem_Icc]
  constructor <;> linarith [hint.1, hint.2]

/-- The elements of `Y` in `Jo Y − H` (`0 ∈ H ⊆ [0, w]`) are exactly `Jo Y`. -/
theorem TS.split [PlanHyps] [Fact p.Prime] {A B C : Finset (ZMod p)} (h : Extremal A B C)
    (hl : c.IsLiftOf (side A B C)) (hT : TS c w m) {Y : Fin 3} {H : Finset ℤ}
    (hH : ∀ v ∈ H, 0 ≤ v ∧ v ≤ w) (h0 : (0 : ℤ) ∈ H) :
    (Jo c w Y + H.image (fun v => -v)).filter (· ∈ c.S Y) = Jo c w Y := by
  ext u
  constructor
  · intro hu
    obtain ⟨hu1, hu2⟩ := mem_filter.1 hu
    exact mem_Jo.2 ⟨hu2, (hT.mem_sub h hl hH hu1).1⟩
  · intro hu
    exact mem_filter.2 ⟨mem_add.2 ⟨u, hu, -0, mem_image.2 ⟨0, h0, rfl⟩, by ring⟩, (mem_Jo.1 hu).1⟩

/-- **Slack from clusters, as sets**: `slackT Y H_X ⊆ Dset_{Y,Z}`. -/
theorem TS.slack_sub [PlanHyps] [Fact p.Prime] {A B C : Finset (ZMod p)} (h : Extremal A B C)
    (hl : c.IsLiftOf (side A B C)) (hT : TS c w m) {X Y Z : Fin 3} (hXY : X ≠ Y) (hYZ : Y ≠ Z)
    (hXZ : X ≠ Z) :
    slackT c w Y (c.toConfig.H (Out.tsN c w) X) ⊆ c.toConfig.Dset (Out.tsN c w) Y Z := by
  classical
  intro x hx
  obtain ⟨u, hu, rfl⟩ := mem_image.1 hx
  obtain ⟨huJ, huS⟩ := mem_filter.1 hu
  obtain ⟨y, hy, v', hv', rfl⟩ := mem_add.1 huJ
  obtain ⟨v, hv, rfl⟩ := mem_image.1 hv'
  have hvw := Out.H_le_w hT.m1 hT.good hT.w0 hT.size X hv
  have hv0 := Config.H_nonneg hv
  have hyo := mem_Jo.1 hy
  have hint := hT.out_int h hl hyo
  have hv1 : 1 ≤ v := by
    rcases eq_or_lt_of_le hv0 with e | e
    · exfalso; apply huS; rw [← e]; simpa using hyo.1
    · omega
  have := Config.slack_pos (K := c.toConfig) hXY hYZ hXZ (v := y) (h := v) hyo.1 hint.1 hv1 (c.toConfig.mem_H.1 hv).1
    (by linarith [hint.2]) (by rw [sub_eq_add_neg]; exact huS)
  have e : c.L Y - (y + -v) = c.toConfig.L Y - (y - v) := by rw [sub_eq_add_neg]; rfl
  rw [e]; exact this

/-- At least `h_X − 1` slack positions, and the count of `Jo Y − H_X`. -/
theorem TS.slack_card [PlanHyps] [Fact p.Prime] {A B C : Finset (ZMod p)} (h : Extremal A B C)
    (hl : c.IsLiftOf (side A B C)) (hT : TS c w m) {X Y : Fin 3} (hY : ∃ y, IsOut c w Y y) :
    ((Jo c w Y + (c.toConfig.H (Out.tsN c w) X).image (fun v => -v)).card : ℤ) =
        (Jo c w Y).card + (holes c w Y (c.toConfig.H (Out.tsN c w) X)).card ∧
      c.toConfig.h (Out.tsN c w) X - 1 ≤ (holes c w Y (c.toConfig.H (Out.tsN c w) X)).card := by
  classical
  set K := c.toConfig with hK
  set N := Out.tsN c w with hN
  obtain ⟨y0, hy0⟩ := hY
  have hJne : (Jo c w Y).Nonempty := ⟨y0, mem_Jo.2 hy0⟩
  have hHw : ∀ v ∈ K.H N X, 0 ≤ v ∧ v ≤ w := fun v hv =>
    ⟨Config.H_nonneg hv, Out.H_le_w hT.m1 hT.good hT.w0 hT.size X hv⟩
  have hN0 : 0 ≤ N := by have := hT.w0; have := hT.W1; simp only [hN, Out.tsN]; omega
  set Hn := (K.H N X).image (fun v => -v) with hHn
  have hHnc : Hn.card = (K.H N X).card := card_image_of_injective _ neg_injective
  have hHne : Hn.Nonempty := ⟨-0, mem_image.2 ⟨0, Config.zero_mem_H hN0 X, rfl⟩⟩
  have hCD := cauchy_davenport_add_of_linearOrder_isCancelAdd hJne hHne
  have hsp := hT.split (Y := Y) h hl hHw (Config.zero_mem_H hN0 X)
  have hsplit := card_filter_add_card_filter_not (s := Jo c w Y + Hn) (fun u => u ∈ c.S Y)
  rw [hsp] at hsplit
  have e1 : ((Jo c w Y + Hn).card : ℤ) = (Jo c w Y).card + (holes c w Y (K.H N X)).card := by
    unfold holes; rw [← hHn]; exact_mod_cast hsplit.symm
  refine ⟨e1, ?_⟩
  have : ((Jo c w Y + Hn).card : ℤ) + 1 ≥ (Jo c w Y).card + Hn.card := by
    have : (Jo c w Y).card + Hn.card ≤ (Jo c w Y + Hn).card + 1 := by omega
    exact_mod_cast this
  unfold Config.h
  rw [← hHnc]
  linarith

end Two

end BridgePlan.HalfB
