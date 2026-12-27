import P.Bridge.HalfA.Endpoint0
import P.Bridge.HalfA.ClassRefl
import P.Bridge.HalfA.Limit

-- ===== WindowCost =====

/-!
# ENDPOINT (E2): shift costs inside a reflection window (SMOOTH "two reflected shift estimates")

`upC V a Q` counts `v ∈ V`, `v ≥ 0`, `v + a ≤ Q`, `v + a ∉ V`; `downC V a Q` counts `v ∈ V`, `a ≤ v ≤ Q`,
`v − a ∉ V`. If `V` and `X` avoid `Q` and `V + a` avoids `Q − X`, the up-cost is at most the reflection slack.
Down-costs exceed up-costs by at most `a` (runs of difference `a` inside `[0, Q]`: each run start not in the
bottom `a` positions ends inside or in the top `a` positions).
-/

open Finset

namespace BridgePlan.HalfA

/-- Up-cost of the shift `+a` inside `[0, Q]`. -/
def upC (V : Finset ℤ) (a Q : ℤ) : ℕ := (V.filter (fun v => 0 ≤ v ∧ v + a ≤ Q ∧ v + a ∉ V)).card

/-- Down-cost of the shift `−a` inside `[0, Q]`. -/
def downC (V : Finset ℤ) (a Q : ℤ) : ℕ := (V.filter (fun v => a ≤ v ∧ v ≤ Q ∧ v - a ∉ V)).card

/-- **Up-cost ≤ slack**. -/
theorem upC_le_slack (V X : Finset ℤ) {a Q : ℤ} (hQ : 0 ≤ Q) (ha : 0 ≤ a) (hV : ∀ v ∈ V, 0 ≤ v)
    (hX : ∀ x ∈ X, 0 ≤ x) (hd : ∀ v ∈ V, ∀ x ∈ X, v + x ≠ Q) (hda : ∀ v ∈ V, ∀ x ∈ X, v + a + x ≠ Q) :
    (upC V a Q : ℤ) ≤ Q + 1 - ((V.filter (· ≤ Q)).card : ℤ) - ((X.filter (· ≤ Q)).card : ℤ) := by
  classical
  rw [slack_holes V X hQ hV hX hd]
  unfold upC
  have : (V.filter (fun v => 0 ≤ v ∧ v + a ≤ Q ∧ v + a ∉ V)).card ≤
      ((Icc 0 Q).filter (fun w => w ∉ V ∧ Q - w ∉ X)).card := by
    refine card_le_card_of_injOn (fun v => v + a) (fun v hv => ?_) (fun v _ w _ h => by simpa using h)
    simp only [coe_filter, Set.mem_setOf_eq, mem_Icc] at hv ⊢
    obtain ⟨hvV, h0, h1, h2⟩ := hv
    refine ⟨⟨by omega, h1⟩, h2, fun hx => hda v hvV (Q - (v + a)) hx (by ring)⟩
  exact_mod_cast this

/-- **Down-cost ≤ up-cost + a** inside `[0, Q]`. -/
theorem downC_le (V : Finset ℤ) {a Q : ℤ} (ha : 0 ≤ a) (hV : ∀ v ∈ V, 0 ≤ v) :
    (downC V a Q : ℤ) ≤ upC V a Q + a := by
  classical
  set A := V.filter (fun v => v ≤ Q)
  set B := A.filter (fun v => a ≤ v)
  set C := A.filter (fun v => v + a ≤ Q)
  set PB := B.filter (fun v => v - a ∈ V)
  set PC := C.filter (fun w => w + a ∈ V)
  have hdown : downC V a Q = (B.filter (fun v => v - a ∉ V)).card := by
    unfold downC; congr 1; ext v; simp only [B, A, mem_filter]; tauto
  have hup : upC V a Q = (C.filter (fun v => v + a ∉ V)).card := by
    unfold upC; congr 1; ext v; simp only [C, A, mem_filter]
    constructor
    · rintro ⟨hv, h0, h1, h2⟩; exact ⟨⟨⟨hv, by omega⟩, h1⟩, h2⟩
    · rintro ⟨⟨⟨hv, _⟩, h1⟩, h2⟩; exact ⟨hv, hV v hv, h1, h2⟩
  have hB := card_filter_add_card_filter_not (s := B) (fun v => v - a ∈ V)
  have hC := card_filter_add_card_filter_not (s := C) (fun v => v + a ∈ V)
  -- `PB ≅ PC` by `v ↦ v − a`
  have hPP : PB.card = PC.card := by
    have : PB.image (fun v => v - a) = PC := by
      ext w; simp only [PB, PC, B, C, A, mem_image, mem_filter]
      constructor
      · rintro ⟨v, ⟨⟨⟨hv, hvQ⟩, hav⟩, hva⟩, rfl⟩
        exact ⟨⟨⟨hva, by omega⟩, by omega⟩, by simpa using hv⟩
      · rintro ⟨⟨⟨hw, hwQ⟩, hwa⟩, hwa'⟩
        exact ⟨w + a, ⟨⟨⟨hwa', by omega⟩, by have := hV w hw; omega⟩, by simpa using hw⟩, by ring⟩
    rw [← this, card_image_of_injective _ (sub_left_injective)]
  -- `|B| ≤ |C| + a`
  have hBC : B ⊆ C ∪ Icc (Q - a + 1) Q := by
    intro v hv
    simp only [B, C, A, mem_filter, mem_union, mem_Icc] at hv ⊢
    by_cases h : v + a ≤ Q
    · left; exact ⟨hv.1, h⟩
    · right; omega
  have hcard := (card_le_card hBC).trans (card_union_le _ _)
  rw [Int.card_Icc] at hcard
  have : ((Q + 1 - (Q - a + 1)).toNat : ℤ) = a := by rw [show Q + 1 - (Q - a + 1) = a by ring]; exact Int.toNat_of_nonneg ha
  rw [hdown, hup]
  have hB' : (B.filter (fun v => v - a ∉ V)).card + PB.card = B.card := by
    rw [add_comm]; exact hB
  have hC' : (C.filter (fun v => v + a ∉ V)).card + PC.card = C.card := by
    rw [add_comm]; exact hC
  omega

-- ===== DifferenceCost =====

/-- Windowed cost of a shift `s` of either sign. -/
def winC (V : Finset ℤ) (s Q : ℤ) : ℕ := (V.filter (fun v => 0 ≤ v ∧ 0 ≤ v + s ∧ v + s ≤ Q ∧ v + s ∉ V)).card

theorem winC_sub (V : Finset ℤ) {a b Q : ℤ} (hb : 0 ≤ b) :
    winC V (a - b) Q ≤ upC V a (Q + b) + downC V b (Q + b) := by
  classical
  unfold winC upC downC
  set F := V.filter (fun v => 0 ≤ v ∧ 0 ≤ v + (a - b) ∧ v + (a - b) ≤ Q ∧ v + (a - b) ∉ V)
  have hsplit := card_filter_add_card_filter_not (s := F) (fun v => v + a ∈ V)
  have h1 : (F.filter (fun v => ¬ v + a ∈ V)).card ≤
      (V.filter (fun v => 0 ≤ v ∧ v + a ≤ Q + b ∧ v + a ∉ V)).card := by
    apply card_le_card; intro v hv
    simp only [F, mem_filter] at hv ⊢
    obtain ⟨⟨hvV, h0, h1, h2, h3⟩, h4⟩ := hv
    exact ⟨hvV, h0, by omega, h4⟩
  have h2 : (F.filter (fun v => v + a ∈ V)).card ≤ (V.filter (fun v => b ≤ v ∧ v ≤ Q + b ∧ v - b ∉ V)).card := by
    refine card_le_card_of_injOn (fun v => v + a) (fun v hv => ?_) (fun v _ w _ h => by simpa using h)
    simp only [F, coe_filter, Set.mem_setOf_eq, mem_filter] at hv ⊢
    obtain ⟨⟨hvV, h0, h1, h2, h3⟩, h4⟩ := hv
    refine ⟨h4, by omega, by omega, ?_⟩
    rw [show v + a - b = v + (a - b) by ring]; exact h3
  omega

theorem upC_window (V : Finset ℤ) {a Q b : ℤ} (hb : 0 ≤ b) : (upC V a (Q + b) : ℤ) ≤ upC V a Q + b := by
  classical
  unfold upC
  have hsub : V.filter (fun v => 0 ≤ v ∧ v + a ≤ Q + b ∧ v + a ∉ V) ⊆
      V.filter (fun v => 0 ≤ v ∧ v + a ≤ Q ∧ v + a ∉ V) ∪
        (V.filter (fun v => Q < v + a ∧ v + a ≤ Q + b)) := by
    intro v hv
    simp only [mem_filter, mem_union] at hv ⊢
    by_cases h : v + a ≤ Q
    · left; exact ⟨hv.1, hv.2.1, h, hv.2.2.2⟩
    · right; exact ⟨hv.1, by omega, hv.2.2.1⟩
  have h2 : (V.filter (fun v => Q < v + a ∧ v + a ≤ Q + b)).card ≤ (Icc (Q + 1) (Q + b)).card :=
    card_le_card_of_injOn (fun v => v + a) (fun v hv => by
      simp only [coe_filter, Set.mem_setOf_eq, coe_Icc, Set.mem_Icc] at hv ⊢; omega)
      (fun v _ w _ h => by simpa using h)
  rw [Int.card_Icc] at h2
  have := (card_le_card hsub).trans (card_union_le _ _)
  have e : ((Q + b + 1 - (Q + 1)).toNat : ℤ) = b := by rw [show Q + b + 1 - (Q + 1) = b by ring]; exact Int.toNat_of_nonneg hb
  omega

theorem downC_window (V : Finset ℤ) {a Q b : ℤ} (hb : 0 ≤ b) : (downC V a (Q + b) : ℤ) ≤ downC V a Q + b := by
  classical
  unfold downC
  have hsub : V.filter (fun v => a ≤ v ∧ v ≤ Q + b ∧ v - a ∉ V) ⊆
      V.filter (fun v => a ≤ v ∧ v ≤ Q ∧ v - a ∉ V) ∪ (V.filter (fun v => Q < v ∧ v ≤ Q + b)) := by
    intro v hv
    simp only [mem_filter, mem_union] at hv ⊢
    by_cases h : v ≤ Q
    · left; exact ⟨hv.1, hv.2.1, h, hv.2.2.2⟩
    · right; exact ⟨hv.1, by omega, hv.2.2.1⟩
  have h2 : (V.filter (fun v => Q < v ∧ v ≤ Q + b)).card ≤ (Icc (Q + 1) (Q + b)).card :=
    card_le_card fun v hv => by simp only [mem_filter, mem_Icc] at hv ⊢; omega
  rw [Int.card_Icc] at h2
  have := (card_le_card hsub).trans (card_union_le _ _)
  have e : ((Q + b + 1 - (Q + 1)).toNat : ℤ) = b := by rw [show Q + b + 1 - (Q + 1) = b by ring]; exact Int.toNat_of_nonneg hb
  omega

/-- **Global cost from two windows**: `S ⊆ [0, L]`, low window `[0, q]`, high window `[L − Q', L]`
(reflected: `[0, Q']` in `L − S`), overlapping (`L − Q' ≤ q + 1`). -/
theorem wcost_le_windows (S : Finset ℤ) {L q Q' s : ℤ} (hS : ∀ y ∈ S, 0 ≤ y ∧ y ≤ L) (hs : 0 ≤ s)
    (hcov : L - Q' ≤ q + 1) :
    (Blocks.wcost S s : ℤ) ≤ winC S s q + winC (S.image (fun y => L - y)) (-s) Q' + 2 * s := by
  classical
  rw [Blocks.wcost_eq]
  set G := S.filter (fun y => y + s ∉ S)
  set V := S.image (fun y => L - y)
  have hsub : G ⊆ (G.filter (fun y => y + s ≤ q)) ∪ (G.filter (fun y => q < y + s ∧ y + s ≤ L ∧ L - Q' ≤ y)) ∪
      (G.filter (fun y => y < L - Q' ∧ q < y + s)) ∪ (G.filter (fun y => L < y + s)) := by
    intro y hy
    simp only [mem_union, mem_filter]
    by_cases h1 : y + s ≤ q
    · left; left; left; exact ⟨hy, h1⟩
    · by_cases h2 : L < y + s
      · right; exact ⟨hy, h2⟩
      · by_cases h3 : L - Q' ≤ y
        · left; left; right; exact ⟨hy, by omega, by omega, h3⟩
        · left; right; exact ⟨hy, by omega, by omega⟩
  have c1 : (G.filter (fun y => y + s ≤ q)).card ≤ winC S s q := by
    unfold winC; apply card_le_card; intro y hy
    simp only [G, mem_filter] at hy ⊢
    have := (hS y hy.1.1).1
    exact ⟨hy.1.1, this, by omega, hy.2, hy.1.2⟩
  have c2 : (G.filter (fun y => q < y + s ∧ y + s ≤ L ∧ L - Q' ≤ y)).card ≤ winC V (-s) Q' := by
    unfold winC
    refine card_le_card_of_injOn (fun y => L - y) (fun y hy => ?_) (fun y _ w _ h => by simp only at h; linarith)
    simp only [G, coe_filter, Set.mem_setOf_eq, mem_filter] at hy ⊢
    obtain ⟨⟨hyS, hns⟩, h1, h2, h3⟩ := hy
    have := hS y hyS
    refine ⟨mem_image.2 ⟨y, hyS, rfl⟩, by omega, by omega, by omega, fun hm => hns ?_⟩
    obtain ⟨y', hy', he⟩ := mem_image.1 hm
    rw [show y + s = y' by omega]; exact hy'
  have c3 : (G.filter (fun y => y < L - Q' ∧ q < y + s)).card ≤ (Icc (q - s + 1) (L - Q' - 1)).card :=
    card_le_card fun y hy => by simp only [G, mem_filter, mem_Icc] at hy ⊢; omega
  have c4 : (G.filter (fun y => L < y + s)).card ≤ (Icc (L - s + 1) L).card :=
    card_le_card fun y hy => by
      simp only [G, mem_filter, mem_Icc] at hy ⊢; have := hS y hy.1.1; omega
  rw [Int.card_Icc] at c3 c4
  have hc := (card_le_card hsub).trans ((card_union_le _ _).trans (Nat.add_le_add_right
    ((card_union_le _ _).trans (Nat.add_le_add_right (card_union_le _ _) _)) _))
  have e3 : ((L - Q' - 1 + 1 - (q - s + 1)).toNat : ℤ) ≤ s := by
    have := Int.toNat_eq_max (L - Q' - 1 + 1 - (q - s + 1)); omega
  have e4 : ((L + 1 - (L - s + 1)).toNat : ℤ) = s := by rw [show L + 1 - (L - s + 1) = s by ring]; exact Int.toNat_of_nonneg hs
  have : (G.card : ℤ) ≤ (G.filter (fun y => y + s ≤ q)).card +
      (G.filter (fun y => q < y + s ∧ y + s ≤ L ∧ L - Q' ≤ y)).card +
      (G.filter (fun y => y < L - Q' ∧ q < y + s)).card + (G.filter (fun y => L < y + s)).card := by
    exact_mod_cast hc
  omega

-- ===== InteriorDiffCost =====

namespace LiftCfg

variable {p : ℕ} {c : LiftCfg p}

theorem q'_perm {X Y Z : Fin 3} (hXY : X ≠ Y) (hXZ : X ≠ Z) (hYZ : Y ≠ Z) :
    c.q' = c.L X + c.L Y + c.L Z - p - c.q := by
  unfold LiftCfg.q' LiftCfg.P
  fin_cases X <;> fin_cases Y <;> fin_cases Z <;> simp_all <;> ring

theorem avoid_three {T U Z : Fin 3} (hTU : T ≠ U) (hTZ : T ≠ Z) (hUZ : U ≠ Z) {y x z : ℤ} (hy : y ∈ c.S T)
    (hx : x ∈ c.S U) (hz : z ∈ c.S Z) : y + z + x ≠ c.q := by
  intro h
  have h0 : ∀ x0 ∈ c.S 0, ∀ x1 ∈ c.S 1, ∀ x2 ∈ c.S 2, x0 + x1 + x2 = c.q → False := fun x0 h0 x1 h1 x2 h2 he =>
    c.avoid x0 h0 x1 h1 x2 h2 (by rw [he, sub_self]; exact dvd_zero _)
  fin_cases T <;> fin_cases U <;> fin_cases Z
  all_goals first
    | exact absurd rfl hTU
    | exact absurd rfl hTZ
    | exact absurd rfl hUZ
    | exact h0 y hy x hx z hz (by omega)
    | exact h0 y hy z hz x hx (by omega)
    | exact h0 x hx y hy z hz (by omega)
    | exact h0 x hx z hz y hy (by omega)
    | exact h0 z hz y hy x hx (by omega)
    | exact h0 z hz x hx y hy (by omega)

/-- **Cheap differences in the interior** (ENDPOINT l.31; SMOOTH): for `t, t'` low points of `Z` in `[0, D]`
whose complements `D − t, D − t'` are high deficits of `Z`, the shift `t − t'` costs on a side `T ≠ Z` at most
`2σ_lo + 2σ_hi + 8D` (reflection against the third side `U`), when both ends are nonnegative and the two
windows cover `T`. -/
theorem diff_cost_le (hq0 : 0 ≤ c.q) (hq'0 : 0 ≤ c.q') {T U Z : Fin 3} (hTU : T ≠ U) (hTZ : T ≠ Z) (hUZ : U ≠ Z)
    {D t t' : ℤ} (ht : t ∈ c.S Z) (ht0 : 0 ≤ t) (htD : t ≤ D) (hu : D - t ∈ c.V Z)
    (ht' : t' ∈ c.S Z) (ht'0 : 0 ≤ t') (ht'D : t' ≤ D) (hu' : D - t' ∈ c.V Z) (htt : t' ≤ t)
    (hcov : c.L T - c.q' ≤ c.q + 1) :
    (Blocks.wcost (c.S T) (t - t') : ℤ) ≤ 2 * c.sigLo T U + 2 * c.sigHi T U + 8 * D := by
  have hSnn : ∀ y ∈ c.S T, 0 ≤ y := fun y hy => (c.sub T y hy).1
  have hUnn : ∀ y ∈ c.S U, 0 ≤ y := fun y hy => (c.sub U y hy).1
  have hVTnn : ∀ v ∈ c.V T, 0 ≤ v := fun v hv => (V_range hv).1
  have hVUnn : ∀ v ∈ c.V U, 0 ≤ v := fun v hv => (V_range hv).1
  have hw := wcost_le_windows (c.S T) (L := c.L T) (q := c.q) (Q' := c.q') (fun y hy => c.sub T y hy)
    (show 0 ≤ t - t' by omega) hcov
  have hVdef : (c.S T).image (fun y => c.L T - y) = c.V T := rfl
  rw [hVdef] at hw
  -- the low window
  have l1 := winC_sub (c.S T) (a := t) (b := t') (Q := c.q) ht'0
  have l2 := upC_window (c.S T) (a := t) (Q := c.q) ht'0
  have l3 := downC_window (c.S T) (a := t') (Q := c.q) ht'0
  have l4 := downC_le (c.S T) (a := t') (Q := c.q) ht'0 hSnn
  have hlo : ∀ a ∈ c.S Z, 0 ≤ a → (upC (c.S T) a c.q : ℤ) ≤ c.sigLo T U := by
    intro a ha ha0
    exact upC_le_slack (c.S T) (c.S U) hq0 ha0 hSnn hUnn (fun y hy x hx => avoid_two hTU hy hx)
      (fun y hy x hx => avoid_three hTU hTZ hUZ hy hx ha)
  have l5 := hlo t ht ht0
  have l6 := hlo t' ht' ht'0
  -- the high window
  have e : -(t - t') = (D - t) - (D - t') := by ring
  rw [e] at hw
  have h1 := winC_sub (c.V T) (a := D - t) (b := D - t') (Q := c.q') (by omega)
  have h2 := upC_window (c.V T) (a := D - t) (Q := c.q') (show 0 ≤ D - t' by omega)
  have h3 := downC_window (c.V T) (a := D - t') (Q := c.q') (show 0 ≤ D - t' by omega)
  have h4 := downC_le (c.V T) (a := D - t') (Q := c.q') (by omega) hVTnn
  have hhi : ∀ u ∈ c.V Z, 0 ≤ u → (upC (c.V T) u c.q' : ℤ) ≤ c.sigHi T U := by
    intro u hu hu0
    exact upC_le_slack (c.V T) (c.V U) hq'0 hu0 hVTnn hVUnn
      (fun y hy x hx => by
        have := c.hi_avoid (X := Z) (Y := T) (Z := U) (Ne.symm hTZ) (Ne.symm hUZ) hTU (q'_perm (Ne.symm hTZ)
          (Ne.symm hUZ) hTU) (zero_mem_V Z) hy hx
        simpa using this)
      (fun y hy x hx => c.hi_avoid (X := Z) (Y := T) (Z := U) (Ne.symm hTZ) (Ne.symm hUZ) hTU
        (q'_perm (Ne.symm hTZ) (Ne.symm hUZ) hTU) hu hy hx)
  have h5 := hhi (D - t) hu (by omega)
  have h6 := hhi (D - t') hu' (by omega)
  unfold sigLo at l5 l6 ⊢
  unfold sigHi at h5 h6 ⊢
  omega

end LiftCfg

-- ===== ChargeTwo =====

namespace LiftCfg

variable {p : ℕ} {c : LiftCfg p}

/-- The charge set `S_{XZ}` for `X = 0`, `Z` the side of the strip partner: low points `t ∈ [0, D]` of `Z`
with `D − t` a high deficit of `Z`. -/
def chS (c : LiftCfg p) (Z : Fin 3) (D : ℤ) : Finset ℤ :=
  (Icc 0 D).filter (fun t => t ∈ c.S Z ∧ D - t ∈ c.V Z)

/-- **TIPS (2)** for long ends (ENDPOINT l.24; TIPS l.27–29): `E₀ ≤ |S₀₁| + |S₀₂|` when `q, q' > D₁ + D₂`. -/
theorem charge_two0 (hD1 : 0 ≤ c.D 1) (hD2 : 0 ≤ c.D 2) (hq : c.D 1 + c.D 2 < c.q) (hq' : c.D 1 + c.D 2 < c.q') :
    c.E 0 ≤ ((c.chS 2 (c.D 1)).card : ℤ) + (c.chS 1 (c.D 2)).card := by
  classical
  have h1 := c.tips_one hD1 hD2
  have hq0 : 0 ≤ c.q := by omega
  have hq'0 : 0 ≤ c.q' := by omega
  set D1 := c.D 1
  set D2 := c.D 2
  -- strip holes of side 1 indexed by `t ∈ [0, D1]`, of side 2 by `t ∈ [0, D2]`
  set H1 := (Icc 0 D1).filter (fun t => c.q - t ∉ c.S 1)
  set H2 := (Icc 0 D2).filter (fun t => c.q - t ∉ c.S 2)
  have hH1 : (holes (c.S 1) (c.q - D1) c.q) = H1.card := by
    unfold holes
    have : (Icc (c.q - D1) c.q).filter (· ∉ c.S 1) = H1.image (fun t => c.q - t) := by
      ext w; simp only [H1, mem_filter, mem_Icc, mem_image]
      constructor
      · rintro ⟨⟨h1, h2⟩, h3⟩; exact ⟨c.q - w, ⟨⟨by omega, by omega⟩, by simpa using h3⟩, by ring⟩
      · rintro ⟨t, ⟨⟨h1, h2⟩, h3⟩, rfl⟩; exact ⟨⟨by omega, by omega⟩, h3⟩
    rw [this, card_image_of_injective _ (sub_right_injective)]
  have hH2 : (holes (c.S 2) (c.q - D2) c.q) = H2.card := by
    unfold holes
    have : (Icc (c.q - D2) c.q).filter (· ∉ c.S 2) = H2.image (fun t => c.q - t) := by
      ext w; simp only [H2, mem_filter, mem_Icc, mem_image]
      constructor
      · rintro ⟨⟨h1, h2⟩, h3⟩; exact ⟨c.q - w, ⟨⟨by omega, by omega⟩, by simpa using h3⟩, by ring⟩
      · rintro ⟨t, ⟨⟨h1, h2⟩, h3⟩, rfl⟩; exact ⟨⟨by omega, by omega⟩, h3⟩
    rw [this, card_image_of_injective _ (sub_right_injective)]
  rw [hH1, hH2] at h1
  -- splitting the strip holes
  set A1 := H1.filter (fun t => t ∉ c.S 2)
  set A2 := H1.filter (fun t => t ∈ c.S 2 ∧ D1 - t ∉ c.V 2)
  set A3 := H1.filter (fun t => t ∈ c.S 2 ∧ D1 - t ∈ c.V 2)
  set B1 := H2.filter (fun t => t ∉ c.S 1)
  set B2 := H2.filter (fun t => t ∈ c.S 1 ∧ D2 - t ∉ c.V 1)
  set B3 := H2.filter (fun t => t ∈ c.S 1 ∧ D2 - t ∈ c.V 1)
  have hsplit1 : H1.card ≤ A1.card + A2.card + A3.card := by
    have : H1 ⊆ A1 ∪ A2 ∪ A3 := by
      intro t ht; simp only [A1, A2, A3, mem_union, mem_filter]; tauto
    exact (card_le_card this).trans ((card_union_le _ _).trans (Nat.add_le_add_right (card_union_le _ _) _))
  have hsplit2 : H2.card ≤ B1.card + B2.card + B3.card := by
    have : H2 ⊆ B1 ∪ B2 ∪ B3 := by
      intro t ht; simp only [B1, B2, B3, mem_union, mem_filter]; tauto
    exact (card_le_card this).trans ((card_union_le _ _).trans (Nat.add_le_add_right (card_union_le _ _) _))
  have hA3 : A3.card ≤ (c.chS 2 D1).card := card_le_card fun t ht => by
    simp only [A3, H1, chS, mem_filter, mem_Icc] at ht ⊢; exact ⟨ht.1.1, ht.2⟩
  have hB3 : B3.card ≤ (c.chS 1 D2).card := card_le_card fun t ht => by
    simp only [B3, H2, chS, mem_filter, mem_Icc] at ht ⊢; exact ⟨ht.1.1, ht.2⟩
  -- low holes: `A1` at `q − t`, `B1` at `t`
  have hlow : A1.card + B1.card ≤ c.sigma0 := by
    have hsl := slack_holes (c.S 1) (c.S 2) hq0 (fun y hy => (c.sub 1 y hy).1) (fun z hz => (c.sub 2 z hz).1)
      (fun y hy z hz => c.avoid_low hy hz)
    have hdisj : Disjoint (A1.image (fun t => c.q - t)) B1 := by
      rw [disjoint_left]; intro w hw hwB
      obtain ⟨t, ht, rfl⟩ := mem_image.1 hw
      simp only [A1, B1, H1, H2, mem_filter, mem_Icc] at ht hwB; omega
    have hsub : A1.image (fun t => c.q - t) ∪ B1 ⊆ (Icc 0 c.q).filter (fun w => w ∉ c.S 1 ∧ c.q - w ∉ c.S 2) := by
      intro w hw
      rcases mem_union.1 hw with hw | hw
      · obtain ⟨t, ht, rfl⟩ := mem_image.1 hw
        simp only [A1, H1, mem_filter, mem_Icc] at ht ⊢
        exact ⟨⟨by omega, by omega⟩, ht.1.2, by simpa using ht.2⟩
      · simp only [B1, H2, mem_filter, mem_Icc] at hw ⊢
        exact ⟨⟨by omega, by omega⟩, hw.2, hw.1.2⟩
    have := card_le_card hsub
    rw [card_union_of_disjoint hdisj, card_image_of_injective _ (sub_right_injective)] at this
    unfold sigma0; unfold sigma0 at hsl
    have : ((A1.card + B1.card : ℕ) : ℤ) ≤ ((Icc 0 c.q).filter (fun w => w ∉ c.S 1 ∧ c.q - w ∉ c.S 2)).card := by
      exact_mod_cast this
    push_cast at this; linarith
  -- high holes: `A2` at `q' − D1 + t` (in `V_1`), `B2` at `D2 − t`
  have hhigh : A2.card + B2.card ≤ c.sigma1 := by
    have hsl := slack_holes (c.V 1) (c.V 2) hq'0 (fun v hv => (V_range hv).1) (fun v hv => (V_range hv).1)
      (fun y hy z hz => by
        have := c.hi_avoid (X := 0) (Y := 1) (Z := 2) (by decide) (by decide) (by decide)
          (q'_perm (by decide) (by decide) (by decide)) (zero_mem_V 0) hy hz
        simpa using this)
    have hm1 : c.L 1 - c.q' = c.q - D1 := c.margin_le 1
    have hm2 : c.L 2 - c.q' = c.q - D2 := c.margin_le 2
    have hdisj : Disjoint (A2.image (fun t => c.q' - D1 + t)) (B2.image (fun t => D2 - t)) := by
      rw [disjoint_left]; intro w hw hwB
      obtain ⟨t, ht, rfl⟩ := mem_image.1 hw
      obtain ⟨t', ht', he⟩ := mem_image.1 hwB
      simp only [A2, B2, H1, H2, mem_filter, mem_Icc] at ht ht'; omega
    have hsub : A2.image (fun t => c.q' - D1 + t) ∪ B2.image (fun t => D2 - t) ⊆
        (Icc 0 c.q').filter (fun w => w ∉ c.V 1 ∧ c.q' - w ∉ c.V 2) := by
      intro w hw
      rcases mem_union.1 hw with hw | hw
      · obtain ⟨t, ht, rfl⟩ := mem_image.1 hw
        simp only [A2, H1, mem_filter, mem_Icc] at ht ⊢
        refine ⟨⟨by omega, by omega⟩, fun hv => ht.1.2 ?_, by
          rw [show c.q' - (c.q' - D1 + t) = D1 - t by ring]; exact ht.2.2⟩
        obtain ⟨x, hx, hxe⟩ := mem_V.1 hv
        rw [show c.q - t = x by omega]; exact hx
      · obtain ⟨t, ht, rfl⟩ := mem_image.1 hw
        simp only [B2, H2, mem_filter, mem_Icc] at ht ⊢
        refine ⟨⟨by omega, by omega⟩, ht.2.2, fun hv => ht.1.2 ?_⟩
        obtain ⟨x, hx, hxe⟩ := mem_V.1 hv
        rw [show c.q - t = x by omega]; exact hx
    have := card_le_card hsub
    rw [card_union_of_disjoint hdisj, card_image_of_injective _ (add_right_injective _),
      card_image_of_injective _ (sub_right_injective)] at this
    rw [← sigHi12]; unfold sigHi
    have hc1 : ((c.V 1).filter (· ≤ c.q')).card = ((c.V 1).filter (· ≤ c.q')).card := rfl
    have : ((A2.card + B2.card : ℕ) : ℤ) ≤ ((Icc 0 c.q').filter (fun w => w ∉ c.V 1 ∧ c.q' - w ∉ c.V 2)).card := by
      exact_mod_cast this
    push_cast at this; linarith
  have : (H1.card : ℤ) + H2.card ≤ A1.card + A2.card + A3.card + (B1.card + B2.card + B3.card) := by
    exact_mod_cast Nat.add_le_add hsplit1 hsplit2
  have : (A3.card : ℤ) ≤ (c.chS 2 D1).card := by exact_mod_cast hA3
  have : (B3.card : ℤ) ≤ (c.chS 1 D2).card := by exact_mod_cast hB3
  linarith

end LiftCfg

-- ===== InteriorStep =====

open scoped Pointwise

namespace LiftCfg

variable {p : ℕ} {c : LiftCfg p}

theorem sigLo_symm (Y Z : Fin 3) : c.sigLo Y Z = c.sigLo Z Y := by unfold sigLo; ring

theorem sigHi_nonneg (hq'0 : 0 ≤ c.q') {Y Z : Fin 3} (hYZ : Y ≠ Z) : 0 ≤ c.sigHi Y Z := by
  obtain ⟨X, hXY, hXZ⟩ : ∃ X, X ≠ Y ∧ X ≠ Z := by fin_cases Y <;> fin_cases Z <;> simp_all <;> decide
  have := slack_holes (c.V Y) (c.V Z) hq'0 (fun v hv => (V_range hv).1) (fun v hv => (V_range hv).1)
    (fun y hy z hz => by
      have := c.hi_avoid (X := X) (Y := Y) (Z := Z) hXY hXZ hYZ (q'_perm hXY hXZ hYZ) (zero_mem_V X) hy hz
      simpa using this)
  unfold sigHi; omega

/-- **The interior step** (ENDPOINT l.31; TIPS (3) with SMOOTH's path argument): from a charge set
`S = S_{·Z}` with `≥ 2` points and `W ≤ 5(|S| − 1)`, a step `1 ≤ g ≤ 10` with
`v_T(jg), v_U(jg) ≤ (39 + j/(|S| − 1)) · (2σ_lo + 2σ_hi + 8D)` on the two sides `T, U ≠ Z`. -/
theorem interior_step (hq0 : 0 ≤ c.q) (hq'0 : 0 ≤ c.q') {T U Z : Fin 3} (hTU : T ≠ U) (hTZ : T ≠ Z) (hUZ : U ≠ Z)
    {D W : ℤ} (hD0 : 0 ≤ D) (hW1 : 1 ≤ W) (hDW : D ≤ 2 * W)
    (hcovT : c.L T - c.q' ≤ c.q + 1) (hcovU : c.L U - c.q' ≤ c.q + 1)
    (hS2 : 2 ≤ (c.chS Z D).card) (hW5 : W ≤ 5 * (((c.chS Z D).card : ℤ) - 1)) :
    ∃ g : ℤ, 1 ≤ g ∧ g ≤ 10 ∧ ∀ j : ℤ, 0 ≤ j →
      (Blocks.wcost (c.S T) (j * g) : ℤ) ≤ (39 + j / (((c.chS Z D).card : ℤ) - 1)) *
          (2 * c.sigLo T U + 2 * c.sigHi T U + 8 * D) ∧
      (Blocks.wcost (c.S U) (j * g) : ℤ) ≤ (39 + j / (((c.chS Z D).card : ℤ) - 1)) *
          (2 * c.sigLo T U + 2 * c.sigHi T U + 8 * D) := by
  classical
  set S := c.chS Z D
  set B := 2 * c.sigLo T U + 2 * c.sigHi T U + 8 * D
  have hB0 : 0 ≤ B := by
    have := sigLo_nonneg hq0 hTU; have := sigHi_nonneg hq'0 hTU; omega
  set v : ℤ → ℤ := fun u => max (Blocks.wcost (c.S T) u : ℤ) (Blocks.wcost (c.S U) u)
  have hv0 : v 0 ≤ 0 := by simp [v, Blocks.wcost_zero]
  have hadd : ∀ a b, v (a + b) ≤ v a + v b := by
    intro a b
    have h1 := Blocks.wcost_add (c.S T) a b; have h2 := Blocks.wcost_add (c.S U) a b
    simp only [v]
    apply max_le
    · have : (Blocks.wcost (c.S T) (a + b) : ℤ) ≤ Blocks.wcost (c.S T) a + Blocks.wcost (c.S T) b := by
        exact_mod_cast h1
      linarith [le_max_left (Blocks.wcost (c.S T) a : ℤ) (Blocks.wcost (c.S U) a),
        le_max_left (Blocks.wcost (c.S T) b : ℤ) (Blocks.wcost (c.S U) b)]
    · have : (Blocks.wcost (c.S U) (a + b) : ℤ) ≤ Blocks.wcost (c.S U) a + Blocks.wcost (c.S U) b := by
        exact_mod_cast h2
      linarith [le_max_right (Blocks.wcost (c.S T) a : ℤ) (Blocks.wcost (c.S U) a),
        le_max_right (Blocks.wcost (c.S T) b : ℤ) (Blocks.wcost (c.S U) b)]
  have hmem : ∀ t ∈ S, t ∈ c.S Z ∧ 0 ≤ t ∧ t ≤ D ∧ D - t ∈ c.V Z := fun t ht => by
    simp only [S, chS, mem_filter, mem_Icc] at ht; exact ⟨ht.2.1, ht.1.1, ht.1.2, ht.2.2⟩
  have hpair : ∀ t ∈ S, ∀ t' ∈ S, t' ≤ t → v (t - t') ≤ B := by
    intro t ht t' ht' htt
    obtain ⟨a1, a2, a3, a4⟩ := hmem t ht
    obtain ⟨b1, b2, b3, b4⟩ := hmem t' ht'
    have h1 := diff_cost_le hq0 hq'0 hTU hTZ hUZ a1 a2 a3 a4 b1 b2 b3 b4 htt hcovT
    have h2 := diff_cost_le hq0 hq'0 (Ne.symm hTU) hUZ hTZ a1 a2 a3 a4 b1 b2 b3 b4 htt hcovU
    rw [sigLo_symm, sigHi_symm] at h2
    exact max_le h1 h2
  have hBS : ∀ d ∈ S - S, v d ≤ B := by
    intro d hd
    obtain ⟨t, ht, t', ht', rfl⟩ := mem_sub.1 hd
    rcases le_total t' t with h | h
    · exact hpair t ht t' ht' h
    · have hneg : v (t - t') = v (t' - t) := by
        simp only [v]; rw [show t - t' = -(t' - t) by ring, Blocks.wcost_neg, Blocks.wcost_neg]
      rw [hneg]; exact hpair t' ht' t ht h
  have hne : S.Nonempty := card_pos.1 (by omega)
  have hdiam : S.max' (card_pos.1 (by omega)) - S.min' (card_pos.1 (by omega)) ≤ 2 * W := by
    have := hmem _ (max'_mem S (card_pos.1 (by omega))); have := hmem _ (min'_mem S (card_pos.1 (by omega)))
    omega
  obtain ⟨g, hg1, hg10, hgS, hj⟩ := smooth_cost S hS2 W hW1 hdiam hW5 v hv0 hadd B hB0 hBS
  refine ⟨g, hg1, hg10, fun j hj0 => ?_⟩
  have hmono : j / ((S.max' (card_pos.1 (by omega)) - S.min' (card_pos.1 (by omega))) / g) ≤
      j / ((S.card : ℤ) - 1) :=
    ediv_anti hj0 (by omega) (card_le_of_dvd S (card_pos.1 (by omega)) hg1 hgS)
  have h := hj j hj0
  have hfac : (39 + j / ((S.max' (card_pos.1 (by omega)) - S.min' (card_pos.1 (by omega))) / g)) * B ≤
      (39 + j / ((S.card : ℤ) - 1)) * B := by nlinarith
  exact ⟨le_trans (le_max_left _ _) (h.trans hfac), le_trans (le_max_right _ _) (h.trans hfac)⟩

end LiftCfg

-- ===== EndpointSkeleton =====

open LowDensity

/-- ENDPOINT, interior case (`0 < q < P`, both lengths `> K W`), as a statement. -/
def EndInterior (K : ℤ) : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (A B C : Finset (ZMod p)) (c : LiftCfg p), Extremal A B C →
    c.IsLiftOf (side A B C) → 10 ≤ trioR A B C → 0 < c.q → c.q < c.P →
      K * c.maxE < c.q → K * c.maxE < c.P - c.q → False

/-- ENDPOINT, exterior case (`P < q < p`, both lengths `> K W`), as a statement. -/
def EndExterior (K : ℤ) : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (A B C : Finset (ZMod p)) (c : LiftCfg p), Extremal A B C →
    c.IsLiftOf (side A B C) → 10 ≤ trioR A B C → c.P < c.q → c.q < p →
      K * c.maxE < c.q - c.P → K * c.maxE < p - c.q → False

theorem cdist_le_abs {p : ℕ} (hp : 0 < p) (u : ℤ) : cdist p u ≤ |u| := by
  unfold cdist
  have hp' : (0 : ℤ) < p := by exact_mod_cast hp
  have h := Int.emod_add_mul_ediv u p
  have h0 := Int.emod_nonneg u (ne_of_gt hp')
  have h1 := Int.emod_lt_of_pos u hp'
  rcases lt_trichotomy u 0 with hu | hu | hu
  · rw [abs_of_neg hu]
    refine (min_le_right _ _).trans ?_
    have h3 : u / p ≤ -1 := by
      by_contra h4; push Not at h4
      have : 0 ≤ u / p := by omega
      nlinarith
    nlinarith
  · subst hu; simp
  · rw [abs_of_pos hu]
    refine (min_le_left _ _).trans ?_
    have : 0 ≤ u / p := Int.ediv_nonneg hu.le hp'.le
    nlinarith

theorem cdist_zero_eq {p : ℕ} : cdist p 0 = 0 := by unfold cdist; simp

/-- `EndpointStmt` with an abstract constant. -/
def EndpointK (K : ℤ) : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (A B C : Finset (ZMod p)) (c : LiftCfg p), Extremal A B C →
    c.IsLiftOf (side A B C) → 10 ≤ trioR A B C →
      min (cdist p c.q) (cdist p (c.q - c.P)) ≤ K * c.maxE

theorem cdist_le_half {p : ℕ} (hp : 0 < p) (u : ℤ) : 2 * cdist p u ≤ p := by
  unfold cdist
  have := min_le_left (u % (p : ℤ)) ((p : ℤ) - u % (p : ℤ))
  have := min_le_right (u % (p : ℤ)) ((p : ℤ) - u % (p : ℤ))
  omega

/-- **ENDPOINT from its two cases** (ENDPOINT l.17: choose `0 < q < p`; `q < P` interior, `q > P` exterior). -/
theorem endpointK_of_cases (hL3 : LossGeThreeStmt) (hdp : DiamPairStmt) {K : ℤ} (hK : 100 ≤ K)
    (hInt : EndInterior K) (hExt : EndExterior K) : EndpointK K := by
  intro p _ A B C c hE hc hr
  by_contra hcon
  push Not at hcon
  have hp : 0 < p := (Fact.out : p.Prime).pos
  obtain ⟨hW3, -, -, -, -, -, hL⟩ := endpoint_setup hL3 hdp hE c hc hr
  obtain ⟨k, hk⟩ : ∃ k : ℤ, 0 ≤ c.q + k * p ∧ c.q + k * p < p := by
    refine ⟨-(c.q / p), ?_, ?_⟩
    · have := Int.emod_add_mul_ediv c.q p; have := Int.emod_nonneg c.q (by omega : (p : ℤ) ≠ 0); nlinarith
    · have := Int.emod_add_mul_ediv c.q p; have := Int.emod_lt_of_pos c.q (by omega : (0 : ℤ) < p); nlinarith
  set c' := c.shift k
  have hc' : c'.IsLiftOf (side A B C) := c.shift_lift k hc
  have hq' : c'.q = c.q + k * p := rfl
  have hP' : c'.P = c.P := rfl
  have hmax : c'.maxE = c.maxE := LiftCfg.maxE_congr (c := c) (c' := c') (fun i => rfl) (fun i => rfl)
  have hd1 : cdist p c'.q = cdist p c.q := by rw [hq']; exact LiftCfg.cdist_shift c.q k
  have hd2 : cdist p (c'.q - c'.P) = cdist p (c.q - c.P) := by
    rw [hq', hP', show c.q + k * p - c.P = (c.q - c.P) + k * p by ring]; exact LiftCfg.cdist_shift _ k
  have h1 : K * c'.maxE < cdist p c'.q := by rw [hd1, hmax]; exact lt_of_lt_of_le hcon (min_le_left _ _)
  have h2 : K * c'.maxE < cdist p (c'.q - c'.P) := by rw [hd2, hmax]; exact lt_of_lt_of_le hcon (min_le_right _ _)
  rw [hmax] at h1 h2
  rw [hP'] at h2
  have hhalf := cdist_le_half hp c'.q
  have hbig : 200 * c.maxE < p := by nlinarith
  have hPp : 0 < c.P ∧ c.P < p := by
    unfold LiftCfg.P
    have a0 := abs_le.1 (hL 0); have a1 := abs_le.1 (hL 1); have a2 := abs_le.1 (hL 2)
    constructor <;> omega
  have hq0 : 0 ≤ c'.q := by rw [hq']; exact hk.1
  have hqp : c'.q < p := by rw [hq']; exact hk.2
  rcases lt_trichotomy c'.q c.P with hlt | heq | hgt
  · -- interior
    have hqpos : 0 < c'.q := by
      rcases hq0.lt_or_eq with h | h
      · exact h
      · exfalso; rw [← h, cdist_zero_eq] at h1; nlinarith
    have hc1 := cdist_le_abs hp c'.q
    have hc2 := cdist_le_abs hp (c'.q - c'.P)
    rw [abs_of_pos hqpos] at hc1
    rw [hP', abs_of_neg (by omega)] at hc2
    refine hInt p A B C c' hE hc' hr hqpos (by rw [hP']; exact hlt) ?_ ?_
    · rw [hmax]; linarith
    · rw [hmax, hP']; linarith
  · exfalso
    rw [heq, sub_self, cdist_zero_eq] at h2
    nlinarith
  · -- exterior
    have hc2 := cdist_le_abs hp (c'.q - c'.P)
    rw [hP', abs_of_pos (by omega)] at hc2
    have hc1 : cdist p c'.q ≤ p - c'.q := by
      have := LiftCfg.cdist_shift (p := p) c'.q (-1)
      have h3 := cdist_le_abs hp (c'.q + (-1) * p)
      rw [this, abs_of_neg (by omega)] at h3
      linarith
    refine hExt p A B C c' hE hc' hr (by rw [hP']; exact hgt) hqp ?_ ?_
    · rw [hmax, hP']; linarith
    · rw [hmax]; linarith

end BridgePlan.HalfA
