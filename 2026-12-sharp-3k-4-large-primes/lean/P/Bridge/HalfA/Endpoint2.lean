import P.Bridge.HalfA.Endpoint1

-- ===== ScaleSelect =====

/-!
# ENDPOINT (E3): selecting one scale (ENDPOINT l.47–53)

Scales `N_t = 2^t W`, `t ∈ [t₀, t₁]`. Discard `t` if some change position lies in `[2^{t−20} W, 2^{t+1} W]`
(each position discards at most `22` scales) or if more than `W/100` minority points lie in
`(2^{t−1} W, 2^t W]` (these windows are disjoint, so at most `100·|M|/W` scales). If
`22·|changes|·W + 100·|M| < (t₁ − t₀ + 1)·W` a good scale remains.
-/

open Finset

namespace BridgePlan.HalfA

/-- Scales discarded by one change position: an interval of length at most `21`. -/
theorem scales_of_point {W x : ℤ} (hW : 0 < W) (t₁ t₂ : ℕ)
    (h1 : 2 ^ t₂ * W ≤ 2 ^ 20 * x) (h2 : x ≤ 2 ^ (t₁ + 1) * W) : t₂ ≤ t₁ + 21 := by
  by_contra h
  push Not at h
  have : 2 ^ (t₁ + 22) ≤ 2 ^ t₂ := pow_le_pow_right₀ (by norm_num) (by omega)
  have h3 : (2 : ℤ) ^ (t₁ + 22) * W ≤ 2 ^ t₂ * W := mul_le_mul_of_nonneg_right (by exact_mod_cast this) hW.le
  have h4 : (2 : ℤ) ^ (t₁ + 22) = 2 ^ 20 * (2 ^ (t₁ + 1) * 2) := by ring
  have h5 : (0 : ℤ) < 2 ^ 20 := by positivity
  have h6 : (0 : ℤ) < 2 ^ (t₁ + 1) * W := by positivity
  nlinarith

/-- **One good scale** (ENDPOINT l.51–53). -/
theorem select_scale {W : ℤ} (hW : 0 < W) (ch : Finset ℤ) (M : Finset ℤ) (t₀ t₁ : ℕ)
    (hcount : 22 * (ch.card : ℤ) * W + 100 * M.card < ((t₁ + 1 - t₀ : ℕ) : ℤ) * W) (ht : t₀ ≤ t₁ + 1) :
    ∃ t ∈ Icc t₀ t₁, (∀ x ∈ ch, ¬ (2 ^ t * W ≤ 2 ^ 20 * x ∧ x ≤ 2 ^ (t + 1) * W)) ∧
      100 * ((M.filter (fun x => 2 ^ t * W < 2 * x ∧ x ≤ 2 ^ t * W)).card : ℤ) ≤ W := by
  classical
  set I := Icc t₀ t₁
  set bad1 := I.filter (fun t => ∃ x ∈ ch, 2 ^ t * W ≤ 2 ^ 20 * x ∧ x ≤ 2 ^ (t + 1) * W)
  set bad2 := I.filter (fun t => W < 100 * ((M.filter (fun x => 2 ^ t * W < 2 * x ∧ x ≤ 2 ^ t * W)).card : ℤ))
  -- each change discards at most `22` scales
  have hb1 : bad1.card ≤ 22 * ch.card := by
    have hsub : bad1 ⊆ ch.biUnion (fun x => I.filter (fun t => 2 ^ t * W ≤ 2 ^ 20 * x ∧ x ≤ 2 ^ (t + 1) * W)) := by
      intro t ht
      simp only [bad1, mem_filter] at ht
      obtain ⟨htI, x, hx, h⟩ := ht
      exact mem_biUnion.2 ⟨x, hx, mem_filter.2 ⟨htI, h⟩⟩
    refine (card_le_card hsub).trans (card_biUnion_le.trans ?_)
    have : ∀ x ∈ ch, (I.filter (fun t => 2 ^ t * W ≤ 2 ^ 20 * x ∧ x ≤ 2 ^ (t + 1) * W)).card ≤ 22 := by
      intro x _
      set F := I.filter (fun t => 2 ^ t * W ≤ 2 ^ 20 * x ∧ x ≤ 2 ^ (t + 1) * W)
      by_cases hne : F.Nonempty
      · set a := F.min' hne
        have ha : a ∈ F := min'_mem F hne
        have hsubF : F ⊆ Icc a (a + 21) := by
          intro t htF
          have h1 : a ≤ t := min'_le F t htF
          simp only [F, mem_filter] at htF ha
          have := scales_of_point hW a t htF.2.1 ha.2.2
          exact mem_Icc.2 ⟨h1, by omega⟩
        have := card_le_card hsubF
        simp only [Nat.card_Icc] at this
        omega
      · rw [not_nonempty_iff_eq_empty.1 hne]; simp
    calc ∑ x ∈ ch, (I.filter (fun t => 2 ^ t * W ≤ 2 ^ 20 * x ∧ x ≤ 2 ^ (t + 1) * W)).card ≤ ∑ _x ∈ ch, 22 :=
          sum_le_sum this
      _ = 22 * ch.card := by rw [sum_const, smul_eq_mul, mul_comm]
  -- the minority windows are disjoint
  set Mt : ℕ → Finset ℤ := fun t => M.filter (fun x => 2 ^ t * W < 2 * x ∧ x ≤ 2 ^ t * W)
  have hdisj : ∀ t ∈ bad2, ∀ t' ∈ bad2, t ≠ t' → Disjoint (Mt t) (Mt t') := by
    intro t _ t' _ htt
    rw [disjoint_left]
    intro x hx hx'
    simp only [Mt, mem_filter] at hx hx'
    rcases lt_or_gt_of_ne htt with h | h
    · have : (2 : ℤ) ^ (t + 1) ≤ 2 ^ t' := pow_le_pow_right₀ (by norm_num) h
      have h2 : (2 : ℤ) ^ (t + 1) * W ≤ 2 ^ t' * W := mul_le_mul_of_nonneg_right this hW.le
      rw [pow_succ] at h2; nlinarith [hx.2.2, hx'.2.1]
    · have : (2 : ℤ) ^ (t' + 1) ≤ 2 ^ t := pow_le_pow_right₀ (by norm_num) h
      have h2 : (2 : ℤ) ^ (t' + 1) * W ≤ 2 ^ t * W := mul_le_mul_of_nonneg_right this hW.le
      rw [pow_succ] at h2; nlinarith [hx'.2.2, hx.2.1]
  have hb2 : (bad2.card : ℤ) * W ≤ 100 * M.card := by
    have hU : (bad2.biUnion Mt).card ≤ M.card := card_le_card (biUnion_subset.2 fun t _ => filter_subset _ _)
    rw [card_biUnion hdisj] at hU
    have h1 : ∀ t ∈ bad2, W ≤ 100 * ((Mt t).card : ℤ) := fun t ht => by
      simp only [bad2, mem_filter] at ht; exact ht.2.le
    have h2 : (bad2.card : ℤ) * W ≤ ∑ t ∈ bad2, 100 * ((Mt t).card : ℤ) := by
      calc (bad2.card : ℤ) * W = ∑ _t ∈ bad2, W := by rw [sum_const, nsmul_eq_mul]
        _ ≤ _ := sum_le_sum h1
    rw [← mul_sum] at h2
    have : (∑ t ∈ bad2, ((Mt t).card : ℤ)) ≤ M.card := by exact_mod_cast hU
    linarith
  have hI : (I.card : ℤ) = ((t₁ + 1 - t₀ : ℕ) : ℤ) := by simp only [I, Nat.card_Icc]
  have hlt : bad1.card + bad2.card < I.card := by
    have h1 : (bad1.card : ℤ) * W ≤ 22 * ch.card * W := by
      have : (bad1.card : ℤ) ≤ 22 * ch.card := by exact_mod_cast hb1
      nlinarith
    have : ((bad1.card + bad2.card : ℕ) : ℤ) * W < (I.card : ℤ) * W := by push_cast; rw [hI]; linarith
    exact_mod_cast lt_of_mul_lt_mul_right this hW.le
  have hex : ∃ t ∈ I, t ∉ bad1 ∧ t ∉ bad2 := by
    by_contra hcon
    push Not at hcon
    have : I ⊆ bad1 ∪ bad2 := fun t ht => by
      by_cases h : t ∈ bad1
      · exact mem_union_left _ h
      · exact mem_union_right _ (hcon t ht h)
    have := (card_le_card this).trans (card_union_le _ _)
    omega
  obtain ⟨t, htI, h1, h2⟩ := hex
  refine ⟨t, htI, fun x hx hxw => h1 (mem_filter.2 ⟨htI, x, hx, hxw⟩), ?_⟩
  by_contra h3
  push Not at h3
  exact h2 (mem_filter.2 ⟨htI, h3⟩)

-- ===== Labels =====

namespace Blocks

/-- **Labels from a constant majority** (ENDPOINT l.47–53): if the inner blocks of `(A, B]` share their
majority, the range has at most `m + 2W` points or at most `m + 2W` holes (`m` the minority total). -/
theorem label_of_const {V : Finset ℤ} {W nb : ℕ} (hW : 1 ≤ W) {A B : ℤ} (hA : -1 ≤ A) (hB : B < (nb : ℤ) * W)
    (hconst : ∀ k ∈ inner W nb A B, ∀ k' ∈ inner W nb A B, (maj V 0 W k ↔ maj V 0 W k')) :
    (cntI V A B : ℤ) ≤ ∑ k ∈ range nb, (min (inB V 0 W k) (outB V 0 W k) : ℤ) + 2 * W ∨
      (B - A) - cntI V A B ≤ ∑ k ∈ range nb, (min (inB V 0 W k) (outB V 0 W k) : ℤ) + 2 * W := by
  have hm0 : 0 ≤ ∑ k ∈ range nb, (min (inB V 0 W k) (outB V 0 W k) : ℤ) :=
    Finset.sum_nonneg fun k _ => by positivity
  by_cases hne : (inner W nb A B).Nonempty
  · obtain ⟨k₀, hk₀⟩ := hne
    by_cases hmaj : maj V 0 W k₀
    · right
      have hall : ∀ k ∈ inner W nb A B, maj V 0 W k := fun k hk => (hconst k₀ hk₀ k hk).1 hmaj
      have h1 := sum_maj (V := V) hW hall
      have h2 := cnt_ge (V := V) (nb := nb) hW A B
      have h3 := inner_card (nb := nb) hW A B hA hB
      have h2' : (∑ k ∈ inner W nb A B, (inB V 0 W k : ℤ)) ≤ cntI V A B := by exact_mod_cast h2
      linarith
    · left
      exact region_count hW hA hB fun k hk hk' => hmaj ((hconst k₀ hk₀ k hk).2 hk')
  · right
    have h3 := inner_card (nb := nb) hW A B hA hB
    rw [not_nonempty_iff_eq_empty.1 hne, card_empty] at h3
    have := Nat.cast_nonneg (α := ℤ) (cntI V A B)
    push_cast at h3
    linarith

end Blocks

-- ===== SwapEnds =====

namespace LiftCfg

variable {p : ℕ} (c : LiftCfg p)

/-- Reversal with the lift moved by `−p`: exchanges the two ends (`q ↔ q'`, `S ↔ V`). -/
def swapEnds : LiftCfg p := c.rev.shift (-1)

theorem swapEnds_L (i : Fin 3) : c.swapEnds.L i = c.L i := rfl

theorem swapEnds_P : c.swapEnds.P = c.P := rfl

theorem swapEnds_q : c.swapEnds.q = c.q' := by
  show c.L 0 + c.L 1 + c.L 2 - c.q + -1 * p = c.P - c.q
  unfold P; ring

theorem swapEnds_q' : c.swapEnds.q' = c.q := by
  show c.swapEnds.P - c.swapEnds.q = c.q
  rw [swapEnds_P, swapEnds_q]; unfold q'; ring

theorem swapEnds_S (i : Fin 3) : c.swapEnds.S i = c.V i := rfl

theorem swapEnds_V (i : Fin 3) : c.swapEnds.V i = c.S i := by
  show (c.V i).image (fun x => c.L i - x) = c.S i
  unfold V; rw [image_image]
  convert image_id (s := c.S i) using 2
  funext x; simp

theorem swapEnds_sz (i : Fin 3) : c.swapEnds.sz i = c.sz i := c.rev_sz i

theorem swapEnds_D (i : Fin 3) : c.swapEnds.D i = c.D i := rfl

theorem swapEnds_maxE : c.swapEnds.maxE = c.maxE :=
  maxE_congr (c := c) (c' := c.swapEnds) (fun i => rfl) (fun i => c.swapEnds_sz i)

theorem swapEnds_lift [Fact p.Prime] {X : Fin 3 → Finset (ZMod p)} (hc : c.IsLiftOf X) : c.swapEnds.IsLiftOf X :=
  c.rev.shift_lift (-1) (c.rev_lift hc)

end LiftCfg

-- ===== TwoEndReflection =====

namespace LiftCfg

variable {p : ℕ} {c : LiftCfg p}

/-- Missing positions `q − s` of side `Y`, `s ∈ [D − N, N]` (TIPS "Sparse ends": `H_Y`). -/
def missH (c : LiftCfg p) (Y : Fin 3) (D N : ℤ) : Finset ℤ := (Icc (D - N) N).filter (fun s => c.q - s ∉ c.S Y)

/-- Points of `Y` through the cut at both ends: `n_Y = |S_Y ∩ [0, N]| + |V_Y ∩ [0, N]|`. -/
def nEnds (c : LiftCfg p) (Y : Fin 3) (N : ℤ) : ℤ :=
  ((c.S Y).filter (fun x => x ≤ N)).card + ((c.V Y).filter (fun v => v ≤ N)).card

theorem count_split (P : ℤ → Prop) [DecidablePred P] (a b e : ℤ) (hab : a ≤ b + 1) (hbe : b ≤ e) :
    (((Icc a e).filter P).card : ℤ) = ((Icc a b).filter P).card + ((Icc (b + 1) e).filter P).card := by
  have : ((Icc a e).filter P).card = ((Icc a b).filter P).card + ((Icc (b + 1) e).filter P).card := by
    rw [← card_union_of_disjoint]
    · congr 1; ext s; simp only [mem_filter, mem_Icc, mem_union]
      constructor
      · rintro ⟨⟨h1, h2⟩, hp⟩
        by_cases h : s ≤ b
        · exact Or.inl ⟨⟨h1, h⟩, hp⟩
        · exact Or.inr ⟨⟨by omega, h2⟩, hp⟩
      · rintro (⟨⟨h1, h2⟩, hp⟩ | ⟨⟨h1, h2⟩, hp⟩)
        · exact ⟨⟨h1, by omega⟩, hp⟩
        · exact ⟨⟨by omega, h2⟩, hp⟩
    · rw [disjoint_left]; intro s h1 h2; simp only [mem_filter, mem_Icc] at h1 h2; omega
  exact_mod_cast this

theorem low_exc (Y Z : Fin 3) (N : ℤ) :
    (((Icc 0 N).filter (fun s => c.q - s ∉ c.S Y)).card : ℤ) ≤
      ((Icc 0 N).filter (fun s => c.q - s ∉ c.S Y ∧ s ∉ c.S Z)).card + ((c.S Z).filter (fun x => x ≤ N)).card := by
  classical
  have hsub : (Icc 0 N).filter (fun s => c.q - s ∉ c.S Y) ⊆
      (Icc 0 N).filter (fun s => c.q - s ∉ c.S Y ∧ s ∉ c.S Z) ∪ (c.S Z).filter (fun x => x ≤ N) := by
    intro s hs
    simp only [mem_filter, mem_Icc, mem_union] at hs ⊢
    by_cases h : s ∈ c.S Z
    · right; exact ⟨h, hs.1.2⟩
    · left; exact ⟨hs.1, hs.2, h⟩
  have := (card_le_card hsub).trans (card_union_le _ _)
  exact_mod_cast this

theorem high_exc (Y Z : Fin 3) (D N : ℤ) :
    (((Icc (D - N) D).filter (fun s => c.q - s ∉ c.S Y)).card : ℤ) ≤
      ((Icc (D - N) D).filter (fun s => c.q - s ∉ c.S Y ∧ D - s ∉ c.V Z)).card +
        ((c.V Z).filter (fun v => v ≤ N)).card := by
  classical
  have hsub : (Icc (D - N) D).filter (fun s => c.q - s ∉ c.S Y) ⊆
      (Icc (D - N) D).filter (fun s => c.q - s ∉ c.S Y ∧ D - s ∉ c.V Z) ∪
        ((Icc (D - N) D).filter (fun s => D - s ∈ c.V Z)) := by
    intro s hs
    simp only [mem_filter, mem_Icc, mem_union] at hs ⊢
    by_cases h : D - s ∈ c.V Z
    · right; exact ⟨hs.1, h⟩
    · left; exact ⟨hs.1, hs.2, h⟩
  have h2 : ((Icc (D - N) D).filter (fun s => D - s ∈ c.V Z)).card ≤ ((c.V Z).filter (fun v => v ≤ N)).card :=
    card_le_card_of_injOn (fun s => D - s) (fun s hs => by
      simp only [coe_filter, mem_Icc, Set.mem_setOf_eq, mem_coe, mem_filter] at hs ⊢
      exact ⟨hs.2, by omega⟩) (fun s _ s' _ h => by simp only at h; linarith)
  have := (card_le_card hsub).trans ((card_union_le _ _).trans (Nat.add_le_add_left h2 _))
  exact_mod_cast this

/-- Low reflection holes through `N` (both orders) pay the low slack. -/
theorem slack_low_N (hD1 : 0 ≤ c.D 1) (hD2 : 0 ≤ c.D 2) {N : ℤ} (hN1 : c.D 1 ≤ N) (hN2 : c.D 2 ≤ N)
    (hq : 2 * N < c.q) (hq' : 2 * N < c.q') :
    (((Icc 0 N).filter (fun s => c.q - s ∉ c.S 1 ∧ s ∉ c.S 2)).card : ℤ) +
      ((Icc 0 N).filter (fun s => c.q - s ∉ c.S 2 ∧ s ∉ c.S 1)).card ≤ c.sigma0 := by
  classical
  have hq0 : 0 ≤ c.q := by omega
  have hq'0 : 0 ≤ c.q' := by omega
  set D1 := c.D 1
  set D2 := c.D 2
  have hm1 : c.L 1 - c.q' = c.q - D1 := c.margin_le 1
  have hm2 : c.L 2 - c.q' = c.q - D2 := c.margin_le 2
  set Ylo := (Icc 0 N).filter (fun s => c.q - s ∉ c.S 1 ∧ s ∉ c.S 2)
  set Zlo := (Icc 0 N).filter (fun s => c.q - s ∉ c.S 2 ∧ s ∉ c.S 1)
  set Yhi := (Icc (D1 - N) D1).filter (fun s => c.q - s ∉ c.S 1 ∧ D1 - s ∉ c.V 2)
  set Zhi := (Icc (D2 - N) D2).filter (fun s => c.q - s ∉ c.S 2 ∧ D2 - s ∉ c.V 1)
  have hsl := slack_holes (c.S 1) (c.S 2) hq0 (fun y hy => (c.sub 1 y hy).1) (fun z hz => (c.sub 2 z hz).1)
    (fun y hy z hz => c.avoid_low hy hz)
  have hdisj : Disjoint (Ylo.image (fun s => c.q - s)) Zlo := by
    rw [disjoint_left]; intro w hw hwZ
    obtain ⟨s, hs, rfl⟩ := mem_image.1 hw
    simp only [Ylo, Zlo, mem_filter, mem_Icc] at hs hwZ; omega
  have hsub : Ylo.image (fun s => c.q - s) ∪ Zlo ⊆ (Icc 0 c.q).filter (fun w => w ∉ c.S 1 ∧ c.q - w ∉ c.S 2) := by
    intro w hw
    rcases mem_union.1 hw with hw | hw
    · obtain ⟨s, hs, rfl⟩ := mem_image.1 hw
      simp only [Ylo, mem_filter, mem_Icc] at hs ⊢
      exact ⟨⟨by omega, by omega⟩, hs.2.1, by simpa using hs.2.2⟩
    · simp only [Zlo, mem_filter, mem_Icc] at hw ⊢
      exact ⟨⟨by omega, by omega⟩, hw.2.2, hw.2.1⟩
  have := card_le_card hsub
  rw [card_union_of_disjoint hdisj, card_image_of_injective _ (sub_right_injective)] at this
  unfold sigma0; unfold sigma0 at hsl
  have : ((Ylo.card + Zlo.card : ℕ) : ℤ) ≤ ((Icc 0 c.q).filter (fun w => w ∉ c.S 1 ∧ c.q - w ∉ c.S 2)).card := by
    exact_mod_cast this
  push_cast at this; linarith

/-- High reflection holes through `N` (both orders) pay the high slack. -/
theorem slack_high_N (hD1 : 0 ≤ c.D 1) (hD2 : 0 ≤ c.D 2) {N : ℤ} (hN1 : c.D 1 ≤ N) (hN2 : c.D 2 ≤ N)
    (hq : 2 * N < c.q) (hq' : 2 * N < c.q') :
    (((Icc (c.D 1 - N) (c.D 1)).filter (fun s => c.q - s ∉ c.S 1 ∧ c.D 1 - s ∉ c.V 2)).card : ℤ) +
      ((Icc (c.D 2 - N) (c.D 2)).filter (fun s => c.q - s ∉ c.S 2 ∧ c.D 2 - s ∉ c.V 1)).card ≤ c.sigma1 := by
  classical
  have hq0 : 0 ≤ c.q := by omega
  have hq'0 : 0 ≤ c.q' := by omega
  set D1 := c.D 1
  set D2 := c.D 2
  have hm1 : c.L 1 - c.q' = c.q - D1 := c.margin_le 1
  have hm2 : c.L 2 - c.q' = c.q - D2 := c.margin_le 2
  set Ylo := (Icc 0 N).filter (fun s => c.q - s ∉ c.S 1 ∧ s ∉ c.S 2)
  set Zlo := (Icc 0 N).filter (fun s => c.q - s ∉ c.S 2 ∧ s ∉ c.S 1)
  set Yhi := (Icc (D1 - N) D1).filter (fun s => c.q - s ∉ c.S 1 ∧ D1 - s ∉ c.V 2)
  set Zhi := (Icc (D2 - N) D2).filter (fun s => c.q - s ∉ c.S 2 ∧ D2 - s ∉ c.V 1)
  have hsl := slack_holes (c.V 1) (c.V 2) hq'0 (fun v hv => (V_range hv).1) (fun v hv => (V_range hv).1)
    (fun y hy z hz => by
      have := c.hi_avoid (X := 0) (Y := 1) (Z := 2) (by decide) (by decide) (by decide)
        (q'_perm (by decide) (by decide) (by decide)) (zero_mem_V 0) hy hz
      simpa using this)
  have hdisj : Disjoint (Yhi.image (fun s => c.q' - D1 + s)) (Zhi.image (fun s => D2 - s)) := by
    rw [disjoint_left]; intro w hw hwB
    obtain ⟨s, hs, rfl⟩ := mem_image.1 hw
    obtain ⟨s', hs', he⟩ := mem_image.1 hwB
    simp only [Yhi, Zhi, mem_filter, mem_Icc] at hs hs'; omega
  have hsub : Yhi.image (fun s => c.q' - D1 + s) ∪ Zhi.image (fun s => D2 - s) ⊆
      (Icc 0 c.q').filter (fun w => w ∉ c.V 1 ∧ c.q' - w ∉ c.V 2) := by
    intro w hw
    rcases mem_union.1 hw with hw | hw
    · obtain ⟨s, hs, rfl⟩ := mem_image.1 hw
      simp only [Yhi, mem_filter, mem_Icc] at hs ⊢
      refine ⟨⟨by omega, by omega⟩, fun hv => hs.2.1 ?_, by
        rw [show c.q' - (c.q' - D1 + s) = D1 - s by ring]; exact hs.2.2⟩
      obtain ⟨x, hx, hxe⟩ := mem_V.1 hv
      rw [show c.q - s = x by omega]; exact hx
    · obtain ⟨s, hs, rfl⟩ := mem_image.1 hw
      simp only [Zhi, mem_filter, mem_Icc] at hs ⊢
      refine ⟨⟨by omega, by omega⟩, hs.2.2, fun hv => hs.2.1 ?_⟩
      obtain ⟨x, hx, hxe⟩ := mem_V.1 hv
      rw [show c.q - s = x by omega]; exact hx
  have := card_le_card hsub
  rw [card_union_of_disjoint hdisj, card_image_of_injective _ (add_right_injective _),
    card_image_of_injective _ (sub_right_injective)] at this
  rw [← sigHi12]; unfold sigHi
  have : ((Yhi.card + Zhi.card : ℕ) : ℤ) ≤ ((Icc 0 c.q').filter (fun w => w ∉ c.V 1 ∧ c.q' - w ∉ c.V 2)).card := by
    exact_mod_cast this
  push_cast at this; linarith

/-- **Two-end reflection** (TIPS "Sparse ends", ENDPOINT l.83): with the cut `N ≥ D₁, D₂` and both ends longer
than `2N`, `E₀ + H₁ + H₂ ≤ n₁ + n₂`. -/
theorem reflect_ends0 (hD1 : 0 ≤ c.D 1) (hD2 : 0 ≤ c.D 2) {N : ℤ} (hN1 : c.D 1 ≤ N) (hN2 : c.D 2 ≤ N)
    (hq : 2 * N < c.q) (hq' : 2 * N < c.q') :
    c.E 0 + ((c.missH 1 (c.D 1) N).card : ℤ) + (c.missH 2 (c.D 2) N).card ≤ c.nEnds 1 N + c.nEnds 2 N := by
  classical
  have h1 := c.tips_one hD1 hD2
  have hq0 : 0 ≤ c.q := by omega
  have hq'0 : 0 ≤ c.q' := by omega
  set D1 := c.D 1
  set D2 := c.D 2
  have hm1 : c.L 1 - c.q' = c.q - D1 := c.margin_le 1
  have hm2 : c.L 2 - c.q' = c.q - D2 := c.margin_le 2
  -- strip holes in `s`-coordinates
  have hstrip : ∀ (Y : Fin 3) (D : ℤ), 0 ≤ D →
      (holes (c.S Y) (c.q - D) c.q : ℤ) = ((Icc 0 D).filter (fun s => c.q - s ∉ c.S Y)).card := by
    intro Y D hD
    unfold holes
    have : (Icc (c.q - D) c.q).filter (· ∉ c.S Y) = ((Icc 0 D).filter (fun s => c.q - s ∉ c.S Y)).image
        (fun s => c.q - s) := by
      ext w; simp only [mem_filter, mem_Icc, mem_image]
      constructor
      · rintro ⟨⟨h1, h2⟩, h3⟩; exact ⟨c.q - w, ⟨⟨by omega, by omega⟩, by simpa using h3⟩, by ring⟩
      · rintro ⟨t, ⟨⟨h1, h2⟩, h3⟩, rfl⟩; exact ⟨⟨by omega, by omega⟩, h3⟩
    rw [this, card_image_of_injective _ (sub_right_injective)]
  rw [hstrip 1 D1 hD1, hstrip 2 D2 hD2] at h1
  -- the four families of reflection holes
  set Ylo := (Icc 0 N).filter (fun s => c.q - s ∉ c.S 1 ∧ s ∉ c.S 2)
  set Zlo := (Icc 0 N).filter (fun s => c.q - s ∉ c.S 2 ∧ s ∉ c.S 1)
  set Yhi := (Icc (D1 - N) D1).filter (fun s => c.q - s ∉ c.S 1 ∧ D1 - s ∉ c.V 2)
  set Zhi := (Icc (D2 - N) D2).filter (fun s => c.q - s ∉ c.S 2 ∧ D2 - s ∉ c.V 1)
  have hlow : (Ylo.card : ℤ) + Zlo.card ≤ c.sigma0 := c.slack_low_N hD1 hD2 hN1 hN2 hq hq'
  have hhigh : (Yhi.card : ℤ) + Zhi.card ≤ c.sigma1 := c.slack_high_N hD1 hD2 hN1 hN2 hq hq'
  -- side `1`
  have a1 := count_split (fun s => c.q - s ∉ c.S 1) (D1 - N) (-1) N (by omega) (by omega)
  have a2 := count_split (fun s => c.q - s ∉ c.S 1) (D1 - N) (-1) D1 (by omega) (by omega)
  have a3 := low_exc (c := c) 1 2 N
  have a4 := high_exc (c := c) 1 2 D1 N
  have b1 := count_split (fun s => c.q - s ∉ c.S 2) (D2 - N) (-1) N (by omega) (by omega)
  have b2 := count_split (fun s => c.q - s ∉ c.S 2) (D2 - N) (-1) D2 (by omega) (by omega)
  have b3 := low_exc (c := c) 2 1 N
  have b4 := high_exc (c := c) 2 1 D2 N
  simp only [show (-1 : ℤ) + 1 = 0 by norm_num] at a1 a2 b1 b2
  unfold missH nEnds
  -- `Ylo`, `Yhi`, `Zlo`, `Zhi` are the filters in `a3`, `a4`, `b3`, `b4`
  have eY1 : ((Icc 0 N).filter (fun s => c.q - s ∉ c.S 1 ∧ s ∉ c.S 2)) = Ylo := rfl
  have eY2 : ((Icc (D1 - N) D1).filter (fun s => c.q - s ∉ c.S 1 ∧ D1 - s ∉ c.V 2)) = Yhi := rfl
  have eZ1 : ((Icc 0 N).filter (fun s => c.q - s ∉ c.S 2 ∧ s ∉ c.S 1)) = Zlo := rfl
  have eZ2 : ((Icc (D2 - N) D2).filter (fun s => c.q - s ∉ c.S 2 ∧ D2 - s ∉ c.V 1)) = Zhi := rfl
  rw [eY1] at a3; rw [eY2] at a4; rw [eZ1] at b3; rw [eZ2] at b4
  linarith

end LiftCfg

end BridgePlan.HalfA
