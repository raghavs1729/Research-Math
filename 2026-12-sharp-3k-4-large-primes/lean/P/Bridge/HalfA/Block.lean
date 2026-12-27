import P.Bridge.HalfA.Interface

-- ===== BlockMajority =====

/-!
# The block argument of TIPS (TIPS l.33; ENDPOINT l.31–35; LIMITFORMS l.43), finite form

Blocks `B_b = [a + bW, a + (b+1)W)`, `b < n`, of a set `V ⊆ ℤ`. `Q` is the set of ordered pairs
`(u, w)` in the range with `u ∈ V`, `w ∉ V`, `|u − w| < 2W` (opposite-colour pairs within blocks and
between neighbouring blocks). Then
* `W · Σ_b min(|B_b ∩ V|, |B_b \ V|) ≤ 2 |Q|` (minority points), and
* `W² · #{b : the majority changes from B_b to B_{b+1}} ≤ 4 |Q|`.
`Q_le_exits`: `|Q| ≤ Σ_{1 ≤ s < 2W}` (exits of step `s` forward and backward inside the range).
-/

open Finset

namespace BridgePlan.HalfA

namespace Blocks

variable (V : Finset ℤ) (a : ℤ) (W n : ℕ)

def blk (b : ℕ) : Finset ℤ := Ico (a + b * W) (a + (b + 1) * W)
def rng : Finset ℤ := Ico a (a + n * W)
def inB (b : ℕ) : ℕ := ((blk a W b).filter (· ∈ V)).card
def outB (b : ℕ) : ℕ := ((blk a W b).filter (· ∉ V)).card
def Qs : Finset (ℤ × ℤ) :=
  ((rng a W n ×ˢ rng a W n).filter (fun x => x.1 ∈ V ∧ x.2 ∉ V ∧ |x.1 - x.2| < 2 * W))
/-- Majority colour of a block (ties count as in `V`). -/
def maj (b : ℕ) : Prop := outB V a W b ≤ inB V a W b

variable {V a W n}

theorem in_add_out (b : ℕ) : inB V a W b + outB V a W b = W := by
  unfold inB outB
  rw [card_filter_add_card_filter_not]
  unfold blk; rw [Int.card_Ico, show a + ((b : ℤ) + 1) * W - (a + b * W) = W by ring]; simp

theorem blk_sub_rng {b : ℕ} (hb : b < n) : blk a W b ⊆ rng a W n := by
  unfold blk rng; apply Ico_subset_Ico (by nlinarith [Int.natCast_nonneg b, Int.natCast_nonneg W])
  have : ((b : ℤ) + 1) ≤ n := by exact_mod_cast hb
  have hW : (0 : ℤ) ≤ W := Int.natCast_nonneg W
  nlinarith

theorem blk_disj {b c : ℕ} (h : b ≠ c) : Disjoint (blk a W b) (blk a W c) := by
  unfold blk
  rw [disjoint_left]; intro x h1 h2
  rw [mem_Ico] at h1 h2
  rcases Nat.lt_or_gt_of_ne h with h' | h'
  · have : ((b : ℤ) + 1) ≤ c := by exact_mod_cast h'
    have hW : (0 : ℤ) ≤ W := Int.natCast_nonneg W
    nlinarith
  · have : ((c : ℤ) + 1) ≤ b := by exact_mod_cast h'
    have hW : (0 : ℤ) ≤ W := Int.natCast_nonneg W
    nlinarith

/-- The pair sets: within block `b` (`k = 0`), from `b` to `b+1` (`k = 1`), from `b+1` to `b` (`k = 2`). -/
def pairSet (V : Finset ℤ) (a : ℤ) (W : ℕ) (b : ℕ) (k : Fin 3) : Finset (ℤ × ℤ) :=
  match k with
  | 0 => (blk a W b).filter (· ∈ V) ×ˢ (blk a W b).filter (· ∉ V)
  | 1 => (blk a W b).filter (· ∈ V) ×ˢ (blk a W (b + 1)).filter (· ∉ V)
  | 2 => (blk a W (b + 1)).filter (· ∈ V) ×ˢ (blk a W b).filter (· ∉ V)

theorem blk_unique {x : ℤ} {b c : ℕ} (h1 : x ∈ blk a W b) (h2 : x ∈ blk a W c) : b = c := by
  by_contra h; exact disjoint_left.1 (blk_disj h) h1 h2

theorem mem_blk {x : ℤ} {b : ℕ} (h : x ∈ blk a W b) : a + b * W ≤ x ∧ x < a + (b + 1) * W := by
  unfold blk at h; rw [mem_Ico] at h; push_cast at h; exact h

theorem pair0_sub {b : ℕ} (hb : b < n) (hW : 1 ≤ W) : pairSet V a W b 0 ⊆ Qs V a W n := by
  intro x hx
  simp only [pairSet, mem_product, mem_filter] at hx
  obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hx
  have m1 := mem_blk h1; have m2 := mem_blk h3
  simp only [Qs, mem_filter, mem_product]
  refine ⟨⟨blk_sub_rng hb h1, blk_sub_rng hb h3⟩, h2, h4, ?_⟩
  rw [abs_lt]; constructor <;> nlinarith

theorem pair12_sub {b : ℕ} (hb : b + 1 < n) (hW : 1 ≤ W) :
    pairSet V a W b 1 ∪ pairSet V a W b 2 ⊆ Qs V a W n := by
  intro x hx
  simp only [Qs, mem_filter, mem_product]
  rcases mem_union.1 hx with hx | hx <;> simp only [pairSet, mem_product, mem_filter] at hx <;>
    obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hx <;> have m1 := mem_blk h1 <;> have m2 := mem_blk h3
  · refine ⟨⟨blk_sub_rng (by omega) h1, blk_sub_rng hb h3⟩, h2, h4, ?_⟩
    push_cast at m1 m2; rw [abs_lt]; constructor <;> nlinarith
  · refine ⟨⟨blk_sub_rng hb h1, blk_sub_rng (by omega) h3⟩, h2, h4, ?_⟩
    push_cast at m1 m2; rw [abs_lt]; constructor <;> nlinarith

/-- Within-block opposite pairs. -/
theorem within_le (hW : 1 ≤ W) : ∑ b ∈ range n, inB V a W b * outB V a W b ≤ (Qs V a W n).card := by
  classical
  have hsub : (range n).biUnion (fun b => pairSet V a W b 0) ⊆ Qs V a W n := by
    intro x hx
    obtain ⟨b, hb, hx⟩ := mem_biUnion.1 hx
    exact pair0_sub (mem_range.1 hb) hW hx
  have hdisj : Set.PairwiseDisjoint (range n : Set ℕ) (fun b => pairSet V a W b 0) := by
    intro b _ c _ hbc
    rw [Function.onFun, disjoint_left]
    intro x h1 h2
    simp only [pairSet, mem_product, mem_filter] at h1 h2
    exact hbc (blk_unique h1.1.1 h2.1.1)
  have := card_le_card hsub
  rw [card_biUnion hdisj] at this
  refine le_trans (le_of_eq ?_) this
  apply sum_congr rfl; intro b _
  simp only [pairSet, card_product, inB, outB]

def change (V : Finset ℤ) (a : ℤ) (W : ℕ) (b : ℕ) : Prop := ¬ (maj V a W b ↔ maj V a W (b + 1))

/-- Opposite pairs between neighbouring blocks with a change of majority. -/
theorem between_le (hW : 1 ≤ W) [DecidablePred (change V a W)] :
    ∑ b ∈ (range (n - 1)).filter (change V a W),
      (inB V a W b * outB V a W (b + 1) + inB V a W (b + 1) * outB V a W b) ≤ (Qs V a W n).card := by
  classical
  set C := (range (n - 1)).filter (change V a W)
  have hsub : C.biUnion (fun b => pairSet V a W b 1 ∪ pairSet V a W b 2) ⊆ Qs V a W n := by
    intro x hx
    obtain ⟨b, hb, hx⟩ := mem_biUnion.1 hx
    have := mem_range.1 (mem_filter.1 hb).1
    exact pair12_sub (by omega) hW hx
  have hdisj : Set.PairwiseDisjoint (C : Set ℕ) (fun b => pairSet V a W b 1 ∪ pairSet V a W b 2) := by
    intro b _ c _ hbc
    rw [Function.onFun, disjoint_left]
    intro x h1 h2
    rcases mem_union.1 h1 with h1 | h1 <;> rcases mem_union.1 h2 with h2 | h2 <;>
      simp only [pairSet, mem_product, mem_filter] at h1 h2 <;>
      have e1 := blk_unique h1.1.1 h2.1.1 <;> have e2 := blk_unique h1.2.1 h2.2.1 <;> omega
  have h12 : ∀ b, Disjoint (pairSet V a W b 1) (pairSet V a W b 2) := by
    intro b
    rw [disjoint_left]; intro x h1 h2
    simp only [pairSet, mem_product, mem_filter] at h1 h2
    have := blk_unique h1.1.1 h2.1.1; omega
  have := card_le_card hsub
  rw [card_biUnion hdisj] at this
  refine le_trans (le_of_eq ?_) this
  apply sum_congr rfl; intro b _
  rw [card_union_of_disjoint (h12 b)]
  simp only [pairSet, card_product, inB, outB]

/-- **Minority points** (TIPS l.33): `W · Σ min ≤ 2 |Q|`. -/
theorem minority_le (hW : 1 ≤ W) :
    W * ∑ b ∈ range n, min (inB V a W b) (outB V a W b) ≤ 2 * (Qs V a W n).card := by
  have h := within_le (V := V) (a := a) (n := n) hW
  rw [mul_sum]
  refine le_trans (sum_le_sum fun b _ => ?_) (by rw [← mul_sum]; exact Nat.mul_le_mul_left 2 h)
  have hs := in_add_out (V := V) (a := a) (W := W) b
  rcases le_total (inB V a W b) (outB V a W b) with h1 | h1
  · rw [min_eq_left h1]; nlinarith
  · rw [min_eq_right h1]; nlinarith

/-- **Changes of majority** (TIPS l.33): `W² · #changes ≤ 4 |Q|`. -/
theorem changes_le (hW : 1 ≤ W) [DecidablePred (change V a W)] :
    W * W * ((range (n - 1)).filter (change V a W)).card ≤ 4 * (Qs V a W n).card := by
  have h := between_le (V := V) (a := a) (n := n) hW
  have key : ∀ b ∈ (range (n - 1)).filter (change V a W),
      W * W ≤ 4 * (inB V a W b * outB V a W (b + 1) + inB V a W (b + 1) * outB V a W b) := by
    intro b hb
    have hc := (mem_filter.1 hb).2
    have s0 := in_add_out (V := V) (a := a) (W := W) b
    have s1 := in_add_out (V := V) (a := a) (W := W) (b + 1)
    unfold change maj at hc
    by_cases h0 : outB V a W b ≤ inB V a W b
    · have h1 : ¬ outB V a W (b + 1) ≤ inB V a W (b + 1) := fun h => hc ⟨fun _ => h, fun _ => h0⟩
      push Not at h1
      nlinarith
    · have h1 : outB V a W (b + 1) ≤ inB V a W (b + 1) := by
        by_contra h; exact hc ⟨fun h' => absurd h' h0, fun h' => absurd h' h⟩
      push Not at h0
      nlinarith
  calc W * W * ((range (n - 1)).filter (change V a W)).card
      = ∑ _b ∈ (range (n - 1)).filter (change V a W), W * W := by rw [sum_const, smul_eq_mul, mul_comm]
    _ ≤ ∑ b ∈ (range (n - 1)).filter (change V a W),
          4 * (inB V a W b * outB V a W (b + 1) + inB V a W (b + 1) * outB V a W b) := sum_le_sum key
    _ = 4 * ∑ b ∈ (range (n - 1)).filter (change V a W),
          (inB V a W b * outB V a W (b + 1) + inB V a W (b + 1) * outB V a W b) := by rw [mul_sum]
    _ ≤ 4 * (Qs V a W n).card := Nat.mul_le_mul_left 4 h

/-- Exits of step `s` inside the range, forward and backward. -/
def fwd (V : Finset ℤ) (a : ℤ) (W n : ℕ) (s : ℤ) : ℕ :=
  ((rng a W n).filter (fun u => u ∈ V ∧ u + s ∈ rng a W n ∧ u + s ∉ V)).card
def bwd (V : Finset ℤ) (a : ℤ) (W n : ℕ) (s : ℤ) : ℕ :=
  ((rng a W n).filter (fun u => u ∈ V ∧ u - s ∈ rng a W n ∧ u - s ∉ V)).card

theorem Q_le_exits : (Qs V a W n).card ≤ ∑ s ∈ Icc (1 : ℤ) (2 * W - 1), (fwd V a W n s + bwd V a W n s) := by
  classical
  set F := fun s : ℤ => (rng a W n).filter (fun u => u ∈ V ∧ u + s ∈ rng a W n ∧ u + s ∉ V)
  set B := fun s : ℤ => (rng a W n).filter (fun u => u ∈ V ∧ u - s ∈ rng a W n ∧ u - s ∉ V)
  have hsub : Qs V a W n ⊆ (Icc (1 : ℤ) (2 * W - 1)).biUnion
      (fun s => (F s).image (fun u => (u, u + s)) ∪ (B s).image (fun u => (u, u - s))) := by
    rintro ⟨u, w⟩ hx
    simp only [Qs, mem_filter, mem_product] at hx
    obtain ⟨⟨hu, hw⟩, huV, hwV, hd⟩ := hx
    have hne : u ≠ w := fun h => hwV (h ▸ huV)
    rw [abs_lt] at hd
    rw [mem_biUnion]
    rcases lt_or_gt_of_ne hne with h | h
    · refine ⟨w - u, mem_Icc.2 ⟨by omega, by omega⟩, mem_union_left _ (mem_image.2 ⟨u, ?_, by simp⟩)⟩
      simp only [F, mem_filter]
      exact ⟨hu, huV, by rwa [show u + (w - u) = w by ring], by rwa [show u + (w - u) = w by ring]⟩
    · refine ⟨u - w, mem_Icc.2 ⟨by omega, by omega⟩, mem_union_right _ (mem_image.2 ⟨u, ?_, by simp⟩)⟩
      simp only [B, mem_filter]
      exact ⟨hu, huV, by rwa [show u - (u - w) = w by ring], by rwa [show u - (u - w) = w by ring]⟩
  refine (card_le_card hsub).trans (card_biUnion_le.trans (sum_le_sum fun s _ => ?_))
  refine (card_union_le _ _).trans (Nat.add_le_add card_image_le card_image_le)

end Blocks

end BridgePlan.HalfA

-- ===== ShiftCost =====

/-!
# Shift costs of integer sets (SMOOTH "The charge", TIPS (3))

`wcost V u = |(V + u) \ V|`: subadditive, even, zero at `0`. `shift_exits`: if `Y + u` avoids
`Q − Z` (`Y, Z ⊆ [0, Q]`), then `#{y ∈ Y : y + u ∉ Y} ≤ u + (Q + 1 − |Y| − |Z|)` (at most `u` exits past
`Q`, the others land in the reflection slack).
-/

namespace BridgePlan.HalfA

namespace Blocks

open Finset

def wcost (V : Finset ℤ) (u : ℤ) : ℕ := ((V.image (· + u)) \ V).card

theorem wcost_eq (V : Finset ℤ) (u : ℤ) : wcost V u = (V.filter (fun x => x + u ∉ V)).card := by
  unfold wcost
  rw [show (V.image (· + u)) \ V = (V.filter (fun x => x + u ∉ V)).image (· + u) by
    ext y; simp only [mem_sdiff, mem_image, mem_filter]
    constructor
    · rintro ⟨⟨x, hx, rfl⟩, hy⟩; exact ⟨x, ⟨hx, hy⟩, rfl⟩
    · rintro ⟨x, ⟨hx, hy⟩, rfl⟩; exact ⟨⟨x, hx, rfl⟩, hy⟩]
  exact card_image_of_injective _ (fun a b h => by simpa using h)

theorem wcost_zero (V : Finset ℤ) : wcost V 0 = 0 := by
  rw [wcost_eq]; simp

theorem wcost_add (V : Finset ℤ) (a b : ℤ) : wcost V (a + b) ≤ wcost V a + wcost V b := by
  classical
  rw [wcost_eq, wcost_eq, wcost_eq]
  have hsub : V.filter (fun x => x + (a + b) ∉ V) ⊆
      V.filter (fun x => x + a ∉ V) ∪ (V.filter (fun x => x + b ∉ V)).image (· - a) := by
    intro x hx
    rw [mem_filter] at hx
    by_cases h : x + a ∈ V
    · refine mem_union_right _ (mem_image.2 ⟨x + a, mem_filter.2 ⟨h, ?_⟩, by ring⟩)
      rw [show x + a + b = x + (a + b) by ring]; exact hx.2
    · exact mem_union_left _ (mem_filter.2 ⟨hx.1, h⟩)
  exact (card_le_card hsub).trans ((card_union_le _ _).trans (Nat.add_le_add_left card_image_le _))

theorem wcost_neg (V : Finset ℤ) (u : ℤ) : wcost V (-u) = wcost V u := by
  unfold wcost
  have h1 := card_sdiff_add_card_inter (V.image (· + u)) V
  have h2 := card_sdiff_add_card_inter (V.image (· + -u)) V
  have hc : ∀ w : ℤ, (V.image (· + w)).card = V.card := fun w =>
    card_image_of_injective _ (fun a b h => by simpa using h)
  have h3 := card_sdiff_add_card_inter V (V.image (· + u))
  have hint : (V.image (· + -u) ∩ V).card = (V ∩ V.image (· + u)).card := by
    rw [show V.image (· + -u) ∩ V = (V ∩ V.image (· + u)).image (· + -u) by
      ext y; simp only [mem_inter, mem_image]
      constructor
      · rintro ⟨⟨x, hx, rfl⟩, hy⟩; exact ⟨x, ⟨hx, ⟨x + -u, hy, by ring⟩⟩, rfl⟩
      · rintro ⟨x, ⟨hx, ⟨z, hz, hzx⟩⟩, rfl⟩
        exact ⟨⟨x, hx, rfl⟩, by rw [← hzx]; simpa using hz⟩]
    exact card_image_of_injective _ (fun a b h => by simpa using h)
  rw [hc] at h1 h2
  rw [inter_comm] at h1
  omega

/-- Exits of `Y` under a shift `u ≥ 0` that avoids the reflected partner. -/
theorem shift_exits (Y Z : Finset ℤ) (Q u : ℤ) (hu : 0 ≤ u) (hQ : 0 ≤ Q) (hY : ∀ y ∈ Y, 0 ≤ y ∧ y ≤ Q)
    (hZ : ∀ z ∈ Z, 0 ≤ z ∧ z ≤ Q) (hav : ∀ y ∈ Y, ∀ z ∈ Z, y + u + z ≠ Q) (hYZ : ∀ y ∈ Y, ∀ z ∈ Z, y + z ≠ Q) :
    ((Y.filter (fun y => y + u ∉ Y)).card : ℤ) ≤ u + (Q + 1 - Y.card - Z.card) := by
  classical
  set R := Z.image (fun z => Q - z)
  have hR : R.card = Z.card := card_image_of_injective _ (fun a b h => by simpa using h)
  set A := (Y.filter (fun y => y + u ∉ Y)).filter (fun y => y + u ≤ Q)
  set B := (Y.filter (fun y => y + u ∉ Y)).filter (fun y => ¬ y + u ≤ Q)
  have hsplit := card_filter_add_card_filter_not (s := Y.filter (fun y => y + u ∉ Y)) (fun y => y + u ≤ Q)
  -- `A + u` lands in the slack
  have hA : (A.image (· + u)) ∪ Y ∪ R ⊆ Icc 0 Q := by
    intro x hx
    simp only [mem_union, mem_image, R, A, mem_filter] at hx
    rcases hx with (⟨y, ⟨⟨hy, -⟩, hle⟩, rfl⟩ | hx) | ⟨z, hz, rfl⟩
    · have := hY y hy; exact mem_Icc.2 ⟨by omega, hle⟩
    · have := hY x hx; exact mem_Icc.2 this
    · have := hZ z hz; exact mem_Icc.2 ⟨by omega, by omega⟩
  have d1 : Disjoint (A.image (· + u)) Y := by
    rw [disjoint_left]; intro x hx hxY
    simp only [mem_image, A, mem_filter] at hx
    obtain ⟨y, ⟨⟨_, hn⟩, _⟩, rfl⟩ := hx; exact hn hxY
  have d2 : Disjoint (A.image (· + u) ∪ Y) R := by
    rw [disjoint_left]; intro x hx hxR
    simp only [R, mem_image] at hxR
    obtain ⟨z, hz, rfl⟩ := hxR
    rcases mem_union.1 hx with hx | hx
    · simp only [mem_image, A, mem_filter] at hx
      obtain ⟨y, ⟨⟨hy, _⟩, _⟩, hyz⟩ := hx
      exact hav y hy z hz (by omega)
    · exact hYZ _ hx z hz (by ring)
  have hc := card_le_card hA
  rw [card_union_of_disjoint d2, card_union_of_disjoint d1, card_image_of_injective _
    (fun a b h => by simpa using h), hR, Int.card_Icc] at hc
  -- `B` has at most `u` elements
  have hB : B ⊆ Icc (Q - u + 1) Q := by
    intro y hy
    simp only [B, mem_filter] at hy
    have := hY y hy.1.1; exact mem_Icc.2 ⟨by omega, this.2⟩
  have hBc := card_le_card hB
  rw [Int.card_Icc] at hBc
  have e1 : ((Q + 1 - 0).toNat : ℤ) = Q + 1 := by rw [sub_zero]; exact Int.toNat_of_nonneg (by omega)
  have e2 : (((Q + 1 - (Q - u + 1)).toNat : ℕ) : ℤ) = u := by
    rw [Int.toNat_of_nonneg (by omega)]; ring
  have hBc' : (B.card : ℤ) ≤ u := by rw [← e2]; exact_mod_cast hBc
  have hc' : ((A.card : ℕ) : ℤ) + Y.card + Z.card ≤ Q + 1 := by
    rw [← e1]; exact_mod_cast hc
  have hs' : (A.card : ℤ) + B.card = (Y.filter (fun y => y + u ∉ Y)).card := by exact_mod_cast hsplit
  omega

/-- The residue class `r` mod `g` of `V`, reindexed: `k ∈ cls V g r ↔ r + g k ∈ V`. -/
def cls (V : Finset ℤ) (g r : ℤ) : Finset ℤ := (V.filter (fun x => g ∣ x - r)).image (fun x => (x - r) / g)

theorem mem_cls {V : Finset ℤ} {g r k : ℤ} (hg : g ≠ 0) : k ∈ cls V g r ↔ r + g * k ∈ V := by
  unfold cls
  simp only [mem_image, mem_filter]
  constructor
  · rintro ⟨x, ⟨hx, ⟨m, hm⟩⟩, rfl⟩
    rw [hm, Int.mul_ediv_cancel_left _ hg]
    rwa [show r + g * m = x by omega]
  · intro h
    exact ⟨r + g * k, ⟨h, ⟨k, by ring⟩⟩, by rw [show r + g * k - r = g * k by ring, Int.mul_ediv_cancel_left _ hg]⟩

theorem fwd_cls_le {V : Finset ℤ} {g r : ℤ} (hg : g ≠ 0) (a : ℤ) (W n : ℕ) (s : ℤ) :
    fwd (cls V g r) a W n s ≤ wcost V (s * g) := by
  rw [wcost_eq]
  unfold fwd
  refine card_le_card_of_injOn (fun k => r + g * k) (fun k hk => ?_) (fun k _ k' _ h => ?_)
  · simp only [coe_filter, Set.mem_setOf_eq] at hk ⊢
    obtain ⟨-, h1, -, h3⟩ := hk
    rw [mem_cls hg] at h1 h3
    exact ⟨h1, by rwa [show r + g * k + s * g = r + g * (k + s) by ring]⟩
  · simp only at h
    exact mul_left_cancel₀ hg (by linarith)

theorem bwd_cls_le {V : Finset ℤ} {g r : ℤ} (hg : g ≠ 0) (a : ℤ) (W n : ℕ) (s : ℤ) :
    bwd (cls V g r) a W n s ≤ wcost V (s * g) := by
  rw [← wcost_neg, wcost_eq]
  unfold bwd
  refine card_le_card_of_injOn (fun k => r + g * k) (fun k hk => ?_) (fun k _ k' _ h => ?_)
  · simp only [coe_filter, Set.mem_setOf_eq] at hk ⊢
    obtain ⟨-, h1, -, h3⟩ := hk
    rw [mem_cls hg] at h1 h3
    exact ⟨h1, by rwa [show r + g * k + -(s * g) = r + g * (k - s) by ring]⟩
  · simp only at h
    exact mul_left_cancel₀ hg (by linarith)

/-- **Per residue class**: the opposite pairs of the class `r` mod `g` are bounded by shift costs. -/
theorem Q_cls_le {V : Finset ℤ} {g r : ℤ} (hg : g ≠ 0) (a : ℤ) (W n : ℕ) :
    (Qs (cls V g r) a W n).card ≤ ∑ s ∈ Icc (1 : ℤ) (2 * W - 1), 2 * wcost V (s * g) := by
  refine Q_le_exits.trans (sum_le_sum fun s _ => ?_)
  have := fwd_cls_le (V := V) (r := r) hg a W n s
  have := bwd_cls_le (V := V) (r := r) hg a W n s
  omega

end Blocks

end BridgePlan.HalfA

