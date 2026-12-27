import P.Bridge.HalfA.Step2
import P.Bridge.HalfA.Transl

-- ===== ClassBlocks =====

/-!
# ENDPOINT (E3): blocks per residue class (ENDPOINT l.47–51)

For a set `V` with step costs `wcost V (jg) ≤ B` (`0 ≤ j ≤ 2W`), every residue class `cls V g r` split
into blocks of `W` class indices has at most `2(2W − 1)B` opposite pairs, hence at most `4(2W − 1)B/W`
minority points and `8(2W − 1)B/W²` changes of majority.
-/

open Finset

namespace BridgePlan.HalfA

namespace Blocks

/-- Opposite pairs of one class from the step costs. -/
theorem cls_Q_le {V : Finset ℤ} {g r : ℤ} (hg : g ≠ 0) {W : ℕ} (hW : 1 ≤ W) (n : ℕ) {B : ℤ}
    (hcost : ∀ j : ℤ, 0 ≤ j → j ≤ 2 * W → (wcost V (j * g) : ℤ) ≤ B) :
    ((Qs (cls V g r) 0 W n).card : ℤ) ≤ 2 * (2 * W - 1) * B := by
  have h := Q_cls_le (V := V) (r := r) hg 0 W n
  have h' : ((Qs (cls V g r) 0 W n).card : ℤ) ≤ ∑ s ∈ Icc (1 : ℤ) (2 * W - 1), (2 * wcost V (s * g) : ℤ) := by
    exact_mod_cast h
  have h2 : (∑ s ∈ Icc (1 : ℤ) (2 * W - 1), (2 * wcost V (s * g) : ℤ)) ≤ ∑ _s ∈ Icc (1 : ℤ) (2 * W - 1), 2 * B :=
    sum_le_sum fun s hs => by rw [mem_Icc] at hs; have := hcost s (by omega) (by omega); linarith
  rw [sum_const, Int.card_Icc, nsmul_eq_mul] at h2
  have : ((2 * (W : ℤ) - 1 + 1 - 1).toNat : ℤ) = 2 * W - 1 := by omega
  rw [this] at h2
  linarith

/-- Minority points of one class. -/
theorem cls_minority_le {V : Finset ℤ} {g r : ℤ} (hg : g ≠ 0) {W : ℕ} (hW : 1 ≤ W) (n : ℕ) {B : ℤ}
    (hcost : ∀ j : ℤ, 0 ≤ j → j ≤ 2 * W → (wcost V (j * g) : ℤ) ≤ B) :
    (W : ℤ) * ∑ b ∈ range n, (min (inB (cls V g r) 0 W b) (outB (cls V g r) 0 W b) : ℤ) ≤ 4 * (2 * W - 1) * B := by
  have h := minority_le (V := cls V g r) (a := 0) (n := n) hW
  have hQ := cls_Q_le (r := r) hg hW n hcost
  have : ((W : ℤ) * ∑ b ∈ range n, (min (inB (cls V g r) 0 W b) (outB (cls V g r) 0 W b) : ℤ)) ≤
      2 * ((Qs (cls V g r) 0 W n).card : ℤ) := by exact_mod_cast h
  linarith

/-- Changes of majority of one class. -/
theorem cls_changes_le {V : Finset ℤ} {g r : ℤ} (hg : g ≠ 0) {W : ℕ} (hW : 1 ≤ W) (n : ℕ) {B : ℤ}
    [DecidablePred (change (cls V g r) 0 W)]
    (hcost : ∀ j : ℤ, 0 ≤ j → j ≤ 2 * W → (wcost V (j * g) : ℤ) ≤ B) :
    (W : ℤ) * W * ((range (n - 1)).filter (change (cls V g r) 0 W)).card ≤ 8 * (2 * W - 1) * B := by
  have h := changes_le (V := cls V g r) (a := 0) (n := n) hW
  have hQ := cls_Q_le (r := r) hg hW n hcost
  have : ((W : ℤ) * W * ((range (n - 1)).filter (change (cls V g r) 0 W)).card) ≤
      4 * ((Qs (cls V g r) 0 W n).card : ℤ) := by exact_mod_cast h
  linarith

end Blocks

-- ===== SelectScaleTagged =====

/-- `select_scale` for tagged points (a position map `f`), so that points of different domains at the same
position are counted separately. -/
theorem select_scale_gen {α : Type*} [DecidableEq α] {W : ℤ} (hW : 0 < W) (ch : Finset ℤ) (M : Finset α) (f : α → ℤ)
    (t₀ t₁ : ℕ)
    (hcount : 22 * (ch.card : ℤ) * W + 100 * M.card < ((t₁ + 1 - t₀ : ℕ) : ℤ) * W) (ht : t₀ ≤ t₁ + 1) :
    ∃ t ∈ Icc t₀ t₁, (∀ x ∈ ch, ¬ (2 ^ t * W ≤ 2 ^ 20 * x ∧ x ≤ 2 ^ (t + 1) * W)) ∧
      100 * ((M.filter (fun x => 2 ^ t * W < 2 * f x ∧ f x ≤ 2 ^ t * W)).card : ℤ) ≤ W := by
  classical
  set I := Icc t₀ t₁
  set bad1 := I.filter (fun t => ∃ x ∈ ch, 2 ^ t * W ≤ 2 ^ 20 * x ∧ x ≤ 2 ^ (t + 1) * W)
  set bad2 := I.filter (fun t => W < 100 * ((M.filter (fun x => 2 ^ t * W < 2 * f x ∧ f x ≤ 2 ^ t * W)).card : ℤ))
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
  set Mt : ℕ → Finset α := fun t => M.filter (fun x => 2 ^ t * W < 2 * f x ∧ f x ≤ 2 ^ t * W)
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

-- ===== ConstMajority =====

namespace Blocks

/-- No change of majority between consecutive inner blocks ⇒ one majority on all inner blocks. -/
theorem const_of_no_change {V : Finset ℤ} {W nb : ℕ} {A B : ℤ}
    (hno : ∀ b : ℕ, b ∈ inner W nb A B → b + 1 ∈ inner W nb A B → ¬ change V 0 W b) :
    ∀ k ∈ inner W nb A B, ∀ k' ∈ inner W nb A B, (maj V 0 W k ↔ maj V 0 W k') := by
  -- inner blocks form an interval
  have hint : ∀ k k' m : ℕ, k ∈ inner W nb A B → k' ∈ inner W nb A B → k ≤ m → m ≤ k' → m ∈ inner W nb A B := by
    intro k k' m hk hk' h1 h2
    simp only [inner, mem_filter, mem_range] at hk hk' ⊢
    refine ⟨by omega, ?_, ?_⟩
    · have : (k : ℤ) * W ≤ (m : ℤ) * W := by exact_mod_cast Nat.mul_le_mul_right W h1
      linarith [hk.2.1]
    · have : ((m : ℤ) + 1) * W ≤ ((k' : ℤ) + 1) * W := by
        have : (m + 1) * W ≤ (k' + 1) * W := Nat.mul_le_mul_right W (by omega)
        exact_mod_cast this
      linarith [hk'.2.2]
  have step : ∀ k ∈ inner W nb A B, ∀ d : ℕ, k + d ∈ inner W nb A B → (maj V 0 W k ↔ maj V 0 W (k + d)) := by
    intro k hk d
    induction d with
    | zero => intro _; exact Iff.rfl
    | succ d ih =>
      intro hkd
      have hm : k + d ∈ inner W nb A B := hint k (k + d + 1) (k + d) hk hkd (by omega) (by omega)
      have h1 := ih hm
      have h2 := hno (k + d) hm hkd
      unfold change at h2
      rw [show k + (d + 1) = k + d + 1 by omega]
      exact h1.trans (not_not.1 h2)
  intro k hk k' hk'
  rcases le_total k k' with h | h
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
    exact step k hk d hk'
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
    exact (step k' hk' d hk).symm

end Blocks

namespace Blocks

/-- **Label of one class on a window** (ENDPOINT l.47–53): with step costs `≤ B₀` and no change of majority
among the inner blocks of `(A, B]`, the class has few points or few holes there. -/
theorem cls_label {V : Finset ℤ} {g r : ℤ} (hg : g ≠ 0) {W : ℕ} (hW : 1 ≤ W) (nb : ℕ) {B₀ : ℤ}
    (hcost : ∀ j : ℤ, 0 ≤ j → j ≤ 2 * W → (wcost V (j * g) : ℤ) ≤ B₀) {A B : ℤ} (hA : -1 ≤ A)
    (hB : B < (nb : ℤ) * W)
    (hno : ∀ b : ℕ, b ∈ inner W nb A B → b + 1 ∈ inner W nb A B → ¬ change (cls V g r) 0 W b) :
    (W : ℤ) * cntI (cls V g r) A B ≤ 4 * (2 * W - 1) * B₀ + 2 * W * W ∨
      (W : ℤ) * ((B - A) - cntI (cls V g r) A B) ≤ 4 * (2 * W - 1) * B₀ + 2 * W * W := by
  have hlab := label_of_const (V := cls V g r) hW hA hB (const_of_no_change hno)
  have hmin := cls_minority_le (r := r) hg hW nb hcost
  have hW0 : (0 : ℤ) ≤ W := by positivity
  rcases hlab with h | h
  · left; nlinarith
  · right; nlinarith

end Blocks

-- ===== MinoritySet =====

namespace Blocks

open Classical in
/-- Minority elements of the blocks `b < nb`: holes in majority-in blocks, points in majority-out blocks. -/
noncomputable def minI (V : Finset ℤ) (W nb : ℕ) : Finset ℤ :=
  (range nb).biUnion (fun b => (blk 0 W b).filter (fun k => if maj V 0 W b then k ∉ V else k ∈ V))

theorem minI_card {V : Finset ℤ} {W nb : ℕ} :
    ((minI V W nb).card : ℤ) ≤ ∑ b ∈ range nb, (min (inB V 0 W b) (outB V 0 W b) : ℤ) := by
  classical
  unfold minI
  have h := card_biUnion_le (s := range nb)
    (t := fun b => (blk 0 W b).filter (fun k => if maj V 0 W b then k ∉ V else k ∈ V))
  have h2 : ∀ b ∈ range nb, ((blk 0 W b).filter (fun k => if maj V 0 W b then k ∉ V else k ∈ V)).card =
      min (inB V 0 W b) (outB V 0 W b) := by
    intro b _
    by_cases hm : maj V 0 W b
    · simp only [hm, if_true]
      unfold maj at hm
      rw [min_eq_right hm]; rfl
    · simp only [hm, if_false]
      unfold maj at hm
      push Not at hm
      rw [min_eq_left hm.le]; rfl
  rw [sum_congr rfl h2] at h
  exact_mod_cast h

/-- A point of a majority-out block is a minority element. -/
theorem mem_minI {V : Finset ℤ} {W nb : ℕ} {b : ℕ} (hb : b < nb) (hm : ¬ maj V 0 W b) {k : ℤ}
    (hk : k ∈ blk 0 W b) (hkV : k ∈ V) : k ∈ minI V W nb := by
  classical
  unfold minI
  exact mem_biUnion.2 ⟨b, mem_range.2 hb, mem_filter.2 ⟨hk, by simp only [hm, if_false]; exact hkV⟩⟩

end Blocks

namespace Blocks

/-- **One class on a window, with its label**: either every inner block is majority-out (empty) and the
window has at most `m + 2W` points, or every inner block is majority-in (full) and at most `m + 2W` holes. -/
theorem class_window {V : Finset ℤ} {W nb : ℕ} (hW : 1 ≤ W) {A B : ℤ} (hA : -1 ≤ A) (hB : B < (nb : ℤ) * W)
    (hno : ∀ b : ℕ, b ∈ inner W nb A B → b + 1 ∈ inner W nb A B → ¬ change V 0 W b) :
    ((∀ b ∈ inner W nb A B, ¬ maj V 0 W b) ∧
      (cntI V A B : ℤ) ≤ ∑ k ∈ range nb, (min (inB V 0 W k) (outB V 0 W k) : ℤ) + 2 * W) ∨
    ((∀ b ∈ inner W nb A B, maj V 0 W b) ∧
      (B - A) - cntI V A B ≤ ∑ k ∈ range nb, (min (inB V 0 W k) (outB V 0 W k) : ℤ) + 2 * W) := by
  have hconst := const_of_no_change hno
  by_cases hne : (inner W nb A B).Nonempty
  · obtain ⟨k₀, hk₀⟩ := hne
    by_cases hmaj : maj V 0 W k₀
    · right
      have hall : ∀ k ∈ inner W nb A B, maj V 0 W k := fun k hk => (hconst k₀ hk₀ k hk).1 hmaj
      refine ⟨hall, ?_⟩
      have h1 := sum_maj (V := V) hW hall
      have h2 := cnt_ge (V := V) (nb := nb) hW A B
      have h3 := inner_card (nb := nb) hW A B hA hB
      have h2' : (∑ k ∈ inner W nb A B, (inB V 0 W k : ℤ)) ≤ cntI V A B := by exact_mod_cast h2
      linarith
    · left
      have hall : ∀ k ∈ inner W nb A B, ¬ maj V 0 W k := fun k hk hk' => hmaj ((hconst k₀ hk₀ k hk).2 hk')
      exact ⟨hall, region_count hW hA hB fun k hk hk' => hall k hk hk'⟩
  · left
    have hall : ∀ k ∈ inner W nb A B, ¬ maj V 0 W k := fun k hk => absurd ⟨k, hk⟩ hne
    exact ⟨hall, region_count hW hA hB fun k hk hk' => hall k hk hk'⟩

end Blocks

-- ===== ScaleLabels =====

namespace Blocks

open Classical in
/-- Empty label of the class `r` of `V` at the scale `N` (all inner blocks of the class window majority-out). -/
def EmptyAt (V : Finset ℤ) (g r : ℤ) (W nb : ℕ) (N : ℤ) : Prop :=
  ∀ b ∈ inner W nb (N / (2 ^ 20 * g)) (2 * N / g - 1), ¬ maj (cls V g r) 0 W b

open Classical in
/-- Points of the class `r` of `V` in `(N/2, N]`. -/
noncomputable def tailPts (V : Finset ℤ) (g r N : ℤ) : Finset ℤ :=
  V.filter (fun x => g ∣ x - r ∧ N < 2 * x ∧ x ≤ N)

/-- A point of an empty class in `(N/2, N]` is a minority element of its block. -/
theorem tail_minority {V : Finset ℤ} {g r : ℤ} (hg : 1 ≤ g) (hr : 0 ≤ r ∧ r < g) {W nb : ℕ} (hW : 1 ≤ W)
    {N : ℤ} (hN : 2 ^ 22 * g * W ≤ N) (hnb : 2 * N < (nb : ℤ) * W) (hE : EmptyAt V g r W nb N)
    {x : ℤ} (hx : x ∈ tailPts V g r N) : (x - r) / g ∈ minI (cls V g r) W nb := by
  simp only [tailPts, mem_filter] at hx
  obtain ⟨hxV, ⟨m, hm⟩, h1, h2⟩ := hx
  have hg0 : g ≠ 0 := by omega
  have hk : (x - r) / g = m := by rw [hm, Int.mul_ediv_cancel_left _ hg0]
  rw [hk]
  have hW0 : (0 : ℤ) < W := by exact_mod_cast hW
  -- the block of `m`
  have hm0 : 0 ≤ m := by nlinarith
  set b : ℕ := (m / W).toNat with hb
  have hbm : (b : ℤ) = m / W := by rw [hb]; exact Int.toNat_of_nonneg (Int.ediv_nonneg hm0 hW0.le)
  have hblk1 : (b : ℤ) * W ≤ m := by rw [hbm]; exact Int.ediv_mul_le m hW0.ne'
  have hblk2 : m < ((b : ℤ) + 1) * W := by rw [hbm]; have := Int.lt_ediv_add_one_mul_self m hW0; linarith
  have hgm : g * m ≤ N := by linarith
  have hgm2 : N < 2 * (r + g * m) := by linarith
  have hNg : N / (2 ^ 20 * g) * (2 ^ 20 * g) ≤ N := Int.ediv_mul_le N (by positivity)
  have hNg2 : (2 * N / g) * g > 2 * N - g := by have := Int.lt_ediv_add_one_mul_self (2 * N) (by omega : 0 < g); linarith
  have hin : b ∈ inner W nb (N / (2 ^ 20 * g)) (2 * N / g - 1) := by
    simp only [inner, mem_filter, mem_range]
    refine ⟨?_, ?_, ?_⟩
    · have : ((b : ℤ) + 1) * W ≤ 2 * N / g := by nlinarith
      have : (b : ℤ) * W < nb * W := by nlinarith
      exact_mod_cast (lt_of_mul_lt_mul_right this hW0.le : (b : ℤ) < nb)
    · nlinarith
    · nlinarith
  have hbnb : b < nb := (mem_range.1 (mem_filter.1 hin).1)
  refine mem_minI hbnb (hE b hin) ?_ ?_
  · simp only [blk, mem_Ico]; push_cast; constructor <;> linarith
  · rw [mem_cls hg0, ← hm]; rwa [show r + (x - r) = x by ring]

end Blocks

namespace Blocks

open Classical in
/-- **Labels at one scale** (ENDPOINT l.47–53): for a family of sets with step costs `≤ B₀`, some scale
`N = 2^t W`, `t₀ ≤ t ≤ t₁`, makes every class `r < g` of every set empty or full on its window
`(N/(2^20 g), 2N/g − 1]` (class indices), and the points of the empty classes in `(N/2, N]` number at most
`W/100`. -/
theorem scale_labels {ι : Type*} [Fintype ι] [DecidableEq ι] (dom : ι → Finset ℤ) {g : ℤ} (hg : 1 ≤ g)
    {W : ℕ} (hW : 1 ≤ W) {B₀ : ℤ}
    (hcost : ∀ d (j : ℤ), 0 ≤ j → j ≤ 2 * W → (wcost (dom d) (j * g) : ℤ) ≤ B₀) (t₀ t₁ : ℕ)
    (ht : t₀ ≤ t₁ + 1) (ht0 : 2 ^ 22 * g ≤ 2 ^ t₀) (nb : ℕ) (hnb : 2 * (2 ^ t₁ * W) < (nb : ℤ) * W)
    (hT : 576 * (Fintype.card ι * g) * (2 * W - 1) * B₀ < ((t₁ + 1 - t₀ : ℕ) : ℤ) * W * W) :
    ∃ t ∈ Icc t₀ t₁,
      (∀ d, ∀ r ∈ Ico (0 : ℤ) g,
        (EmptyAt (dom d) g r W nb (2 ^ t * W) ∧
          (W : ℤ) * cntI (cls (dom d) g r) ((2 ^ t * W : ℤ) / (2 ^ 20 * g)) (2 * (2 ^ t * W) / g - 1) ≤
            4 * (2 * W - 1) * B₀ + 2 * W * W) ∨
        ((∀ b ∈ inner W nb ((2 ^ t * W : ℤ) / (2 ^ 20 * g)) (2 * (2 ^ t * W) / g - 1),
            maj (cls (dom d) g r) 0 W b) ∧
          (W : ℤ) * (((2 * (2 ^ t * W) / g - 1) - (2 ^ t * W : ℤ) / (2 ^ 20 * g)) -
            cntI (cls (dom d) g r) ((2 ^ t * W : ℤ) / (2 ^ 20 * g)) (2 * (2 ^ t * W) / g - 1)) ≤
            4 * (2 * W - 1) * B₀ + 2 * W * W)) ∧
      100 * ∑ pr ∈ (univ ×ˢ Ico (0 : ℤ) g).filter (fun pr => EmptyAt (dom pr.1) g pr.2 W nb (2 ^ t * W)),
          ((tailPts (dom pr.1) g pr.2 (2 ^ t * W)).card : ℤ) ≤ W := by
  classical
  have hg0 : g ≠ 0 := by omega
  have hW0 : (0 : ℤ) < W := by exact_mod_cast hW
  set Cls : Finset (ι × ℤ) := (univ : Finset ι) ×ˢ Ico (0 : ℤ) g with hClsdef
  have hCls : (Cls.card : ℤ) = Fintype.card ι * g := by
    rw [hClsdef, card_product, card_univ, Int.card_Ico]; push_cast; rw [Int.toNat_of_nonneg (by omega)]; ring
  set chg : ι × ℤ → Finset ℕ := fun pr => (range (nb - 1)).filter (change (cls (dom pr.1) g pr.2) 0 W)
  set ch : Finset ℤ := Cls.biUnion (fun pr => (chg pr).image (fun (b : ℕ) => pr.2 + g * (((b : ℤ) + 1) * W)))
  set M : Finset (ι × ℤ × ℤ) :=
    Cls.biUnion (fun pr => (minI (cls (dom pr.1) g pr.2) W nb).image (fun k => (pr.1, pr.2, k)))
  set f : ι × ℤ × ℤ → ℤ := fun m => m.2.1 + g * m.2.2
  -- counts
  have hch : (W : ℤ) * W * ch.card ≤ Cls.card * (8 * (2 * W - 1) * B₀) := by
    have h1 : (ch.card : ℤ) ≤ ∑ pr ∈ Cls, ((chg pr).card : ℤ) := by
      have := card_biUnion_le (s := Cls) (t := fun pr => (chg pr).image (fun (b : ℕ) => pr.2 + g * (((b : ℤ) + 1) * W)))
      have h2 : ∑ pr ∈ Cls, ((chg pr).image (fun (b : ℕ) => pr.2 + g * (((b : ℤ) + 1) * W))).card ≤
          ∑ pr ∈ Cls, (chg pr).card := sum_le_sum fun pr _ => card_image_le
      exact_mod_cast this.trans h2
    have h3 : ∀ pr ∈ Cls, (W : ℤ) * W * (chg pr).card ≤ 8 * (2 * W - 1) * B₀ := fun pr _ =>
      cls_changes_le (r := pr.2) hg0 hW nb (hcost pr.1)
    have h4 : (W : ℤ) * W * ∑ pr ∈ Cls, ((chg pr).card : ℤ) ≤ ∑ _pr ∈ Cls, 8 * (2 * W - 1) * B₀ := by
      rw [mul_sum]; exact sum_le_sum h3
    rw [sum_const, nsmul_eq_mul] at h4
    have hWW : (0 : ℤ) ≤ W * W := by positivity
    nlinarith
  have hM : (W : ℤ) * M.card ≤ Cls.card * (4 * (2 * W - 1) * B₀) := by
    have h1 : (M.card : ℤ) ≤ ∑ pr ∈ Cls, ((minI (cls (dom pr.1) g pr.2) W nb).card : ℤ) := by
      have := card_biUnion_le (s := Cls) (t := fun pr => (minI (cls (dom pr.1) g pr.2) W nb).image (fun k => (pr.1, pr.2, k)))
      have h2 : ∑ pr ∈ Cls, ((minI (cls (dom pr.1) g pr.2) W nb).image (fun k => (pr.1, pr.2, k))).card ≤
          ∑ pr ∈ Cls, (minI (cls (dom pr.1) g pr.2) W nb).card := sum_le_sum fun pr _ => card_image_le
      exact_mod_cast this.trans h2
    have h3 : ∀ pr ∈ Cls, (W : ℤ) * (minI (cls (dom pr.1) g pr.2) W nb).card ≤ 4 * (2 * W - 1) * B₀ := by
      intro pr _
      have a := minI_card (V := cls (dom pr.1) g pr.2) (W := W) (nb := nb)
      have b := cls_minority_le (r := pr.2) hg0 hW nb (hcost pr.1)
      nlinarith
    have h4 : (W : ℤ) * ∑ pr ∈ Cls, ((minI (cls (dom pr.1) g pr.2) W nb).card : ℤ) ≤
        ∑ _pr ∈ Cls, 4 * (2 * W - 1) * B₀ := by rw [mul_sum]; exact sum_le_sum h3
    rw [sum_const, nsmul_eq_mul] at h4
    nlinarith
  have hcount : 22 * (ch.card : ℤ) * W + 100 * M.card < ((t₁ + 1 - t₀ : ℕ) : ℤ) * W := by
    have key : (W : ℤ) * (22 * (ch.card : ℤ) * W + 100 * M.card) < W * (((t₁ + 1 - t₀ : ℕ) : ℤ) * W) := by
      rw [hCls] at hch hM; nlinarith
    exact lt_of_mul_lt_mul_left key hW0.le
  obtain ⟨t, htI, hnoch, htail⟩ := select_scale_gen hW0 ch M f t₀ t₁ hcount ht
  have htI' := mem_Icc.1 htI
  have hN1 : (2 : ℤ) ^ t₀ ≤ 2 ^ t := pow_le_pow_right₀ (by norm_num) htI'.1
  have hN2 : (2 : ℤ) ^ t ≤ 2 ^ t₁ := pow_le_pow_right₀ (by norm_num) htI'.2
  have hpt : (0 : ℤ) < 2 ^ t := by positivity
  have hNW : (2 : ℤ) ^ t * W ≤ 2 ^ t₁ * W := mul_le_mul_of_nonneg_right hN2 hW0.le
  have hNbig : 2 ^ 22 * g * W ≤ (2 : ℤ) ^ t * W := mul_le_mul_of_nonneg_right (ht0.trans hN1) hW0.le
  refine ⟨t, htI, ?_, ?_⟩
  · intro d r hr
    rw [mem_Ico] at hr
    set N : ℤ := 2 ^ t * W with hNdef
    have hN0 : 0 < N := by positivity
    set A := N / (2 ^ 20 * g) with hAdef
    set B := 2 * N / g - 1 with hBdef
    have hA0 : 0 ≤ A := Int.ediv_nonneg hN0.le (by positivity)
    have hAg : N < (A + 1) * (2 ^ 20 * g) := Int.lt_ediv_add_one_mul_self N (by positivity)
    have hBg : g * (2 * N / g) ≤ 2 * N := Int.mul_ediv_self_le hg0
    have hB0 : 2 * N / g ≤ 2 * N := Int.ediv_le_self _ (by omega)
    have hBnb : B < (nb : ℤ) * W := by omega
    have hno : ∀ b : ℕ, b ∈ inner W nb A B → b + 1 ∈ inner W nb A B → ¬ change (cls (dom d) g r) 0 W b := by
      intro b hb hb1 hchb
      have hb1' := mem_filter.1 hb1
      have hbmem : b ∈ chg (d, r) := mem_filter.2 ⟨mem_range.2 (by have := mem_range.1 hb1'.1; omega), hchb⟩
      have hx : r + g * (((b : ℤ) + 1) * W) ∈ ch :=
        mem_biUnion.2 ⟨(d, r), mem_product.2 ⟨mem_univ _, mem_Ico.2 hr⟩, mem_image.2 ⟨b, hbmem, rfl⟩⟩
      apply hnoch _ hx
      simp only [inner, mem_filter] at hb hb1
      push_cast at hb hb1
      have hW1 : (1 : ℤ) ≤ W := by exact_mod_cast hW
      have e1 : A + 2 ≤ ((b : ℤ) + 1) * W := by linarith
      have e2 : ((b : ℤ) + 1) * W ≤ 2 * N / g - 1 := by linarith
      have m1 := mul_le_mul_of_nonneg_left e1 (by omega : (0 : ℤ) ≤ g)
      have m2 := mul_le_mul_of_nonneg_left e2 (by omega : (0 : ℤ) ≤ g)
      constructor
      · linarith
      · rw [pow_succ]; linarith
    rcases class_window hW (by omega) hBnb hno with ⟨hE, hc⟩ | ⟨hF, hc⟩
    · left
      refine ⟨hE, ?_⟩
      have := cls_minority_le (r := r) hg0 hW nb (hcost d)
      have := mul_le_mul_of_nonneg_left hc hW0.le
      linarith
    · right
      refine ⟨hF, ?_⟩
      have := cls_minority_le (r := r) hg0 hW nb (hcost d)
      have := mul_le_mul_of_nonneg_left hc hW0.le
      linarith
  · set N : ℤ := 2 ^ t * W with hNdef
    set E := Cls.filter (fun pr => EmptyAt (dom pr.1) g pr.2 W nb N)
    have hsig : ∑ pr ∈ E, ((tailPts (dom pr.1) g pr.2 N).card : ℤ) =
        ((E.sigma fun pr => tailPts (dom pr.1) g pr.2 N).card : ℤ) := by rw [card_sigma]; push_cast; rfl
    have hinj : (E.sigma fun pr => tailPts (dom pr.1) g pr.2 N).card ≤
        (M.filter (fun m => 2 ^ t * (W : ℤ) < 2 * f m ∧ f m ≤ 2 ^ t * W)).card := by
      refine card_le_card_of_injOn (fun x => (x.1.1, x.1.2, (x.2 - x.1.2) / g)) ?_ ?_
      · rintro ⟨pr, x⟩ hx
        simp only [mem_coe, mem_sigma] at hx
        obtain ⟨hpr, hxT⟩ := hx
        have hprE := mem_filter.1 hpr
        have hr := mem_Ico.1 (mem_product.1 hprE.1).2
        have hmin := tail_minority hg hr hW hNbig (by omega) hprE.2 hxT
        have hxT' := hxT
        simp only [tailPts, mem_filter] at hxT'
        obtain ⟨-, ⟨m, hm⟩, h1, h2⟩ := hxT'
        have hfx : pr.2 + g * ((x - pr.2) / g) = x := by rw [hm, Int.mul_ediv_cancel_left _ hg0]; linarith
        simp only [mem_coe, mem_filter]
        refine ⟨mem_biUnion.2 ⟨pr, hprE.1, mem_image.2 ⟨_, hmin, rfl⟩⟩, ?_⟩
        show 2 ^ t * (W : ℤ) < 2 * (pr.2 + g * ((x - pr.2) / g)) ∧ pr.2 + g * ((x - pr.2) / g) ≤ 2 ^ t * W
        rw [hfx]; exact ⟨h1, h2⟩
      · rintro ⟨pr, x⟩ hx ⟨pr', x'⟩ hx' heq
        simp only [Prod.mk.injEq] at heq
        obtain ⟨h1, h2, h3⟩ := heq
        have hpr : pr = pr' := Prod.ext h1 h2
        subst hpr
        simp only [mem_coe, mem_sigma, tailPts, mem_filter] at hx hx'
        obtain ⟨m, hm⟩ := hx.2.2.1
        obtain ⟨m', hm'⟩ := hx'.2.2.1
        rw [hm, hm', Int.mul_ediv_cancel_left _ hg0, Int.mul_ediv_cancel_left _ hg0] at h3
        have : x = x' := by rw [h3] at hm; linarith
        subst this; rfl
    rw [hsig]
    have : ((E.sigma fun pr => tailPts (dom pr.1) g pr.2 N).card : ℤ) ≤
        (M.filter (fun m => 2 ^ t * (W : ℤ) < 2 * f m ∧ f m ≤ 2 ^ t * W)).card := by exact_mod_cast hinj
    linarith

end Blocks

-- ===== LabelPositions =====

namespace Blocks

open Classical in
/-- Points of `V` of residue `r` mod `g` in `(a, b]`. -/
noncomputable def resPts (V : Finset ℤ) (g r a b : ℤ) : Finset ℤ := V.filter (fun x => g ∣ x - r ∧ a < x ∧ x ≤ b)

open Classical in
/-- Holes of `V` of residue `r` mod `g` in `(a, b]`. -/
noncomputable def resHoles (V : Finset ℤ) (g r a b : ℤ) : Finset ℤ := (Ioc a b).filter (fun x => g ∣ x - r ∧ x ∉ V)

/-- Class-index counts are position counts. -/
theorem cntI_cls {V : Finset ℤ} {g r : ℤ} (hg : 1 ≤ g) (A B : ℤ) :
    cntI (cls V g r) A B = (resPts V g r (r + g * A) (r + g * B)).card := by
  classical
  have hg0 : g ≠ 0 := by omega
  unfold cntI resPts
  refine card_bij (fun k _ => r + g * k) (fun k hk => ?_) (fun a _ b _ h => ?_) (fun x hx => ?_)
  · simp only [mem_filter, mem_cls hg0] at hk ⊢
    exact ⟨hk.1, ⟨k, by ring⟩, by nlinarith, by nlinarith⟩
  · have : g * a = g * b := by linarith
    exact mul_left_cancel₀ hg0 this
  · simp only [mem_filter] at hx
    obtain ⟨hxV, ⟨k, hk⟩, h1, h2⟩ := hx
    refine ⟨k, ?_, by linarith⟩
    simp only [mem_filter, mem_cls hg0]
    refine ⟨by rwa [show r + g * k = x by linarith], ?_, ?_⟩
    · by_contra h; push Not at h; nlinarith
    · by_contra h; push Not at h; nlinarith

/-- Positions of residue `r` in `(r + gA, r + gB]`: exactly `B − A` (for `A ≤ B`), split into points and
holes. -/
theorem resPts_add_holes {V : Finset ℤ} {g r : ℤ} (hg : 1 ≤ g) {A B : ℤ} (hAB : A ≤ B) :
    ((resPts V g r (r + g * A) (r + g * B)).card : ℤ) + (resHoles V g r (r + g * A) (r + g * B)).card = B - A := by
  classical
  have hg0 : g ≠ 0 := by omega
  set P := (Ioc (r + g * A) (r + g * B)).filter (fun x => g ∣ x - r)
  have hP : (P.card : ℤ) = B - A := by
    have : P = (Ioc A B).image (fun k => r + g * k) := by
      ext x
      simp only [P, mem_filter, mem_Ioc, mem_image]
      constructor
      · rintro ⟨⟨h1, h2⟩, k, hk⟩
        refine ⟨k, ⟨?_, ?_⟩, by linarith⟩
        · by_contra h; push Not at h; nlinarith
        · by_contra h; push Not at h; nlinarith
      · rintro ⟨k, ⟨h1, h2⟩, rfl⟩
        exact ⟨⟨by nlinarith, by nlinarith⟩, k, by ring⟩
    rw [this, card_image_of_injective _ (fun a b h => mul_left_cancel₀ hg0 (by simpa using h)), Int.card_Ioc]
    omega
  have hsplit : (resPts V g r (r + g * A) (r + g * B)).card + (resHoles V g r (r + g * A) (r + g * B)).card =
      P.card := by
    have h1 : resPts V g r (r + g * A) (r + g * B) = P.filter (· ∈ V) := by
      ext x; simp only [resPts, P, mem_filter, mem_Ioc]; tauto
    have h2 : resHoles V g r (r + g * A) (r + g * B) = P.filter (· ∉ V) := by
      ext x; simp only [resHoles, P, mem_filter, mem_Ioc]; tauto
    rw [h1, h2]; exact card_filter_add_card_filter_not _
  have : (((resPts V g r (r + g * A) (r + g * B)).card + (resHoles V g r (r + g * A) (r + g * B)).card : ℕ) : ℤ) =
      P.card := by exact_mod_cast hsplit
  push_cast at this
  linarith

end Blocks

namespace Blocks

/-- **Patterns coincide** in counts: a class with few points in `X` and few holes in `Y` on a window inside
`[0, Q]` forces many disagreements of `X` and `Y` there. -/
theorem pts_le_symm {X Y : Finset ℤ} {g r a b Q : ℤ} (ha : -1 ≤ a) (hb : b ≤ Q) :
    ((resPts Y g r a b).card : ℤ) ≤ (resPts X g r a b).card +
      ((Icc 0 Q).filter (fun w => ¬ (w ∈ X ↔ w ∈ Y))).card := by
  classical
  have hsub : resPts Y g r a b ⊆ resPts X g r a b ∪ (Icc 0 Q).filter (fun w => ¬ (w ∈ X ↔ w ∈ Y)) := by
    intro w hw
    simp only [resPts, mem_filter, mem_union, mem_Icc] at hw ⊢
    by_cases hwX : w ∈ X
    · left; exact ⟨hwX, hw.2⟩
    · right; exact ⟨⟨by omega, by omega⟩, fun h => hwX (h.2 hw.1)⟩
  have := (card_le_card hsub).trans (card_union_le _ _)
  exact_mod_cast this

/-- **Translation of a full class**: if `Y` has few holes of residue `r` on `(r + gA, r + gB]`, then for
`0 ≤ u ≤ N` with `Y + u` avoiding `Q − Z`, the residue `(r + u) mod g` of `Y` has at least
`(B₁ − A − 1) − holes − σ` points on its window (`B₁ ≤ B`, `g B₁ + N ≤ g B − g`). -/
theorem translate_full {Y Z : Finset ℤ} {g r u A B B₁ Q : ℤ} (hg : 1 ≤ g) (hr : 0 ≤ r ∧ r < g)
    (hQ : 0 ≤ Q) (hY : ∀ y ∈ Y, 0 ≤ y) (hZ : ∀ z ∈ Z, 0 ≤ z) (hYZ : ∀ y ∈ Y, ∀ z ∈ Z, y + z ≠ Q)
    (hav : ∀ y ∈ Y, ∀ z ∈ Z, y + u + z ≠ Q) (hu : 0 ≤ u) (hA : 0 ≤ A) (hB1 : A + 1 ≤ B₁) (hB1B : B₁ ≤ B)
    (hfit : g * B₁ + u ≤ g * B - g) (hBQ : g * B + g ≤ Q) :
    (B₁ - A - 1) - ((resHoles Y g r (r + g * A) (r + g * B)).card : ℤ) -
      (Q + 1 - ((Y.filter (· ≤ Q)).card : ℤ) - ((Z.filter (· ≤ Q)).card : ℤ)) ≤
      (resPts Y g ((r + u) % g) ((r + u) % g + g * A) ((r + u) % g + g * B)).card := by
  classical
  have hg0 : g ≠ 0 := by omega
  set r' := (r + u) % g
  have hr'0 : 0 ≤ r' := Int.emod_nonneg _ hg0
  have hr'g : r' < g := Int.emod_lt_of_pos _ (by omega)
  have hdiv : g ∣ (r + u) - r' := ⟨(r + u) / g, by have := Int.emod_add_mul_ediv (r + u) g; linarith⟩
  -- the points of the subwindow
  have hsplit := resPts_add_holes (V := Y) (r := r) hg hB1
  set P1 := resPts Y g r (r + g * (A + 1)) (r + g * B₁)
  have hholes : ((resHoles Y g r (r + g * (A + 1)) (r + g * B₁)).card : ℤ) ≤
      (resHoles Y g r (r + g * A) (r + g * B)).card := by
    have : resHoles Y g r (r + g * (A + 1)) (r + g * B₁) ⊆ resHoles Y g r (r + g * A) (r + g * B) := by
      intro x hx
      simp only [resHoles, mem_filter, mem_Ioc] at hx ⊢
      exact ⟨⟨by nlinarith, by nlinarith⟩, hx.2⟩
    exact_mod_cast card_le_card this
  -- shifted points stay in `Y` except for the slack
  have hsl := shift_slack Y Z (u := u) hQ hY hZ hYZ hav
  set L := Y.filter (fun y => 0 ≤ y + u ∧ y + u ≤ Q ∧ y + u ∉ Y)
  have hsub : P1 ⊆ (resPts Y g r' (r' + g * A) (r' + g * B)).image (fun x => x - u) ∪ L := by
    intro x hx
    simp only [P1, resPts, mem_filter] at hx
    obtain ⟨hxY, hxr, h1, h2⟩ := hx
    by_cases hxu : x + u ∈ Y
    · apply mem_union_left
      refine mem_image.2 ⟨x + u, ?_, by ring⟩
      simp only [resPts, mem_filter]
      refine ⟨hxu, ?_, ?_, ?_⟩
      · have : g ∣ (x - r) + ((r + u) - r') := dvd_add hxr hdiv
        rwa [show x - r + (r + u - r') = x + u - r' by ring] at this
      · nlinarith
      · nlinarith
    · apply mem_union_right
      simp only [L, mem_filter]
      exact ⟨hxY, by linarith [hY x hxY], by nlinarith, hxu⟩
  have := (card_le_card hsub).trans ((card_union_le _ _).trans (Nat.add_le_add_right card_image_le _))
  have h' : (P1.card : ℤ) ≤ (resPts Y g r' (r' + g * A) (r' + g * B)).card + L.card := by exact_mod_cast this
  have hP1 : (P1.card : ℤ) = (B₁ - (A + 1)) - (resHoles Y g r (r + g * (A + 1)) (r + g * B₁)).card := by linarith
  linarith

end Blocks

-- ===== EndStructure =====

namespace Blocks

theorem third_side (i j : Fin 3) (hij : i ≠ j) : ∃ k, k ≠ i ∧ k ≠ j := by
  revert i j; decide

/-- **One end** (ENDPOINT I3–I4): three sides `T j` at an end of length `Q`, pairwise avoiding `Q`, with
triple avoidance and slacks `≤ σ`, labelled per residue (`E j r`: few points, otherwise few holes, on the
window `(r + gA, r + gB]`). Then every class is empty, or for some `h ≥ 2` all points through `N` are
multiples of `h` and every multiple of `h` in `[N/4, Q]` is a sum of points of any two sides. -/
theorem end_structure {T : Fin 3 → Finset ℤ} {Q N g W Λ σ A B B₁ : ℤ} (E : Fin 3 → ℤ → Prop)
    (hg : 1 ≤ g) (hW : 1 ≤ W) (hQ : 0 ≤ Q) (hT : ∀ j, ∀ x ∈ T j, 0 ≤ x)
    (hav2 : ∀ i j, i ≠ j → ∀ x ∈ T i, ∀ y ∈ T j, x + y ≠ Q)
    (hav3 : ∀ i j k, i ≠ j → i ≠ k → j ≠ k → ∀ x ∈ T i, ∀ y ∈ T j, ∀ z ∈ T k, x + y + z ≠ Q)
    (hsl : ∀ i j, i ≠ j → Q + 1 - (((T i).filter (· ≤ Q)).card : ℤ) - (((T j).filter (· ≤ Q)).card : ℤ) ≤ σ)
    (hlab : ∀ j, ∀ r, 0 ≤ r → r < g →
      (E j r → W * ((resPts (T j) g r (r + g * A) (r + g * B)).card : ℤ) ≤ Λ) ∧
      (¬ E j r → W * ((resHoles (T j) g r (r + g * A) (r + g * B)).card : ℤ) ≤ Λ))
    (hA0 : 0 ≤ A) (hB1 : A + 1 ≤ B₁) (hB1B : B₁ ≤ B) (hB1N : g * B₁ + g ≤ N) (hNB : N ≤ g * B)
    (hfit : g * B₁ + N ≤ g * B - g) (hBQ : g * B + g ≤ Q) (hN0 : 0 ≤ N)
    (size1 : 2 * Λ + 2 * W * σ < W * (B - A)) (size2 : 2 * Λ + W * σ < W * (B₁ - A - 1))
    (size3 : 2 * (g * A + g + 1 + g * (Λ / W)) + 2 * σ < (N / 4) / g) :
    (∀ j, ∀ r, 0 ≤ r → r < g → E j r) ∨
    ∃ h, 2 ≤ h ∧ (∀ j, ∀ x ∈ T j, x ≤ N → h ∣ x) ∧
      ∀ j k, j ≠ k → ∀ t, N / 4 ≤ t → t ≤ Q → h ∣ t → ∃ y ∈ T j, ∃ z ∈ T k, y + z = t := by
  classical
  have hg0 : g ≠ 0 := by omega
  have hW0 : (0 : ℤ) < W := by omega
  have hLW : ∀ n : ℤ, W * n ≤ Λ → n ≤ Λ / W := fun n h => (Int.le_ediv_iff_mul_le hW0).2 (by linarith [mul_comm W n])
  have hholes_mono : ∀ (V : Finset ℤ) r, ((resHoles V g r (r + g * A) (r + g * B₁)).card : ℤ) ≤
      (resHoles V g r (r + g * A) (r + g * B)).card := fun V r => by
    have : resHoles V g r (r + g * A) (r + g * B₁) ⊆ resHoles V g r (r + g * A) (r + g * B) := by
      intro x hx
      simp only [resHoles, mem_filter, mem_Ioc] at hx ⊢
      exact ⟨⟨hx.1.1, by nlinarith⟩, hx.2⟩
    exact_mod_cast card_le_card this
  have hΛ0 : 0 ≤ Λ := by
    have := hlab 0 0 le_rfl (by omega)
    by_cases h0 : E 0 0
    · have := this.1 h0; have : (0 : ℤ) ≤ W * ((resPts (T 0) g 0 (0 + g * A) (0 + g * B)).card : ℤ) := by positivity
      linarith
    · have := this.2 h0; have : (0 : ℤ) ≤ W * ((resHoles (T 0) g 0 (0 + g * A) (0 + g * B)).card : ℤ) := by positivity
      linarith
  have hσ0 : 0 ≤ σ := by
    have h := hsl 0 1 (by decide)
    rw [slack_holes (T 0) (T 1) hQ (hT 0) (hT 1) (hav2 0 1 (by decide))] at h
    have : (0 : ℤ) ≤ (((Icc 0 Q).filter (fun v => v ∉ T 0 ∧ Q - v ∉ T 1)).card : ℤ) := by positivity
    linarith
  -- 1. patterns coincide
  have key : ∀ i j, i ≠ j → ∀ r, 0 ≤ r → r < g → E i r → ¬ E j r → False := by
    intro i j hij r hr0 hrg hEi hEj
    obtain ⟨k, hki, hkj⟩ := third_side i j hij
    have hp := (hlab i r hr0 hrg).1 hEi
    have hh := (hlab j r hr0 hrg).2 hEj
    have hsplit := resPts_add_holes (V := T j) (r := r) hg (A := A) (B := B) (by omega)
    have hsym := pts_le_symm (X := T i) (Y := T j) (g := g) (r := r) (a := r + g * A) (b := r + g * B) (Q := Q)
      (by nlinarith) (by nlinarith)
    have hsd := symm_diff_slack (T i) (T j) (T k) hQ (hT i) (hT j) (hT k) (hav2 i k (Ne.symm hki))
      (hav2 j k (Ne.symm hkj))
    have s1 := hsl i k (Ne.symm hki); have s2 := hsl j k (Ne.symm hkj)
    have e1 : ((resPts (T j) g r (r + g * A) (r + g * B)).card : ℤ) ≤
        (resPts (T i) g r (r + g * A) (r + g * B)).card + 2 * σ := by linarith
    have e2 := mul_le_mul_of_nonneg_left e1 hW0.le
    have e3 : W * (B - A) = W * ((resPts (T j) g r (r + g * A) (r + g * B)).card : ℤ) +
        W * ((resHoles (T j) g r (r + g * A) (r + g * B)).card : ℤ) := by rw [← hsplit]; ring
    linarith
  have pat : ∀ i j, ∀ r, 0 ≤ r → r < g → (E i r ↔ E j r) := by
    intro i j r hr0 hrg
    by_cases hij : i = j
    · subst hij; rfl
    constructor
    · intro hEi; by_contra hEj; exact key i j hij r hr0 hrg hEi hEj
    · intro hEj; by_contra hEi; exact key j i (Ne.symm hij) r hr0 hrg hEj hEi
  by_cases hall : ∀ r, 0 ≤ r → r < g → E 0 r
  · left; intro j r hr0 hrg; exact (pat 0 j r hr0 hrg).1 (hall r hr0 hrg)
  right
  push Not at hall
  obtain ⟨r0, hr00, hr0g, hr0E⟩ := hall
  -- 3. a full class has a point `≤ N` on every side
  have pt : ∀ i r, 0 ≤ r → r < g → ¬ E i r → ∃ u ∈ T i, g ∣ u - r ∧ 0 ≤ u ∧ u ≤ N := by
    intro i r hr0 hrg hEi
    have hh := (hlab i r hr0 hrg).2 hEi
    have hsplit := resPts_add_holes (V := T i) (r := r) hg (A := A) (B := B₁) (by omega)
    have hm := hholes_mono (T i) r
    have : (0 : ℤ) < (resPts (T i) g r (r + g * A) (r + g * B₁)).card := by
      by_contra hneg
      push Not at hneg
      have e1 := mul_le_mul_of_nonneg_left hm hW0.le
      have e2 : W * ((resPts (T i) g r (r + g * A) (r + g * B₁)).card : ℤ) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos hW0.le hneg
      have e3 : W * (B₁ - A) = W * ((resPts (T i) g r (r + g * A) (r + g * B₁)).card : ℤ) +
          W * ((resHoles (T i) g r (r + g * A) (r + g * B₁)).card : ℤ) := by rw [← hsplit]; ring
      have := mul_nonneg hW0.le hσ0
      linarith
    obtain ⟨u, hu⟩ := card_pos.1 (by exact_mod_cast this)
    simp only [resPts, mem_filter] at hu
    exact ⟨u, hu.1, hu.2.1, hT i u hu.1, by nlinarith⟩
  -- 4. translation
  have tr : ∀ i j, i ≠ j → ∀ r, 0 ≤ r → r < g → ¬ E j r → ∀ u ∈ T i, 0 ≤ u → u ≤ N → ¬ E j ((r + u) % g) := by
    intro i j hij r hr0 hrg hEj u hu hu0 huN hEj'
    obtain ⟨k, hki, hkj⟩ := third_side i j hij
    have hr'0 : 0 ≤ (r + u) % g := Int.emod_nonneg _ hg0
    have hr'g : (r + u) % g < g := Int.emod_lt_of_pos _ (by omega)
    have htr := translate_full (Y := T j) (Z := T k) (r := r) (u := u) (A := A) (B := B) (B₁ := B₁) hg ⟨hr0, hrg⟩ hQ
      (hT j) (hT k) (hav2 j k (Ne.symm hkj))
      (fun y hy z hz => by have := hav3 i j k hij (Ne.symm hki) (Ne.symm hkj) u hu y hy z hz; intro h; exact this (by linarith))
      hu0 hA0 hB1 hB1B (by linarith) hBQ
    have hh := (hlab j r hr0 hrg).2 hEj
    have hp := (hlab j _ hr'0 hr'g).1 hEj'
    have s1 := hsl j k (Ne.symm hkj)
    have := mul_le_mul_of_nonneg_left htr hW0.le
    nlinarith
  -- 5. the full residues are closed under addition
  set F := (Ico (0 : ℤ) g).filter (fun r => ¬ E 0 r)
  have memF : ∀ r, r ∈ F ↔ (0 ≤ r ∧ r < g) ∧ ¬ E 0 r := fun r => by simp [F, mem_filter, mem_Ico]
  have hadd : ∀ r ∈ F, ∀ s ∈ F, (r + s) % g ∈ F := by
    intro r hr s hs
    rw [memF] at hr hs
    obtain ⟨u, hu, hus, hu0, huN⟩ := pt 0 s hs.1.1 hs.1.2 hs.2
    have h1 := tr 0 1 (by decide) r hr.1.1 hr.1.2 ((pat 0 1 r hr.1.1 hr.1.2).not.1 hr.2) u hu hu0 huN
    have heq : (r + u) % g = (r + s) % g := by
      obtain ⟨m, hm⟩ := hus
      rw [show r + u = (r + s) + g * m by linarith, Int.add_mul_emod_self_left]
    rw [heq] at h1
    rw [memF]
    exact ⟨⟨Int.emod_nonneg _ hg0, Int.emod_lt_of_pos _ (by omega)⟩, (pat 0 1 _ (Int.emod_nonneg _ hg0)
      (Int.emod_lt_of_pos _ (by omega))).not.2 h1⟩
  obtain ⟨h, hh1, hhg, hFh⟩ := residue_subgroup hg (fun r hr => mem_filter.1 hr |>.1) ⟨r0, (memF r0).2 ⟨⟨hr00, hr0g⟩, hr0E⟩⟩ hadd
  have hhle : h ≤ g := Int.le_of_dvd (by omega) hhg
  have hF0 : ¬ E 0 0 := ((memF 0).1 ((hFh 0 le_rfl (by omega)).2 (dvd_zero h))).2
  -- 6. points through `N` are multiples of `h`
  have hdivN : ∀ j, ∀ x ∈ T j, x ≤ N → h ∣ x := by
    intro j x hx hxN
    obtain ⟨i, hij⟩ : ∃ i, i ≠ j := ⟨j + 1, by fin_cases j <;> decide⟩
    have hE0 : ¬ E j 0 := (pat 0 j 0 le_rfl (by omega)).not.1 hF0
    have h1 := tr j i (Ne.symm hij) 0 le_rfl (by omega) ((pat j i 0 le_rfl (by omega)).not.1 hE0) x hx (hT j x hx) hxN
    rw [zero_add] at h1
    have hxm0 : 0 ≤ x % g := Int.emod_nonneg _ hg0
    have hxmg : x % g < g := Int.emod_lt_of_pos _ (by omega)
    have hmem : x % g ∈ F := (memF _).2 ⟨⟨hxm0, hxmg⟩, (pat 0 i _ hxm0 hxmg).not.2 h1⟩
    have := (hFh _ hxm0 hxmg).1 hmem
    have hx' := Int.emod_add_mul_ediv x g
    rw [← hx']
    exact dvd_add this (dvd_mul_of_dvd_left hhg _)
  -- 7. missing multiples of `h` through `N`
  have hLW0 : 0 ≤ Λ / W := Int.ediv_nonneg hΛ0 hW0.le
  set ε := g * A + g + 1 + g * (Λ / W) with hεdef
  have hholesN : ∀ j, ((hHoles (T j) h 0 N).card : ℤ) ≤ ε := by
    intro j
    have hsub : hHoles (T j) h 0 N ⊆ Icc 0 (g * A + g) ∪
        F.biUnion (fun r => resHoles (T j) g r (r + g * A) (r + g * B)) := by
      intro w hw
      simp only [hHoles, mem_filter, mem_Icc] at hw
      obtain ⟨⟨hw0, hwN⟩, hdw, hwT⟩ := hw
      by_cases hsmall : w ≤ g * A + g
      · exact mem_union_left _ (mem_Icc.2 ⟨hw0, hsmall⟩)
      · apply mem_union_right
        have hm0 : 0 ≤ w % g := Int.emod_nonneg _ hg0
        have hmg : w % g < g := Int.emod_lt_of_pos _ (by omega)
        have hwe := Int.emod_add_mul_ediv w g
        have hdiv : h ∣ w % g := by
          rw [show w % g = w - g * (w / g) by linarith]
          exact dvd_sub hdw (dvd_mul_of_dvd_left hhg _)
        have hmemF := (hFh _ hm0 hmg).2 hdiv
        refine mem_biUnion.2 ⟨w % g, hmemF, ?_⟩
        simp only [resHoles, mem_filter, mem_Ioc]
        refine ⟨⟨by linarith, by linarith⟩, ⟨w / g, by linarith⟩, hwT⟩
    have c1 := (card_le_card hsub).trans (card_union_le _ _)
    have c2 := card_biUnion_le (s := F) (t := fun r => resHoles (T j) g r (r + g * A) (r + g * B))
    have c3 : ∀ r ∈ F, ((resHoles (T j) g r (r + g * A) (r + g * B)).card : ℤ) ≤ Λ / W := by
      intro r hr
      rw [memF] at hr
      exact hLW _ ((hlab j r hr.1.1 hr.1.2).2 ((pat 0 j r hr.1.1 hr.1.2).not.1 hr.2))
    have c4 : (∑ r ∈ F, ((resHoles (T j) g r (r + g * A) (r + g * B)).card : ℤ)) ≤ ∑ _r ∈ F, Λ / W :=
      sum_le_sum c3
    rw [sum_const, nsmul_eq_mul] at c4
    have hFc : (F.card : ℤ) ≤ g := by
      have := card_le_card (filter_subset (fun r => ¬ E 0 r) (Ico (0 : ℤ) g))
      have h' : ((Ico (0 : ℤ) g).card : ℤ) = g := by rw [Int.card_Ico]; omega
      have : ((F.card : ℕ) : ℤ) ≤ ((Ico (0 : ℤ) g).card : ℤ) := by exact_mod_cast this
      linarith
    have hIcc : ((Icc 0 (g * A + g)).card : ℤ) = g * A + g + 1 := by
      rw [Int.card_Icc]; have : 0 ≤ g * A := by positivity
      omega
    have c2' : ((F.biUnion (fun r => resHoles (T j) g r (r + g * A) (r + g * B))).card : ℤ) ≤
        ∑ r ∈ F, ((resHoles (T j) g r (r + g * A) (r + g * B)).card : ℤ) := by exact_mod_cast c2
    have c1' : ((hHoles (T j) h 0 N).card : ℤ) ≤ (Icc 0 (g * A + g)).card +
        (F.biUnion (fun r => resHoles (T j) g r (r + g * A) (r + g * B))).card := by exact_mod_cast c1
    have c5 : (F.card : ℤ) * (Λ / W) ≤ g * (Λ / W) := mul_le_mul_of_nonneg_right hFc hLW0
    linarith
  -- 8. propagation and the sum assertion
  have hN4 : 0 ≤ N / 4 := Int.ediv_nonneg hN0 (by norm_num)
  have hdivmono : (N / 4) / g ≤ (N / 4) / h := by
    rw [Int.le_ediv_iff_mul_le (by omega)]
    calc (N / 4) / g * h ≤ (N / 4) / g * g := mul_le_mul_of_nonneg_left hhle (Int.ediv_nonneg hN4 (by omega))
      _ ≤ N / 4 := Int.ediv_mul_le _ hg0
  have hNmono : (N / 4) / h ≤ N / h := Int.ediv_le_ediv (by omega) (Int.ediv_le_self _ hN0)
  have hYQ : ∀ j, ((hHoles (T j) h 0 Q).card : ℤ) ≤ ε + σ := by
    intro j
    obtain ⟨i, hij⟩ : ∃ i, i ≠ j := ⟨j + 1, by fin_cases j <;> decide⟩
    obtain ⟨k, hki, hkj⟩ := third_side i j hij
    have s1 := hsl j k (Ne.symm hkj)
    have := holes_propagate (X := T i) (Y := T j) (Z := T k) hh1 hN0 hQ (hT j) (hT k) (hav2 j k (Ne.symm hkj))
      (fun x hx y hy z hz => hav3 i j k hij (Ne.symm hki) (Ne.symm hkj) x hx y hy z hz) (hholesN i) (hholesN j)
      (by linarith)
    linarith
  have hsum : ∀ j k, j ≠ k → ∀ t, N / 4 ≤ t → t ≤ Q → h ∣ t → ∃ y ∈ T j, ∃ z ∈ T k, y + z = t :=
    fun j k _ t ht1 ht2 htd => sum_assert hh1 hN0 (hholesN k) (hYQ j) (by linarith) t htd ht1 ht2
  refine ⟨h, ?_, hdivN, hsum⟩
  by_contra hlt
  have h1 : h = 1 := by omega
  obtain ⟨y, hy, z, hz, hyz⟩ := hsum 0 1 (by decide) Q (by omega) le_rfl (by rw [h1]; exact one_dvd _)
  exact hav2 0 1 (by decide) y hy z hz hyz

end Blocks

namespace Blocks

/-- The tails of all residues partition the tail of the set. -/
theorem tailPts_sum (V : Finset ℤ) {g : ℤ} (hg : 1 ≤ g) (N : ℤ) :
    ∑ r ∈ Ico (0 : ℤ) g, ((tailPts V g r N).card : ℤ) = ((V.filter (fun x => N < 2 * x ∧ x ≤ N)).card : ℤ) := by
  classical
  have hg0 : g ≠ 0 := by omega
  have h := card_eq_sum_card_fiberwise (f := fun x => x % g) (s := V.filter (fun x => N < 2 * x ∧ x ≤ N))
    (t := Ico (0 : ℤ) g) (fun x _ => mem_Ico.2 ⟨Int.emod_nonneg _ hg0, Int.emod_lt_of_pos _ (by omega)⟩)
  rw [h]; push_cast
  refine sum_congr rfl fun r hr => ?_
  rw [mem_Ico] at hr
  congr 2
  ext x
  simp only [tailPts, mem_filter]
  constructor
  · rintro ⟨hxV, ⟨m, hm⟩, h1, h2⟩
    refine ⟨⟨hxV, h1, h2⟩, ?_⟩
    rw [show x = r + g * m by linarith, Int.add_mul_emod_self_left, Int.emod_eq_of_lt hr.1 hr.2]
  · rintro ⟨⟨hxV, h1, h2⟩, hxr⟩
    refine ⟨hxV, ⟨x / g, ?_⟩, h1, h2⟩
    have := Int.emod_add_mul_ediv x g
    rw [hxr] at this; linarith

end Blocks

namespace Blocks

/-- The inner blocks of a long window are nonempty. -/
theorem inner_nonempty {W nb : ℕ} (hW : 1 ≤ W) {A B : ℤ} (hA : 0 ≤ A) (hAB : A + 2 * W ≤ B)
    (hB : B < (nb : ℤ) * W) : (inner W nb A B).Nonempty := by
  have hW0 : (0 : ℤ) < W := by exact_mod_cast hW
  set b : ℕ := (A / W + 1).toNat
  have hb : (b : ℤ) = A / W + 1 := Int.toNat_of_nonneg (by have := Int.ediv_nonneg hA hW0.le; omega)
  have h1 : A < (b : ℤ) * W := by rw [hb]; exact Int.lt_ediv_add_one_mul_self A hW0
  have h2 : (b : ℤ) * W ≤ A + W := by rw [hb, add_mul, one_mul]; linarith [Int.ediv_mul_le A hW0.ne']
  refine ⟨b, ?_⟩
  simp only [inner, mem_filter, mem_range]
  refine ⟨?_, h1, by linarith⟩
  have : (b : ℤ) * W < nb * W := by linarith
  exact_mod_cast lt_of_mul_lt_mul_right this hW0.le

/-- From the output of `scale_labels` for one class to the label hypothesis of `end_structure`. -/
theorem label_of_scale {V : Finset ℤ} {g r : ℤ} (hg : 1 ≤ g) {W nb : ℕ} (hW : 1 ≤ W) {A B Λ : ℤ}
    (hA : 0 ≤ A) (hAB : A + 2 * W ≤ B) (hB : B < (nb : ℤ) * W)
    (h : ((∀ b ∈ inner W nb A B, ¬ maj (cls V g r) 0 W b) ∧ (W : ℤ) * cntI (cls V g r) A B ≤ Λ) ∨
      ((∀ b ∈ inner W nb A B, maj (cls V g r) 0 W b) ∧ (W : ℤ) * ((B - A) - cntI (cls V g r) A B) ≤ Λ)) :
    ((∀ b ∈ inner W nb A B, ¬ maj (cls V g r) 0 W b) → (W : ℤ) * ((resPts V g r (r + g * A) (r + g * B)).card : ℤ) ≤ Λ) ∧
    (¬ (∀ b ∈ inner W nb A B, ¬ maj (cls V g r) 0 W b) →
      (W : ℤ) * ((resHoles V g r (r + g * A) (r + g * B)).card : ℤ) ≤ Λ) := by
  have hc := cntI_cls (V := V) (r := r) hg A B
  have hs := resPts_add_holes (V := V) (r := r) hg (A := A) (B := B) (by omega)
  obtain ⟨b0, hb0⟩ := inner_nonempty hW hA hAB hB
  rcases h with ⟨hE, hcnt⟩ | ⟨hF, hcnt⟩
  · refine ⟨fun _ => by rw [hc] at hcnt; exact hcnt, fun hn => absurd hE hn⟩
  · refine ⟨fun hE => absurd (hF b0 hb0) (hE b0 hb0), fun _ => ?_⟩
    rw [hc] at hcnt
    have : ((resHoles V g r (r + g * A) (r + g * B)).card : ℤ) = (B - A) - (resPts V g r (r + g * A) (r + g * B)).card := by
      linarith
    rw [this]; exact hcnt

end Blocks

namespace Blocks

/-- The numeric conditions of `end_structure` for the windows `A = N/(2^20 g)`, `B = 2N/g − 1`,
`B₁ = N/(2g)`, with `λ = 21218W − 10608` (`Λ = Wλ`) and `σ = 5W`, at scales `N ≥ 2^80 W`. -/
theorem window_facts {g W N : ℤ} (hg1 : 1 ≤ g) (hg10 : g ≤ 10) (hW : 3 ≤ W) (hN : 2 ^ 80 * W ≤ N) :
    0 ≤ N / (2 ^ 20 * g) ∧ N / (2 ^ 20 * g) + 1 ≤ N / (2 * g) ∧ N / (2 * g) ≤ 2 * N / g - 1 ∧
    g * (N / (2 * g)) + g ≤ N ∧ N ≤ g * (2 * N / g - 1) ∧
    g * (N / (2 * g)) + N ≤ g * (2 * N / g - 1) - g ∧ g * (2 * N / g - 1) + g ≤ 2 * N ∧
    N / (2 ^ 20 * g) + 2 * W ≤ 2 * N / g - 1 ∧
    2 * (21218 * W - 10608) + 2 * (5 * W) < (2 * N / g - 1) - N / (2 ^ 20 * g) ∧
    2 * (21218 * W - 10608) + 5 * W < N / (2 * g) - N / (2 ^ 20 * g) - 1 ∧
    2 * (g * (N / (2 ^ 20 * g)) + g + 1 + g * (21218 * W - 10608)) + 2 * (5 * W) < (N / 4) / g := by
  interval_cases g <;> omega

end Blocks

end BridgePlan.HalfA
