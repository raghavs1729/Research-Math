import P.Bridge.HalfA.Lim
import P.Bridge.HalfA.Block

-- ===== InnerBlocks =====

/-!
# Counting through inner blocks (TIPS l.33, "replace blocks by their majority")

Blocks `[kW, (k+1)W)` (start `0`). For integers `A < B` the inner blocks `I` are those inside `(A, B]`.
`#(T ∩ (A, B])` is within `2W` of `Σ_{k ∈ I} |B_k ∩ T|`, and `|I| W ≥ B − A − 2W`.
-/

open Finset

namespace BridgePlan.HalfA

namespace Blocks

variable {V : Finset ℤ} {W nb : ℕ}

def inner (W nb : ℕ) (A B : ℤ) : Finset ℕ :=
  (range nb).filter (fun k => A < (k : ℤ) * W ∧ ((k : ℤ) + 1) * W ≤ B + 1)

def cntI (V : Finset ℤ) (A B : ℤ) : ℕ := (V.filter (fun z => A < z ∧ z ≤ B)).card

theorem sum_in_eq (hW : 1 ≤ W) (A B : ℤ) :
    ∑ k ∈ inner W nb A B, inB V 0 W k = ((inner W nb A B).biUnion (fun k => (blk 0 W k).filter (· ∈ V))).card := by
  rw [card_biUnion]
  · rfl
  · intro k _ k' _ hk
    rw [Function.onFun, disjoint_left]
    intro x h1 h2
    exact hk (blk_unique (mem_filter.1 h1).1 (mem_filter.1 h2).1)

theorem union_sub (A B : ℤ) :
    (inner W nb A B).biUnion (fun k => (blk 0 W k).filter (· ∈ V)) ⊆ V.filter (fun z => A < z ∧ z ≤ B) := by
  intro x hx
  obtain ⟨k, hk, hx⟩ := mem_biUnion.1 hx
  obtain ⟨hxb, hxV⟩ := mem_filter.1 hx
  have := mem_blk hxb
  simp only [inner, mem_filter] at hk
  exact mem_filter.2 ⟨hxV, by push_cast at this; omega, by push_cast at this; omega⟩

theorem cnt_ge (hW : 1 ≤ W) (A B : ℤ) : ∑ k ∈ inner W nb A B, inB V 0 W k ≤ cntI V A B := by
  rw [sum_in_eq hW]; exact card_le_card (union_sub A B)

/-- Everything of `(A, B]` outside the inner blocks lies in two pieces of length `< W` each. -/
theorem cnt_le (hW : 1 ≤ W) (A B : ℤ) (hA : -1 ≤ A) (hB : B < (nb : ℤ) * W) :
    (cntI V A B : ℤ) ≤ ∑ k ∈ inner W nb A B, (inB V 0 W k : ℤ) + 2 * W := by
  classical
  set U := (inner W nb A B).biUnion (fun k => (blk 0 W k).filter (· ∈ V))
  set k0 : ℤ := A / W + 1
  set k1 : ℤ := (B + 1) / W - 1
  have hW' : (0 : ℤ) < W := by exact_mod_cast hW
  have e0 := Int.emod_add_mul_ediv A W; have e0' := Int.emod_nonneg A (ne_of_gt hW'); have e0'' := Int.emod_lt_of_pos A hW'
  have e1 := Int.emod_add_mul_ediv (B + 1) W; have e1' := Int.emod_nonneg (B + 1) (ne_of_gt hW')
  have e1'' := Int.emod_lt_of_pos (B + 1) hW'
  -- positions in `(A, B]` not covered by inner blocks
  have hsub : V.filter (fun z => A < z ∧ z ≤ B) ⊆ U ∪ (Icc (A + 1) (k0 * W - 1) ∪ Icc ((k1 + 1) * W) B) := by
    intro z hz
    obtain ⟨hzV, h1, h2⟩ := mem_filter.1 hz
    by_cases hl : z < k0 * W
    · exact mem_union_right _ (mem_union_left _ (mem_Icc.2 ⟨by omega, by omega⟩))
    by_cases hr : (k1 + 1) * W ≤ z
    · exact mem_union_right _ (mem_union_right _ (mem_Icc.2 ⟨hr, h2⟩))
    push Not at hl hr
    -- `z` lies in the block `k = z / W`, which is inner
    set k := z / W
    have ez := Int.emod_add_mul_ediv z W; have ez' := Int.emod_nonneg z (ne_of_gt hW')
    have ez'' := Int.emod_lt_of_pos z hW'
    have hk0 : k0 ≤ k := by
      by_contra h; push Not at h
      have : k + 1 ≤ k0 := by omega
      nlinarith
    have hk1 : k ≤ k1 := by
      by_contra h; push Not at h
      have : k1 + 1 ≤ k := by omega
      nlinarith
    have hkn : 0 ≤ k := by
      have : (0 : ℤ) ≤ A / W + 1 := by
        have : -1 ≤ A / W := by
          rw [Int.le_ediv_iff_mul_le hW']; omega
        omega
      omega
    refine mem_union_left _ (mem_biUnion.2 ⟨k.toNat, ?_, mem_filter.2 ⟨?_, hzV⟩⟩)
    · simp only [inner, mem_filter, mem_range]
      rw [Int.toNat_of_nonneg hkn]
      refine ⟨?_, by nlinarith, by nlinarith⟩
      have : k * W < (nb : ℤ) * W := by nlinarith
      have := lt_of_mul_lt_mul_right this hW'.le
      omega
    · unfold blk; rw [mem_Ico]; push_cast; rw [Int.toNat_of_nonneg hkn]; constructor <;> nlinarith
  have hc := card_le_card hsub
  have h3 := card_union_le U (Icc (A + 1) (k0 * W - 1) ∪ Icc ((k1 + 1) * W) B)
  have h4 := card_union_le (Icc (A + 1) (k0 * W - 1)) (Icc ((k1 + 1) * W) B)
  have q0 : k0 * W = W * (A / W) + W := by simp only [k0]; ring
  have q1 : (k1 + 1) * W = W * ((B + 1) / W) := by simp only [k1]; ring
  have h5 : ((Icc (A + 1) (k0 * W - 1)).card : ℤ) ≤ W := by
    rw [Int.card_Icc, q0]; omega
  have h6 : ((Icc ((k1 + 1) * W) B).card : ℤ) ≤ W := by
    rw [Int.card_Icc, q1]; omega
  have hU : (U.card : ℤ) = ∑ k ∈ inner W nb A B, (inB V 0 W k : ℤ) := by
    rw [← sum_in_eq hW]; push_cast; rfl
  unfold cntI
  have : ((V.filter (fun z => A < z ∧ z ≤ B)).card : ℤ) ≤ U.card +
      ((Icc (A + 1) (k0 * W - 1)).card + (Icc ((k1 + 1) * W) B).card) := by
    exact_mod_cast hc.trans (h3.trans (Nat.add_le_add_left h4 _))
  omega

theorem inner_card (hW : 1 ≤ W) (A B : ℤ) (hA : -1 ≤ A) (hB : B < (nb : ℤ) * W) :
    B - A - 2 * W ≤ ((inner W nb A B).card : ℤ) * W := by
  classical
  have hW' : (0 : ℤ) < W := by exact_mod_cast hW
  set k0 : ℤ := A / W + 1
  set k1 : ℤ := (B + 1) / W - 1
  have e0 := Int.emod_add_mul_ediv A W; have e0' := Int.emod_nonneg A (ne_of_gt hW'); have e0'' := Int.emod_lt_of_pos A hW'
  have e1 := Int.emod_add_mul_ediv (B + 1) W; have e1' := Int.emod_nonneg (B + 1) (ne_of_gt hW')
  have e1'' := Int.emod_lt_of_pos (B + 1) hW'
  by_cases hk : k1 < k0
  · have : (B + 1) / W ≤ A / W + 1 := by omega
    have : B + 1 < (A / W + 2) * W := by nlinarith
    have : (0 : ℤ) ≤ (inner W nb A B).card := Int.natCast_nonneg _
    nlinarith
  push Not at hk
  have hk0 : 0 ≤ k0 := by
    have : -1 ≤ A / W := by rw [Int.le_ediv_iff_mul_le hW']; omega
    omega
  have hsub : (Icc k0 k1).image Int.toNat ⊆ inner W nb A B := by
    intro k hk'
    obtain ⟨j, hj, rfl⟩ := mem_image.1 hk'
    rw [mem_Icc] at hj
    simp only [inner, mem_filter, mem_range]
    rw [Int.toNat_of_nonneg (by omega)]
    refine ⟨?_, by nlinarith, by nlinarith⟩
    have : j * W < (nb : ℤ) * W := by nlinarith
    have := lt_of_mul_lt_mul_right this hW'.le
    omega
  have hinj : Set.InjOn Int.toNat (Icc k0 k1 : Set ℤ) := by
    intro x hx y hy h
    simp only [coe_Icc, Set.mem_Icc] at hx hy
    omega
  have := card_le_card hsub
  rw [card_image_of_injOn hinj, Int.card_Icc] at this
  have : k1 + 1 - k0 ≤ ((inner W nb A B).card : ℤ) := by
    have h' : ((k1 + 1 - k0).toNat : ℤ) ≤ ((inner W nb A B).card : ℤ) := by exact_mod_cast this
    rwa [Int.toNat_of_nonneg (by omega)] at h'
  nlinarith

theorem inner_convex {A B : ℤ} {k k' j : ℕ} (hk : k ∈ inner W nb A B) (hk' : k' ∈ inner W nb A B)
    (h1 : k ≤ j) (h2 : j ≤ k') : j ∈ inner W nb A B := by
  simp only [inner, mem_filter, mem_range] at hk hk' ⊢
  have hW : (0 : ℤ) ≤ W := Int.natCast_nonneg W
  have e1 : (k : ℤ) ≤ j := by exact_mod_cast h1
  have e2 : (j : ℤ) ≤ k' := by exact_mod_cast h2
  exact ⟨by omega, by nlinarith, by nlinarith⟩

/-- No change between consecutive inner blocks: one majority on all inner blocks. -/
theorem inner_const {A B : ℤ} (h : ∀ k, k ∈ inner W nb A B → k + 1 ∈ inner W nb A B → ¬ change V 0 W k)
    {k k' : ℕ} (hk : k ∈ inner W nb A B) (hk' : k' ∈ inner W nb A B) : (maj V 0 W k ↔ maj V 0 W k') := by
  wlog hle : k ≤ k' generalizing k k'
  · exact (this hk' hk (by omega)).symm
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hle
  induction d with
  | zero => simp
  | succ d ih =>
    have hm : k + d ∈ inner W nb A B := inner_convex hk hk' (by omega) (by omega)
    have := h (k + d) hm (by rw [show k + d + 1 = k + (d + 1) by omega]; exact hk')
    unfold change at this
    push Not at this
    rw [ih hm (by omega), show k + (d + 1) = k + d + 1 by omega]
    tauto

theorem sum_maj (hW : 1 ≤ W) {A B : ℤ} (h : ∀ k ∈ inner W nb A B, maj V 0 W k) :
    ((inner W nb A B).card : ℤ) * W - ∑ k ∈ range nb, (min (inB V 0 W k) (outB V 0 W k) : ℤ) ≤
      ∑ k ∈ inner W nb A B, (inB V 0 W k : ℤ) := by
  have hsub : inner W nb A B ⊆ range nb := filter_subset _ _
  have h1 : ∑ k ∈ inner W nb A B, (min (inB V 0 W k) (outB V 0 W k) : ℤ) ≤
      ∑ k ∈ range nb, (min (inB V 0 W k) (outB V 0 W k) : ℤ) :=
    sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => le_min (Int.natCast_nonneg _) (Int.natCast_nonneg _))
  have h2 : ((inner W nb A B).card : ℤ) * W - ∑ k ∈ inner W nb A B, (min (inB V 0 W k) (outB V 0 W k) : ℤ) =
      ∑ k ∈ inner W nb A B, (inB V 0 W k : ℤ) := by
    rw [← nsmul_eq_mul, ← sum_const, ← sum_sub_distrib]
    apply sum_congr rfl
    intro k hk
    have hs := in_add_out (V := V) (a := 0) (W := W) k
    have hm := h k hk
    unfold maj at hm
    have hm' : ((outB V 0 W k : ℕ) : ℤ) ≤ inB V 0 W k := by exact_mod_cast hm
    rw [min_eq_right hm']; omega
  linarith

theorem sum_nmaj {A B : ℤ} (h : ∀ k ∈ inner W nb A B, ¬ maj V 0 W k) :
    ∑ k ∈ inner W nb A B, (inB V 0 W k : ℤ) ≤ ∑ k ∈ range nb, (min (inB V 0 W k) (outB V 0 W k) : ℤ) := by
  have hsub : inner W nb A B ⊆ range nb := filter_subset _ _
  refine le_trans (le_of_eq (sum_congr rfl fun k hk => ?_))
    (sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => le_min (Int.natCast_nonneg _) (Int.natCast_nonneg _)))
  have hm := h k hk
  unfold maj at hm; push Not at hm
  have hm' : ((inB V 0 W k : ℕ) : ℤ) ≤ outB V 0 W k := by exact_mod_cast hm.le
  rw [min_eq_left hm']

end Blocks

end BridgePlan.HalfA


-- ===== ProfilePieces =====

/-!
# Away from the limit breakpoints the profile is empty or full (TIPS l.33; LIMITFORMS l.43)

Blocks of length `W_n = o(p_n)` covering `[0, p_n]`, total minority `o(p_n)`: for `0 ≤ s ≤ u ≤ 1` with no
`Uf`-limit point of the normalized change positions in `[s, u]`, the increment of `dens` on `[s, u]` is
`0` or `u − s`.
-/

namespace BridgePlan.HalfA

open Finset Filter Topology Blocks

variable {T : ℕ → Finset ℤ} {p : ℕ → ℕ}

open Classical in
/-- Normalized positions of the changes of majority. -/
noncomputable def chPts (T : ℕ → Finset ℤ) (p W nb : ℕ → ℕ) (n : ℕ) : Finset ℝ :=
  ((range (nb n - 1)).filter (change (T n) 0 (W n))).image (fun k : ℕ => (((k : ℝ) + 1) * W n) / p n)

/-- The minority total. -/
def minT (T : ℕ → Finset ℤ) (W nb : ℕ → ℕ) (n : ℕ) : ℤ :=
  ∑ k ∈ range (nb n), (min (inB (T n) 0 (W n) k) (outB (T n) 0 (W n) k) : ℤ)

theorem filter_floor_eq (S : Finset ℤ) (x y : ℝ) :
    S.filter (fun z : ℤ => x < (z : ℝ) ∧ (z : ℝ) ≤ y) = S.filter (fun z => ⌊x⌋ < z ∧ z ≤ ⌊y⌋) := by
  ext z; simp only [mem_filter, Int.floor_lt, Int.le_floor]

theorem profile_pieces (hP : Profile T p) (W nb : ℕ → ℕ) (hW1 : ∀ᶠ n in Uf, 1 ≤ W n)
    (hcov : ∀ᶠ n in Uf, (p n : ℤ) < (nb n : ℤ) * W n)
    (hsmall : ∀ ε > (0 : ℝ), ∀ᶠ n in Uf, (W n : ℝ) + minT T W nb n ≤ ε * p n)
    {s u : ℝ} (hs : 0 ≤ s) (hsu : s ≤ u) (hu : u ≤ 1)
    (hX : ∀ β ∈ Set.Icc s u, β ∉ limPts (chPts T p W nb)) :
    (dens T p u - dens T p s = 0 ∧ ∀ᶠ n in Uf, ∀ k ∈ Blocks.inner (W n) (nb n) ⌊s * p n⌋ ⌊u * p n⌋,
        ¬ maj (T n) 0 (W n) k) ∨
      (dens T p u - dens T p s = u - s ∧ ∀ᶠ n in Uf, ∀ k ∈ Blocks.inner (W n) (nb n) ⌊s * p n⌋ ⌊u * p n⌋,
        maj (T n) 0 (W n) k) := by
  classical
  have havoid := limPts_avoid _ hX
  set A : ℕ → ℤ := fun n => ⌊s * p n⌋
  set B : ℕ → ℤ := fun n => ⌊u * p n⌋
  have hlim := (dens_tendsto hP (hs.trans hsu)).sub (dens_tendsto hP hs)
  have hdiff : ∀ n, 0 < p n → ratio T p u n - ratio T p s n = (cntI (T n) (A n) (B n) : ℝ) / p n := by
    intro n hn
    rw [ratio_sub n hn hsu, filter_floor_eq]; rfl
  -- basic eventual facts
  have hbase : ∀ᶠ n in Uf, 0 < p n ∧ 1 ≤ W n ∧ -1 ≤ A n ∧ B n < (nb n : ℤ) * W n := by
    filter_upwards [hP.big 1, hW1, hcov] with n hn hw hc
    have hp0 : (0 : ℝ) ≤ p n := Nat.cast_nonneg _
    refine ⟨hn, hw, ?_, ?_⟩
    · have := Int.floor_nonneg.2 (mul_nonneg hs hp0); simp only [A]; omega
    · have : B n ≤ (p n : ℤ) := by
        simp only [B]; apply Int.floor_le_iff.2
        push_cast; nlinarith
      omega
  -- one majority on the inner blocks
  have hconst : ∀ᶠ n in Uf, ∀ k ∈ Blocks.inner (W n) (nb n) (A n) (B n), ∀ k' ∈ Blocks.inner (W n) (nb n) (A n) (B n),
      (maj (T n) 0 (W n) k ↔ maj (T n) 0 (W n) k') := by
    filter_upwards [havoid, hbase] with n hn hb
    obtain ⟨hp0, hw, hA, hB⟩ := hb
    intro k hk k' hk'
    refine inner_const (fun j hj hj1 hch => ?_) hk hk'
    simp only [Blocks.inner, mem_filter, mem_range] at hj hj1
    have hp' : (0 : ℝ) < p n := by exact_mod_cast hp0
    apply hn ((((j : ℝ) + 1) * W n) / p n)
    · exact mem_image.2 ⟨j, mem_filter.2 ⟨mem_range.2 (by omega), hch⟩, rfl⟩
    · have h1 : A n < ((j : ℤ) + 1) * W n := by nlinarith [hj.2.1]
      have h2 : ((j : ℤ) + 1) * W n ≤ B n := by
        have := hj1.2.2; push_cast at this; nlinarith
      have h1' : s * p n < (((j : ℤ) + 1) * W n : ℤ) := Int.floor_lt.1 h1
      have h2' : ((((j : ℤ) + 1) * W n : ℤ) : ℝ) ≤ u * p n := Int.le_floor.1 h2
      push_cast at h1' h2'
      constructor
      · rw [le_div_iff₀ hp']; linarith
      · rw [div_le_iff₀ hp']; linarith
  by_cases hQ : ∀ᶠ n in Uf, ∀ k ∈ Blocks.inner (W n) (nb n) (A n) (B n), maj (T n) 0 (W n) k
  · right
    refine ⟨?_, hQ⟩
    have hlow : u - s ≤ dens T p u - dens T p s := by
      refine le_of_forall_pos_lt_add fun ε hε => ?_
      have hev : ∀ᶠ n in Uf, u - s - ε / 2 ≤ ratio T p u n - ratio T p s n := by
        filter_upwards [hQ, hbase, hsmall (ε / 8) (by positivity), inv_small hP (show 0 < ε / 4 by positivity)]
          with n hq hb hsm hinv
        obtain ⟨hp0, hw, hA, hB⟩ := hb
        have hp' : (0 : ℝ) < p n := by exact_mod_cast hp0
        rw [hdiff n hp0, le_div_iff₀ hp']
        have c1 := cnt_ge (V := T n) hw (A n) (B n) (nb := nb n)
        have c2 := sum_maj (V := T n) (nb := nb n) hw hq
        have c3 := inner_card (nb := nb n) hw (A n) (B n) hA hB
        have fa := Int.floor_le (s * p n); have fb := Int.lt_floor_add_one (u * p n)
        have hm0 : (0 : ℤ) ≤ minT T W nb n := sum_nonneg fun _ _ => le_min (Int.natCast_nonneg _) (Int.natCast_nonneg _)
        have key : (B n : ℤ) - A n - 2 * W n - minT T W nb n ≤ cntI (T n) (A n) (B n) := by
          have : (∑ k ∈ Blocks.inner (W n) (nb n) (A n) (B n), (inB (T n) 0 (W n) k : ℤ)) ≤ cntI (T n) (A n) (B n) := by
            exact_mod_cast c1
          unfold minT; linarith
        have key' : ((B n : ℤ) : ℝ) - A n - 2 * W n - minT T W nb n ≤ cntI (T n) (A n) (B n) := by
          exact_mod_cast key
        have hm0' : (0 : ℝ) ≤ minT T W nb n := by exact_mod_cast hm0
        nlinarith
      have := ge_of_tendsto hlim hev
      linarith
    have := dens_lip hP hs hsu
    linarith
  · left
    have hnQ : ∀ᶠ n in Uf, ¬ ∀ k ∈ Blocks.inner (W n) (nb n) (A n) (B n), maj (T n) 0 (W n) k :=
      (Ultrafilter.eventually_not (f := hyperfilter ℕ)).2 hQ
    refine ⟨?_, ?_⟩
    rotate_left
    · filter_upwards [hnQ, hconst] with n hq hc
      push Not at hq
      obtain ⟨k0, hk0, hk0m⟩ := hq
      exact fun k hk hm => hk0m ((hc k hk k0 hk0).1 hm)
    have hup : dens T p u - dens T p s ≤ 0 := by
      refine le_of_forall_pos_lt_add fun ε hε => ?_
      have hev : ∀ᶠ n in Uf, ratio T p u n - ratio T p s n ≤ ε / 2 := by
        filter_upwards [hnQ, hconst, hbase, hsmall (ε / 8) (by positivity)] with n hq hc hb hsm
        obtain ⟨hp0, hw, hA, hB⟩ := hb
        have hp' : (0 : ℝ) < p n := by exact_mod_cast hp0
        push Not at hq
        obtain ⟨k0, hk0, hk0m⟩ := hq
        have hall : ∀ k ∈ Blocks.inner (W n) (nb n) (A n) (B n), ¬ maj (T n) 0 (W n) k :=
          fun k hk hm => hk0m ((hc k hk k0 hk0).1 hm)
        rw [hdiff n hp0, div_le_iff₀ hp']
        have c1 := cnt_le (V := T n) hw (A n) (B n) hA hB
        have c2 := sum_nmaj (V := T n) (nb := nb n) hall
        have key : (cntI (T n) (A n) (B n) : ℤ) ≤ minT T W nb n + 2 * W n := by unfold minT; linarith
        have key' : (cntI (T n) (A n) (B n) : ℝ) ≤ minT T W nb n + 2 * W n := by exact_mod_cast key
        have hW0 : (0 : ℝ) ≤ W n := Nat.cast_nonneg _
        have hm0 : (0 : ℤ) ≤ minT T W nb n := sum_nonneg fun _ _ => le_min (Int.natCast_nonneg _) (Int.natCast_nonneg _)
        have hm0' : (0 : ℝ) ≤ minT T W nb n := by exact_mod_cast hm0
        nlinarith
      have := le_of_tendsto hlim hev
      linarith
    have := dens_mono hP hs hsu
    linarith

end BridgePlan.HalfA

-- ===== BlocksOfStep =====

/-!
# Block data from the step bound (TIPS l.33: `O(W²)` opposite pairs, `O(W)` minority, `O(1)` changes)

If `wcost V (jg) ≤ (39 + j/K) B` for `j ≥ 0` with `2W ≤ 10K`, then for every residue class `r` mod `g`
(blocks of length `W`): `Σ min ≤ 392 B` and `W · #changes ≤ 784 B`.
-/

namespace BridgePlan.HalfA

namespace Blocks

open Finset

theorem sum_step_le {V : Finset ℤ} {g K B : ℤ} {W : ℕ} (hK : 1 ≤ K) (hKW : 2 * (W : ℤ) ≤ 10 * K) (hB : 0 ≤ B)
    (hstep : ∀ j : ℤ, 0 ≤ j → j < 2 * W → (wcost V (j * g) : ℤ) ≤ (39 + j / K) * B) :
    (∑ s ∈ Icc (1 : ℤ) (2 * W - 1), 2 * wcost V (s * g) : ℤ) ≤ 196 * W * B := by
  have hterm : ∀ s ∈ Icc (1 : ℤ) (2 * W - 1), (2 * wcost V (s * g) : ℤ) ≤ 98 * B := by
    intro s hs
    rw [mem_Icc] at hs
    have h1 := hstep s (by omega) (by omega)
    have h2 : s / K ≤ 10 := by
      rw [Int.ediv_le_iff_le_mul (by omega)]; nlinarith
    have h3 : (39 + s / K) * B ≤ 49 * B := by nlinarith
    push_cast; linarith
  calc (∑ s ∈ Icc (1 : ℤ) (2 * W - 1), 2 * wcost V (s * g) : ℤ)
      ≤ ∑ _s ∈ Icc (1 : ℤ) (2 * W - 1), 98 * B := by push_cast; exact sum_le_sum hterm
    _ = ((Icc (1 : ℤ) (2 * W - 1)).card : ℤ) * (98 * B) := by rw [sum_const, nsmul_eq_mul]
    _ ≤ 196 * W * B := by
      rw [Int.card_Icc]
      rcases le_total 0 (2 * (W : ℤ) - 1 + 1 - 1) with h | h
      · rw [Int.toNat_of_nonneg h]; nlinarith
      · rw [Int.toNat_of_nonpos h]; simp; nlinarith

theorem blocks_of_step {V : Finset ℤ} {g r K B : ℤ} {W n : ℕ} (hg : g ≠ 0) (hW : 1 ≤ W) (hK : 1 ≤ K)
    (hKW : 2 * (W : ℤ) ≤ 10 * K) (hB : 0 ≤ B)
    (hstep : ∀ j : ℤ, 0 ≤ j → j < 2 * W → (wcost V (j * g) : ℤ) ≤ (39 + j / K) * B)
    [DecidablePred (change (cls V g r) 0 W)] :
    (∑ k ∈ range n, (min (inB (cls V g r) 0 W k) (outB (cls V g r) 0 W k) : ℤ)) ≤ 392 * B ∧
      (W : ℤ) * ((range (n - 1)).filter (change (cls V g r) 0 W)).card ≤ 784 * B := by
  have hQ := Q_cls_le (V := V) (r := r) hg 0 W n
  have hS := sum_step_le (V := V) (g := g) (W := W) hK hKW hB hstep
  have hQ' : ((Qs (cls V g r) 0 W n).card : ℤ) ≤ 196 * W * B := by
    have : ((Qs (cls V g r) 0 W n).card : ℤ) ≤ (∑ s ∈ Icc (1 : ℤ) (2 * W - 1), 2 * wcost V (s * g) : ℕ) := by
      exact_mod_cast hQ
    push_cast at this; linarith
  have hm := minority_le (V := cls V g r) (a := 0) (n := n) hW
  have hc := changes_le (V := cls V g r) (a := 0) (n := n) hW
  have hW' : (0 : ℤ) < W := by exact_mod_cast hW
  constructor
  · have : (W : ℤ) * (∑ k ∈ range n, min (inB (cls V g r) 0 W k) (outB (cls V g r) 0 W k) : ℕ) ≤
        2 * (Qs (cls V g r) 0 W n).card := by exact_mod_cast hm
    push_cast at this
    have : (W : ℤ) * ∑ k ∈ range n, (min (inB (cls V g r) 0 W k) (outB (cls V g r) 0 W k) : ℤ) ≤ W * (392 * B) := by
      push_cast; nlinarith
    exact le_of_mul_le_mul_left this hW'
  · have : (W : ℤ) * W * ((range (n - 1)).filter (change (cls V g r) 0 W)).card ≤
        4 * (Qs (cls V g r) 0 W n).card := by exact_mod_cast hc
    have : (W : ℤ) * (W * ((range (n - 1)).filter (change (cls V g r) 0 W)).card) ≤ W * (784 * B) := by
      nlinarith
    exact le_of_mul_le_mul_left this hW'

end Blocks

end BridgePlan.HalfA

-- ===== RegionCount =====

namespace BridgePlan.HalfA

namespace Blocks

open Finset

/-- If all inner blocks of `(A, B]` are majority-out, `(A, B]` carries at most the minority total plus `2W`. -/
theorem region_count {V : Finset ℤ} {W nb : ℕ} (hW : 1 ≤ W) {A B : ℤ} (hA : -1 ≤ A) (hB : B < (nb : ℤ) * W)
    (hout : ∀ k ∈ inner W nb A B, ¬ maj V 0 W k) :
    (cntI V A B : ℤ) ≤ ∑ k ∈ range nb, (min (inB V 0 W k) (outB V 0 W k) : ℤ) + 2 * W := by
  have h1 := cnt_le (V := V) hW A B hA hB
  have h2 := sum_nmaj (V := V) (nb := nb) hout
  linarith

end Blocks

end BridgePlan.HalfA
