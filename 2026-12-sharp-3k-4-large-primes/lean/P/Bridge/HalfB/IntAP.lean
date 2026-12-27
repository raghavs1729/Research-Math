import P.Bridge.Defs
import Mathlib.Combinatorics.Additive.CauchyDavenport

/-!
# Block `HalfB`: the equality case of integer addition

If finite `A, B ⊆ ℤ` with `|A|, |B| ≥ 2` have `|A + B| ≤ |A| + |B| − 1`, then both are arithmetic
progressions with one common step (used by NOSHORT l.26, l.38; TAILPRICE l.17; HALFTURN l.59–63;
QUARTERTRANSFER l.65, l.110; SEAM l.80). Not in mathlib (searched `Mathlib/Combinatorics/Additive`).

Proof: with `b₀ < b₁` the two least elements of `B` and `d = b₁ − b₀`, the sums `A + {b₀, b₁}` and
`max A + b` (`b ∈ B`, `b > b₁`) are distinct, so `|A ∪ (A + d)| ≤ |A| + 1`, i.e. `|A ∩ (A + d)| ≥ |A| − 1`:
every element but the least has its `d`-predecessor in `A`, so `A` is the progression of step `d` from
`min A`. Symmetrically `B` has step `a₁ − a₀`, which is `d`.
-/

open Finset
open scoped Pointwise

namespace BridgePlan.HalfB.IntAP

/-- A set in which every element but the least has its `d`-predecessor is a progression. -/
theorem ap_of_pred (A : Finset ℤ) (hA : A.Nonempty) (d : ℤ) (hd : 0 < d)
    (hpred : ∀ x ∈ A, x ≠ A.min' hA → x - d ∈ A) :
    A = (range A.card).image (fun j : ℕ => A.min' hA + d * j) := by
  set a0 := A.min' hA
  -- every element is `a0 + d j` with all smaller indices present
  have hdesc : ∀ (j : ℕ) (x : ℤ), x ∈ A → x - a0 < d * j →
      ∃ i : ℕ, i < j ∧ x = a0 + d * i ∧ ∀ i' ≤ i, a0 + d * i' ∈ A := by
    intro j
    induction j with
    | zero => intro x hx h; have := min'_le A x hx; simp at h; omega
    | succ j ih =>
      intro x hx h
      by_cases hx0 : x = a0
      · refine ⟨0, by omega, by simp [hx0], fun i' hi' => ?_⟩
        have : i' = 0 := by omega
        subst this; simp [hx0 ▸ hx]
      · have hxd := hpred x hx hx0
        have hle := min'_le A (x - d) hxd
        obtain ⟨i, hi, he, hall⟩ := ih (x - d) hxd (by push_cast at h; nlinarith)
        refine ⟨i + 1, by omega, by push_cast; linarith, fun i' hi' => ?_⟩
        rcases Nat.lt_or_ge i' (i + 1) with h1 | h1
        · exact hall i' (by omega)
        · have : i' = i + 1 := by omega
          subst this
          push_cast
          convert hx using 1; linarith
  -- the index set
  set I : Finset ℕ := (range (A.card + 1)).filter (fun j => a0 + d * j ∈ A)
  have himg : A = I.image (fun j : ℕ => a0 + d * j) := by
    ext x
    simp only [mem_image, I, mem_filter, mem_range]
    constructor
    · intro hx
      obtain ⟨i, -, he, hall⟩ := hdesc ((x - a0).toNat + 1) x hx (by
        have := min'_le A x hx
        have : (x - a0) < d * ((x - a0).toNat + 1 : ℕ) := by
          push_cast; rw [Int.toNat_of_nonneg (by omega)]; nlinarith
        exact this)
      -- `i ≤ |A|`: the `i + 1` elements `a0 + d i'` are distinct members of `A`
      have hcard : i + 1 ≤ A.card := by
        have : (range (i + 1)).image (fun j : ℕ => a0 + d * j) ⊆ A := by
          intro y hy; obtain ⟨i', hi', rfl⟩ := mem_image.1 hy
          exact hall i' (by simp at hi'; omega)
        have h2 := card_le_card this
        rwa [card_image_of_injective _ (fun a b e => by
          have : d * (a : ℤ) = d * b := by simpa using e
          exact_mod_cast mul_left_cancel₀ hd.ne' this), card_range] at h2
      exact ⟨i, ⟨by omega, he ▸ hx⟩, he.symm⟩
    · rintro ⟨j, ⟨-, hj⟩, rfl⟩; exact hj
  -- `I` is an initial segment, hence `range |A|`
  have hinit : ∀ j ∈ I, ∀ j' ≤ j, j' ∈ I := by
    intro j hj j' hj'
    simp only [I, mem_filter, mem_range] at hj ⊢
    obtain ⟨i, -, he, hall⟩ := hdesc (j + 1) _ hj.2 (by push_cast; nlinarith)
    have : i = j := by
      have : d * (i : ℤ) = d * j := by linarith
      exact_mod_cast mul_left_cancel₀ hd.ne' this
    subst this
    exact ⟨by omega, hall j' hj'⟩
  have hIc : I.card = A.card := by
    rw [himg, card_image_of_injective _ (fun a b e => by
      have : d * (a : ℤ) = d * b := by simpa using e
      exact_mod_cast mul_left_cancel₀ hd.ne' this)]
  have hIr : I = range A.card := by
    apply eq_of_subset_of_card_le
    · intro j hj
      rw [mem_range]
      by_contra hc; push Not at hc
      have : range (A.card + 1) ⊆ I := fun j' hj' => hinit j hj j' (by simp at hj'; omega)
      have := card_le_card this
      simp at this; omega
    · simp [hIc]
  conv_lhs => rw [himg, hIr]

/-- The gap between the two least elements. -/
noncomputable def gap (B : Finset ℤ) (hB : 2 ≤ B.card) : ℤ :=
  (B.erase (B.min' (card_pos.1 (by omega)))).min' (by
    rw [← card_pos, card_erase_of_mem (min'_mem _ _)]; omega) - B.min' (card_pos.1 (by omega))

theorem gap_pos (B : Finset ℤ) (hB : 2 ≤ B.card) : 0 < gap B hB := by
  set b0 := B.min' (card_pos.1 (by omega))
  have hne : (B.erase b0).Nonempty := by
    rw [← card_pos, card_erase_of_mem (min'_mem _ _)]; omega
  have e : gap B hB = (B.erase b0).min' hne - b0 := rfl
  rw [e]
  have hm := min'_mem _ hne
  have h1 := min'_le B _ (mem_of_mem_erase hm)
  have h2 := ne_of_mem_erase hm
  have : b0 < (B.erase b0).min' hne := lt_of_le_of_ne h1 (Ne.symm h2)
  omega

/-- One half: `A` is a progression of step `gap B`. -/
theorem half (A B : Finset ℤ) (hA : A.Nonempty) (hB : 2 ≤ B.card)
    (hs : (A + B).card + 1 ≤ A.card + B.card) :
    A = (range A.card).image (fun j : ℕ => A.min' hA + gap B hB * j) := by
  classical
  set d := gap B hB with hd_def
  have hd := gap_pos B hB
  set b0 := B.min' (card_pos.1 (by omega)) with hb0
  have hne : (B.erase b0).Nonempty := by
    rw [← card_pos, card_erase_of_mem (min'_mem _ _)]; omega
  set b1 := (B.erase b0).min' hne with hb1
  have hb1d : b1 = b0 + d := by
    have : d = b1 - b0 := rfl
    omega
  have hb0m : b0 ∈ B := min'_mem _ _
  have hb1m : b1 ∈ B := mem_of_mem_erase (min'_mem _ hne)
  set aM := A.max' hA
  have haM : aM ∈ A := max'_mem _ _
  set S1 := A.image (· + b0) ∪ A.image (· + b1)
  set S2 := (B.filter (b1 < ·)).image (aM + ·)
  have hS1 : S1 ⊆ A + B := by
    intro x hx
    rcases mem_union.1 hx with h | h <;> obtain ⟨a, ha, rfl⟩ := mem_image.1 h
    · exact add_mem_add ha hb0m
    · exact add_mem_add ha hb1m
  have hS2 : S2 ⊆ A + B := by
    intro x hx; obtain ⟨b, hb, rfl⟩ := mem_image.1 hx
    exact add_mem_add haM (mem_filter.1 hb).1
  have hdisj : Disjoint S1 S2 := by
    rw [disjoint_left]
    intro x hx hx2
    obtain ⟨b, hb, rfl⟩ := mem_image.1 hx2
    have hbb := (mem_filter.1 hb).2
    rcases mem_union.1 hx with h | h <;> obtain ⟨a, ha, he⟩ := mem_image.1 h
    · have := le_max' A a ha; omega
    · have := le_max' A a ha; omega
  have hS2c : S2.card + 2 = B.card := by
    rw [card_image_of_injective _ (add_right_injective aM)]
    have : B.filter (b1 < ·) = (B.erase b0).erase b1 := by
      ext b
      simp only [mem_filter, mem_erase]
      constructor
      · rintro ⟨hb, hlt⟩
        exact ⟨by omega, by have := min'_le B b hb; omega, hb⟩
      · rintro ⟨h1, h2, hb⟩
        refine ⟨hb, lt_of_le_of_ne (min'_le _ b (mem_erase.2 ⟨h2, hb⟩)) (Ne.symm h1)⟩
    rw [this, card_erase_of_mem (min'_mem _ hne), card_erase_of_mem hb0m]
    omega
  have hS1c : S1.card = (A ∪ A.image (· + d)).card := by
    have : S1 = (A ∪ A.image (· + d)).image (· + b0) := by
      ext x
      simp only [S1, mem_image, mem_union]
      constructor
      · rintro (⟨a, ha, rfl⟩ | ⟨a, ha, rfl⟩)
        · exact ⟨a, Or.inl ha, rfl⟩
        · exact ⟨a + d, Or.inr ⟨a, ha, rfl⟩, by rw [hb1d]; ring⟩
      · rintro ⟨y, hy | ⟨a, ha, rfl⟩, rfl⟩
        · exact Or.inl ⟨y, hy, rfl⟩
        · exact Or.inr ⟨a, ha, by rw [hb1d]; ring⟩
    rw [this, card_image_of_injective _ (add_left_injective b0)]
  have hsum := card_le_card (union_subset hS1 hS2)
  rw [card_union_of_disjoint hdisj] at hsum
  have hui := card_union_add_card_inter A (A.image (· + d))
  rw [card_image_of_injective _ (add_left_injective d)] at hui
  -- `A ∩ (A + d) = A ∖ {min A}`
  set a0 := A.min' hA
  have hsub : A ∩ A.image (· + d) ⊆ A.erase a0 := by
    intro x hx
    obtain ⟨hxA, hx2⟩ := mem_inter.1 hx
    obtain ⟨a, ha, rfl⟩ := mem_image.1 hx2
    refine mem_erase.2 ⟨?_, hxA⟩
    have := min'_le A a ha; omega
  have heq : A ∩ A.image (· + d) = A.erase a0 := by
    apply eq_of_subset_of_card_le hsub
    rw [card_erase_of_mem (min'_mem _ _)]
    omega
  apply ap_of_pred A hA d hd
  intro x hx hx0
  have : x ∈ A ∩ A.image (· + d) := heq ▸ mem_erase.2 ⟨hx0, hx⟩
  obtain ⟨a, ha, rfl⟩ := mem_image.1 (mem_inter.1 this).2
  simpa using ha

/-- **Equality case of integer addition**: one common step. -/
theorem common_step (A B : Finset ℤ) (hA : 2 ≤ A.card) (hB : 2 ≤ B.card)
    (hs : (A + B).card + 1 ≤ A.card + B.card) :
    ∃ d : ℤ, 0 < d ∧
      A = (range A.card).image (fun j : ℕ => A.min' (card_pos.1 (by omega)) + d * j) ∧
      B = (range B.card).image (fun j : ℕ => B.min' (card_pos.1 (by omega)) + d * j) := by
  have h1 := half A B (card_pos.1 (by omega)) hB hs
  have h2 := half B A (card_pos.1 (by omega)) hA (by rw [show B + A = A + B from add_comm B A]; omega)
  refine ⟨gap B hB, gap_pos B hB, h1, ?_⟩
  -- `gap A = gap B`: the second least element of `A` is `min A + gap B`
  have hg : gap A hA = gap B hB := by
    set a0 := A.min' (card_pos.1 (by omega))
    have hne : (A.erase a0).Nonempty := by
      rw [← card_pos, card_erase_of_mem (min'_mem _ _)]; omega
    have hmem : a0 + gap B hB ∈ A.erase a0 := by
      have hgp := gap_pos B hB
      refine mem_erase.2 ⟨by omega, ?_⟩
      rw [h1]; exact mem_image.2 ⟨1, by simp; omega, by simp⟩
    have hmin : (A.erase a0).min' hne = a0 + gap B hB := by
      apply le_antisymm (min'_le _ _ hmem)
      apply le_min'
      intro y hy
      have hyA := mem_of_mem_erase hy
      have hy0 := ne_of_mem_erase hy
      rw [h1] at hyA
      obtain ⟨j, hj, rfl⟩ := mem_image.1 hyA
      have hgp := gap_pos B hB
      rcases Nat.eq_zero_or_pos j with rfl | hj0
      · simp at hy0
      · have : (1 : ℤ) ≤ j := by exact_mod_cast hj0
        nlinarith
    have e : gap A hA = (A.erase a0).min' hne - a0 := rfl
    rw [e, hmin]; ring
  rw [← hg]; exact h2

end BridgePlan.HalfB.IntAP
