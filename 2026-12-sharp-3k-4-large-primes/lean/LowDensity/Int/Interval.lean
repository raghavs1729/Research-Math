/-
Integer 3k-4 theorem: the long interval inside `A + B` (Bardaji–Grynkiewicz, Proposition 2.6).
-/
import LowDensity.Int.NoCross

open Finset
open scoped Pointwise

namespace LowDensityLib.Int

variable {A B : Finset ℤ} {ℓ m : ℤ}

/-- Pure counting: if `-1 ≤ e < c ≤ m + 1`, the initial segments up to `e` hold at most `e + 1`
elements of `A` and `B` together, and the final segments `A ∩ [c+ℓ-m, ℓ]`, `B ∩ [c, m]` hold at
most `m - c + 1`, then `|A| + |B| ≤ ℓ + c - e`. -/
theorem card_add_card_le_of_counts (h : Normal A B ℓ m) {e c : ℤ} (he : -1 ≤ e) (hec : e < c)
    (hc : c ≤ m + 1)
    (hleft : (#(A ∩ Icc 0 e) : ℤ) + #(B ∩ Icc 0 e) ≤ e + 1)
    (hright : (#(A ∩ Icc (c + ℓ - m) ℓ) : ℤ) + #(B ∩ Icc c m) ≤ m - c + 1) :
    (#A : ℤ) + #B ≤ ℓ + c - e := by
  classical
  have hml := h.le
  -- `A ⊆ [0, e] ∪ (e, c + ℓ - m) ∪ [c + ℓ - m, ℓ]`
  have hA : A ⊆ (A ∩ Icc 0 e) ∪ (Ioo e (c + ℓ - m) ∪ (A ∩ Icc (c + ℓ - m) ℓ)) := by
    intro a ha
    have := mem_Icc.mp (h.subA ha)
    simp only [mem_union, mem_inter, mem_Icc, mem_Ioo]
    by_cases h1 : a ≤ e
    · exact Or.inl ⟨ha, this.1, h1⟩
    · by_cases h2 : a < c + ℓ - m
      · exact Or.inr (Or.inl ⟨by omega, h2⟩)
      · exact Or.inr (Or.inr ⟨ha, by omega, this.2⟩)
  -- `B ⊆ [0, e] ∪ (e, c) ∪ [c, m]`
  have hB : B ⊆ (B ∩ Icc 0 e) ∪ (Ioo e c ∪ (B ∩ Icc c m)) := by
    intro b hb
    have := mem_Icc.mp (h.subB hb)
    simp only [mem_union, mem_inter, mem_Icc, mem_Ioo]
    by_cases h1 : b ≤ e
    · exact Or.inl ⟨hb, this.1, h1⟩
    · by_cases h2 : b < c
      · exact Or.inr (Or.inl ⟨by omega, h2⟩)
      · exact Or.inr (Or.inr ⟨hb, by omega, this.2⟩)
  have hA' := (card_le_card hA).trans ((card_union_le _ _).trans
    (Nat.add_le_add_left (card_union_le _ _) _))
  have hB' := (card_le_card hB).trans ((card_union_le _ _).trans
    (Nat.add_le_add_left (card_union_le _ _) _))
  have h1 : (#(Ioo e (c + ℓ - m)) : ℤ) = c + ℓ - m - e - 1 := by
    rw [Int.card_Ioo, Int.toNat_of_nonneg (by omega)]
  have h2 : (#(Ioo e c) : ℤ) = c - e - 1 := by
    rw [Int.card_Ioo, Int.toNat_of_nonneg (by omega)]
  omega

/-- **The long interval.**  Under the hypotheses of `left_lt_right`, `A + B` contains an interval
of `|A| + |B| - 1` consecutive integers. -/
theorem exists_Icc_subset_add (h : Normal A B ℓ m) (hd : ℓ + 1 - #A ≤ (#B : ℤ) - 2)
    (hs : (#(A + B) : ℤ) ≤ #A + 2 * #B - 3)
    (hs' : A ⊆ B → (#(A + B) : ℤ) ≤ #A + 2 * #B - 4) :
    ∃ c₀ : ℤ, Icc c₀ (c₀ + #A + #B - 2) ⊆ A + B := by
  classical
  have hm0 : 0 ≤ m := (mem_Icc.mp (h.subB h.topB)).1
  have hml := h.le
  -- `e`: the largest left hole, or `-1` if there is none
  obtain ⟨e, he, heL, hemax⟩ : ∃ e : ℤ, -1 ≤ e ∧ (e = -1 ∨ e ∈ leftHoles A B m) ∧
      ∀ x ∈ leftHoles A B m, x ≤ e := by
    rcases (leftHoles A B m).eq_empty_or_nonempty with hL | hL
    · exact ⟨-1, le_refl _, Or.inl rfl, by simp [hL]⟩
    · refine ⟨_, ?_, Or.inr (max'_mem _ hL), fun x hx => le_max' _ x hx⟩
      have := (mem_Ico.mp (mem_filter.mp (max'_mem _ hL)).1).1
      omega
  -- `c`: the smallest right hole, or `m + 1` if there is none
  obtain ⟨c, hc, hcR, hcmin⟩ : ∃ c : ℤ, c ≤ m + 1 ∧ (c = m + 1 ∨ c ∈ rightHoles A B ℓ m) ∧
      ∀ y ∈ rightHoles A B ℓ m, c ≤ y := by
    rcases (rightHoles A B ℓ m).eq_empty_or_nonempty with hR | hR
    · exact ⟨m + 1, le_refl _, Or.inl rfl, by simp [hR]⟩
    · refine ⟨_, ?_, Or.inr (min'_mem _ hR), fun y hy => min'_le _ y hy⟩
      have := (mem_Icc.mp (mem_filter.mp (min'_mem _ hR)).1).2
      omega
  have hLmem : ∀ {x}, x ∈ leftHoles A B m ↔ (0 ≤ x ∧ x < m) ∧ x ∉ A + B := by
    intro x; simp [leftHoles]
  have hRmem : ∀ {y}, y ∈ rightHoles A B ℓ m ↔ (1 ≤ y ∧ y ≤ m) ∧ y + ℓ ∉ A + B := by
    intro y; simp [rightHoles]
  -- left holes precede right holes
  have hec : e < c := by
    rcases heL with rfl | heL
    · rcases hcR with rfl | hcR
      · omega
      · have := (hRmem.mp hcR).1.1; omega
    · rcases hcR with rfl | hcR
      · have := (hLmem.mp heL).1.2; omega
      · exact left_lt_right h hd hs hs' heL hcR
  have hleft : (#(A ∩ Icc 0 e) : ℤ) + #(B ∩ Icc 0 e) ≤ e + 1 := by
    rcases heL with rfl | heL
    · simp
    · obtain ⟨⟨h0, h1⟩, h2⟩ := hLmem.mp heL
      exact left_count h h0 h1.le h2
  have hright : (#(A ∩ Icc (c + ℓ - m) ℓ) : ℤ) + #(B ∩ Icc c m) ≤ m - c + 1 := by
    rcases hcR with rfl | hcR
    · have e1 : Icc (m + 1 + ℓ - m) ℓ = ∅ := Icc_eq_empty (by omega)
      simp [e1]
    · obtain ⟨⟨h0, h1⟩, h2⟩ := hRmem.mp hcR
      exact right_count h (by omega) h1 h2
  have hcount := card_add_card_le_of_counts h he hec hc hleft hright
  have hmid := Icc_subset_add h (by omega : ℓ + 1 - #A ≤ (#B : ℤ) - 1)
  -- the interval `[e + 1, ℓ + c - 1]` lies in `A + B`
  refine ⟨e + 1, fun z hz => ?_⟩
  obtain ⟨hz1, hz2⟩ := mem_Icc.mp hz
  by_contra hzn
  rcases lt_or_ge z m with hzm | hzm
  · have := hemax z (hLmem.mpr ⟨⟨by omega, hzm⟩, hzn⟩)
    omega
  · rcases le_or_gt z ℓ with hzl | hzl
    · exact hzn (hmid (mem_Icc.mpr ⟨hzm, hzl⟩))
    · have := hcmin (z - ℓ) (hRmem.mpr ⟨⟨by omega, by omega⟩, by simpa using hzn⟩)
      omega

end LowDensityLib.Int

#print axioms LowDensityLib.Int.card_add_card_le_of_counts
#print axioms LowDensityLib.Int.exists_Icc_subset_add
