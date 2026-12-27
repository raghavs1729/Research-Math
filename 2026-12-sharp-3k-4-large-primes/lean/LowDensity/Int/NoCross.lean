/-
Integer 3k-4 theorem: left holes precede right holes (Bardaji–Grynkiewicz, Proposition 2.5).

Call `x ∈ [0, m)` a *left hole* if `x ∉ A + B`, and `y ∈ [1, m]` a *right hole* if
`y + ℓ ∉ A + B`.  Under the small-sumset hypothesis every left hole is smaller than every right
hole.
-/
import LowDensity.Int.Holes

open Finset
open scoped Pointwise

namespace LowDensityLib.Int

variable {A B : Finset ℤ} {ℓ m : ℤ}

/-- Left holes of `A + B`, as a finset. -/
def leftHoles (A B : Finset ℤ) (m : ℤ) : Finset ℤ := (Ico 0 m).filter (fun x => x ∉ A + B)

/-- Right holes of `A + B` (shifted down by `ℓ`), as a finset. -/
def rightHoles (A B : Finset ℤ) (ℓ m : ℤ) : Finset ℤ :=
  (Icc 1 m).filter (fun y => y + ℓ ∉ A + B)

/-- Splitting a subset of `[0, n]` at two cut points `c ≤ x`: the pieces `[0, x]` and `[c, n]`
cover the set and overlap in `[c, x]`. -/
theorem card_split_eq {S : Finset ℤ} {n : ℤ} (hS : S ⊆ Icc 0 n) {c x : ℤ} (hcx : c ≤ x) :
    #(S ∩ Icc 0 x) + #(S ∩ Icc c n) = #S + #(S ∩ Icc c x) := by
  have hu : (S ∩ Icc 0 x) ∪ (S ∩ Icc c n) = S := by
    ext z
    simp only [mem_union, mem_inter, mem_Icc]
    constructor
    · rintro (hz | hz) <;> exact hz.1
    · intro hz
      have := mem_Icc.1 (hS hz)
      by_cases hzx : z ≤ x
      · exact Or.inl ⟨hz, this.1, hzx⟩
      · exact Or.inr ⟨hz, by omega, this.2⟩
  have hi : (S ∩ Icc 0 x) ∩ (S ∩ Icc c n) = S ∩ Icc c x := by
    ext z
    simp only [mem_inter, mem_Icc]
    constructor
    · rintro ⟨⟨hz, -, h2⟩, -, h3, -⟩
      exact ⟨hz, h3, h2⟩
    · rintro ⟨hz, h1, h2⟩
      have := mem_Icc.1 (hS hz)
      exact ⟨⟨hz, this.1, h2⟩, hz, h1, this.2⟩
  have := card_union_add_card_inter (S ∩ Icc 0 x) (S ∩ Icc c n)
  rw [hu, hi] at this
  omega

/-- Splitting a subset of `[0, n]` at two cut points `x < c`: the pieces `[0, x]`, `[c, n]` miss
at most the open interval `(x, c)`. -/
theorem card_split_le {S : Finset ℤ} {n : ℤ} (hS : S ⊆ Icc 0 n) (c x : ℤ) :
    #S ≤ #(S ∩ Icc 0 x) + #(S ∩ Icc c n) + #(Ioo x c) := by
  have hsub : S ⊆ (S ∩ Icc 0 x) ∪ (S ∩ Icc c n) ∪ Ioo x c := by
    intro z hz
    have := mem_Icc.1 (hS hz)
    simp only [mem_union, mem_inter, mem_Icc, mem_Ioo]
    by_cases h1 : z ≤ x
    · exact Or.inl (Or.inl ⟨hz, this.1, h1⟩)
    · by_cases h2 : c ≤ z
      · exact Or.inl (Or.inr ⟨hz, h2, this.2⟩)
      · exact Or.inr ⟨by omega, by omega⟩
  calc #S ≤ #((S ∩ Icc 0 x) ∪ (S ∩ Icc c n) ∪ Ioo x c) := card_le_card hsub
    _ ≤ #((S ∩ Icc 0 x) ∪ (S ∩ Icc c n)) + #(Ioo x c) := card_union_le _ _
    _ ≤ #(S ∩ Icc 0 x) + #(S ∩ Icc c n) + #(Ioo x c) :=
        Nat.add_le_add_right (card_union_le _ _) _

theorem Normal.m_nonneg (h : Normal A B ℓ m) : 0 ≤ m := (mem_Icc.1 (h.subB h.topB)).1

theorem not_mem_leftHoles_of_mem (h : Normal A B ℓ m) {z : ℤ} (hz : z ∈ A) :
    z ∉ leftHoles A B m := by
  intro hz'
  exact (mem_filter.1 hz').2 (by simpa using add_mem_add hz h.zeroB)

theorem not_mem_rightHoles_of_mem (h : Normal A B ℓ m) (hlm : ℓ = m) {z : ℤ} (hz : z ∈ A) :
    z ∉ rightHoles A B ℓ m := by
  intro hz'
  refine (mem_filter.1 hz').2 ?_
  rw [hlm]
  exact add_mem_add hz h.topB

/-- Left and right holes are disjoint sets of holes of `B`, and together they account for all holes
of `A + B` in `[0, ℓ + m]`. -/
theorem card_holes (h : Normal A B ℓ m) (hd : ℓ + 1 - #A ≤ (#B : ℤ) - 2) :
    Disjoint (leftHoles A B m) (rightHoles A B ℓ m) ∧
    leftHoles A B m ∪ rightHoles A B ℓ m ⊆ Icc 0 m \ B ∧
    (#(leftHoles A B m) : ℤ) + #(rightHoles A B ℓ m) = ℓ + m + 1 - #(A + B) := by
  have hm := h.m_nonneg
  have hle := h.le
  refine ⟨?_, ?_, ?_⟩
  · -- a common element would contradict `mem_or_add_top_mem`
    rw [disjoint_left]
    intro x hx hx'
    simp only [leftHoles, rightHoles, mem_filter, mem_Icc, mem_Ico] at hx hx'
    rcases mem_or_add_top_mem h hd hx'.1.1 hx'.1.2 with h1 | h1
    · exact hx.2 h1
    · exact hx'.2 h1
  · intro z hz
    simp only [leftHoles, rightHoles, mem_union, mem_filter, mem_Icc, mem_Ico] at hz
    simp only [mem_sdiff, mem_Icc]
    rcases hz with ⟨⟨h0, h1⟩, hz⟩ | ⟨⟨h0, h1⟩, hz⟩
    · exact ⟨⟨h0, h1.le⟩, fun hb => hz (by simpa using add_mem_add h.zeroA hb)⟩
    · exact ⟨⟨by omega, h1⟩, fun hb => hz (by simpa [add_comm] using add_mem_add h.topA hb)⟩
  · have hsub : A + B ⊆ Icc 0 (ℓ + m) := by
      intro z hz
      obtain ⟨a, ha, b, hb, rfl⟩ := mem_add.1 hz
      have := mem_Icc.1 (h.subA ha)
      have := mem_Icc.1 (h.subB hb)
      exact mem_Icc.2 ⟨by omega, by omega⟩
    have hmid : Icc m ℓ ⊆ A + B := Icc_subset_add h (by omega)
    have heq : Icc 0 (ℓ + m) \ (A + B) =
        leftHoles A B m ∪ (rightHoles A B ℓ m).image (· + ℓ) := by
      ext z
      simp only [leftHoles, rightHoles, mem_sdiff, mem_union, mem_filter, mem_Icc, mem_Ico,
        mem_image]
      constructor
      · rintro ⟨⟨h0, h1⟩, hz⟩
        by_cases hzm : z < m
        · exact Or.inl ⟨⟨h0, hzm⟩, hz⟩
        · have hzl : ℓ < z := by
            by_contra hc
            exact hz (hmid (mem_Icc.2 ⟨by omega, by omega⟩))
          refine Or.inr ⟨z - ℓ, ⟨⟨by omega, by omega⟩, ?_⟩, by ring⟩
          simpa using hz
      · rintro (⟨⟨h0, h1⟩, hz⟩ | ⟨y, ⟨⟨h0, h1⟩, hy⟩, rfl⟩)
        · exact ⟨⟨h0, by omega⟩, hz⟩
        · exact ⟨⟨by omega, by omega⟩, hy⟩
    have hdisj : Disjoint (leftHoles A B m) ((rightHoles A B ℓ m).image (· + ℓ)) := by
      rw [disjoint_left]
      intro z hz hz'
      simp only [leftHoles, rightHoles, mem_filter, mem_Icc, mem_Ico, mem_image] at hz hz'
      obtain ⟨y, ⟨⟨h0, h1⟩, -⟩, rfl⟩ := hz'
      omega
    have hc1 := card_sdiff_add_card_eq_card hsub
    rw [heq, card_union_of_disjoint hdisj,
      card_image_of_injective _ (add_left_injective ℓ), Int.card_Icc] at hc1
    omega

/-- **No crossing.**  Assume `A` has at most `|B| - 2` holes, `|A + B| ≤ |A| + 2|B| - 3`, and
`|A + B| ≤ |A| + 2|B| - 4` if `A ⊆ B`.  Then every left hole is smaller than every right hole. -/
theorem left_lt_right (h : Normal A B ℓ m) (hd : ℓ + 1 - #A ≤ (#B : ℤ) - 2)
    (hs : (#(A + B) : ℤ) ≤ #A + 2 * #B - 3)
    (hs' : A ⊆ B → (#(A + B) : ℤ) ≤ #A + 2 * #B - 4)
    {x y : ℤ} (hx : x ∈ leftHoles A B m) (hy : y ∈ rightHoles A B ℓ m) : x < y := by
  by_contra hcon
  -- choose a crossing pair `y ≤ x` with `x - y` minimal
  set L := leftHoles A B m with hL
  set R := rightHoles A B ℓ m with hR
  have hne : ((L ×ˢ R).filter (fun p : ℤ × ℤ => p.2 ≤ p.1)).Nonempty :=
    ⟨(x, y), mem_filter.2 ⟨mem_product.2 ⟨hx, hy⟩, not_lt.1 hcon⟩⟩
  obtain ⟨⟨x, y⟩, hp, hmin⟩ := exists_min_image _ (fun p : ℤ × ℤ => p.1 - p.2) hne
  simp only [mem_filter, mem_product] at hp
  obtain ⟨⟨hx, hy⟩, hyx⟩ := hp
  obtain ⟨hdisj, hsubLR, hcard⟩ := card_holes h hd
  rw [← hL, ← hR] at hdisj hsubLR hcard
  have hm := h.m_nonneg
  have hle := h.le
  have hx' := hx
  have hy' := hy
  simp only [hL, hR, leftHoles, rightHoles, mem_filter, mem_Icc, mem_Ico] at hx' hy'
  obtain ⟨⟨hx0, hxm⟩, hxS⟩ := hx'
  obtain ⟨⟨hy1, hym⟩, hyS⟩ := hy'
  -- nothing of `L ∪ R` lies strictly between `y` and `x`
  have hgapL : ∀ z, y < z → z < x → z ∉ L := by
    intro z h1 h2 hz
    have := hmin (z, y) (mem_filter.2 ⟨mem_product.2 ⟨hz, hy⟩, h1.le⟩)
    simp only at this
    omega
  have hgapR : ∀ z, y < z → z < x → z ∉ R := by
    intro z h1 h2 hz
    have := hmin (x, z) (mem_filter.2 ⟨mem_product.2 ⟨hx, hz⟩, h2.le⟩)
    simp only at this
    omega
  -- the holes of `B` that are neither left nor right holes
  set W := (Icc 0 m \ B) \ (L ∪ R) with hW
  have hWcard : (#W : ℤ) = #(A + B) - #B - ℓ := by
    have h1 := card_sdiff_add_card_eq_card hsubLR
    have h2 := card_sdiff_add_card_eq_card h.subB
    rw [card_union_of_disjoint hdisj] at h1
    rw [Int.card_Icc] at h2
    rw [← hW] at h1
    omega
  set W' := W.filter (fun z => z ∈ Ioo y x) with hW'
  have hW'le : #W' ≤ #W := card_le_card (filter_subset _ _)
  -- holes of `B` in `[y, x]`
  have hBholes : Icc y x ⊆ insert x (insert y W') ∪ (B ∩ Icc y x) := by
    intro z hz
    have hz' := mem_Icc.1 hz
    simp only [mem_union, mem_insert, mem_inter]
    by_cases hzB : z ∈ B
    · exact Or.inr ⟨hzB, hz⟩
    · left
      by_cases h1 : z = x
      · exact Or.inl h1
      by_cases h2 : z = y
      · exact Or.inr (Or.inl h2)
      have hyz : y < z := lt_of_le_of_ne hz'.1 (Ne.symm h2)
      have hzx : z < x := lt_of_le_of_ne hz'.2 h1
      refine Or.inr (Or.inr (mem_filter.2 ⟨?_, mem_Ioo.2 ⟨hyz, hzx⟩⟩))
      rw [hW, mem_sdiff, mem_sdiff, mem_Icc, mem_union]
      exact ⟨⟨⟨by omega, by omega⟩, hzB⟩, fun hc => hc.elim (hgapL z hyz hzx) (hgapR z hyz hzx)⟩
  have hBcount : x - y + 1 ≤ (#W' : ℤ) + 2 + #(B ∩ Icc y x) := by
    have h1 := card_le_card hBholes
    have h2 := card_union_le (insert x (insert y W')) (B ∩ Icc y x)
    have h3 := card_insert_le x (insert y W')
    have h4 := card_insert_le y W'
    rw [Int.card_Icc] at h1
    omega
  -- the two pigeonhole counts
  have hH3 := left_count h hx0 hxm.le hxS
  have hH4 := right_count h (by omega : (0 : ℤ) ≤ y) hym hyS
  have hBsplit := card_split_eq h.subB hyx
  by_cases hcase : x < y + ℓ - m
  · have hA := card_split_le h.subA (y + ℓ - m) x
    rw [Int.card_Ioo] at hA
    omega
  · have hA := card_split_eq h.subA (not_lt.1 hcase)
    have hlm : ℓ = m := by omega
    have hsum : (#(A + B) : ℤ) = #A + 2 * #B - 3 := by omega
    have hA0 : #(A ∩ Icc (y + ℓ - m) x) = 0 := by omega
    have hWW : #W ≤ #W' := by omega
    have hWeq : W' = W := eq_of_subset_of_card_le (filter_subset _ _) hWW
    have hnot : ¬ A ⊆ B := fun hAB => by have := hs' hAB; omega
    obtain ⟨z, hzA, hzB⟩ := not_subset.1 hnot
    have hzI := mem_Icc.1 (h.subA hzA)
    have hzW : z ∈ W := by
      rw [hW, mem_sdiff, mem_sdiff, mem_Icc, mem_union]
      exact ⟨⟨⟨hzI.1, by omega⟩, hzB⟩, fun hc =>
        hc.elim (not_mem_leftHoles_of_mem h hzA) (not_mem_rightHoles_of_mem h hlm hzA)⟩
    rw [← hWeq] at hzW
    have hz2 := mem_Ioo.1 (mem_filter.1 hzW).2
    have : z ∈ A ∩ Icc (y + ℓ - m) x := mem_inter.2 ⟨hzA, mem_Icc.2 ⟨by omega, by omega⟩⟩
    exact absurd this (by rw [card_eq_zero.1 hA0]; exact notMem_empty z)

end LowDensityLib.Int

#print axioms LowDensityLib.Int.card_holes
#print axioms LowDensityLib.Int.left_lt_right
