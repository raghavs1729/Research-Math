/-
Integer 3k-4 theorem: elementary hole counting (after Bardaji–Grynkiewicz, Propositions 2.1–2.4).

For a normalised pair, an integer `x ∉ A + B` forces many holes of `A` and `B` (pigeonhole).  If
`A` has at most `|B| - 2` holes in `[0, ℓ]`, the holes of `A + B` inject into the holes of `A`,
whence `|A + B| ≥ |A| + m`.
-/
import LowDensity.Int.Defs

open Finset
open scoped Pointwise

namespace LowDensityLib.Int

variable {A B : Finset ℤ} {ℓ m : ℤ}

/-- A set covered by `S ∪ T ∪ U` has at most `|A ∩ S| + |A ∩ T| + |U|` elements. -/
private theorem card_le_of_subset_union (A S T U : Finset ℤ) (h : A ⊆ S ∪ T ∪ U) :
    (#A : ℤ) ≤ #(A ∩ S) + #(A ∩ T) + #U := by
  have h1 : A ⊆ (A ∩ S) ∪ (A ∩ T) ∪ U := by
    intro a ha
    have := h ha
    simp only [mem_union, mem_inter] at this ⊢
    tauto
  have h2 := card_le_card h1
  have h3 := card_union_le ((A ∩ S) ∪ (A ∩ T)) U
  have h4 := card_union_le (A ∩ S) (A ∩ T)
  omega

/-- Pigeonhole: if `A ∩ [p, q]` and `B ∩ [x - q, x - p]` together have more than `q - p + 1`
elements then `x ∈ A + B`.  Proof: `A ∩ [p,q]` and `{x - b : b ∈ B ∩ [x-q, x-p]}` are subsets of
`[p, q]` whose sizes add up to more than `|[p, q]|`, so they meet. -/
theorem mem_add_of_card_lt (A B : Finset ℤ) (p q x : ℤ) (hpq : p ≤ q)
    (hcard : q - p + 1 < (#(A ∩ Icc p q) : ℤ) + #(B ∩ Icc (x - q) (x - p))) :
    x ∈ A + B := by
  set S := A ∩ Icc p q with hS
  set T := (B ∩ Icc (x - q) (x - p)).image (fun b => x - b) with hT
  have hTcard : #T = #(B ∩ Icc (x - q) (x - p)) :=
    card_image_of_injective _ (fun a b hab => by simpa using hab)
  by_contra hx
  have hdisj : Disjoint S T := by
    rw [Finset.disjoint_left]
    intro a haS haT
    simp only [hS, hT, mem_inter, mem_image] at haS haT
    obtain ⟨b, ⟨hb, -⟩, rfl⟩ := haT
    exact hx (by simpa using add_mem_add haS.1 hb)
  have hsub : S ∪ T ⊆ Icc p q := by
    intro a ha
    simp only [hS, hT, mem_union, mem_inter, mem_image, mem_Icc] at ha ⊢
    rcases ha with ⟨-, h⟩ | ⟨b, ⟨-, hb⟩, rfl⟩
    · exact h
    · omega
  have h1 := card_le_card hsub
  rw [card_union_of_disjoint hdisj, Int.card_Icc, hTcard] at h1
  omega

/-- If `A` has fewer than `|B|` holes, the middle interval `[m, ℓ]` is in `A + B`. -/
theorem Icc_subset_add (h : Normal A B ℓ m) (hd : ℓ + 1 - #A ≤ (#B : ℤ) - 1) :
    Icc m ℓ ⊆ A + B := by
  intro x hx
  rw [mem_Icc] at hx
  have hm : 0 ≤ m := (mem_Icc.1 (h.subB h.topB)).1
  apply mem_add_of_card_lt A B (x - m) x x (by omega)
  have e1 : Icc (x - x) (x - (x - m)) = Icc 0 m := by congr 1 <;> omega
  rw [e1, inter_eq_left.2 h.subB]
  have hcov : A ⊆ Icc (x - m) x ∪ ∅ ∪ (Icc 0 ℓ \ Icc (x - m) x) := by
    intro a ha
    have := h.subA ha
    simp only [mem_union, mem_sdiff, mem_Icc, notMem_empty] at this ⊢
    omega
  have h1 := card_le_of_subset_union A _ _ _ hcov
  have hsub : Icc (x - m) x ⊆ Icc 0 ℓ := Icc_subset_Icc (by omega) (by omega)
  rw [card_sdiff_of_subset hsub, Int.card_Icc, Int.card_Icc] at h1
  simp only [inter_empty, card_empty] at h1
  omega

/-- A missing `x ∈ [0, m]`: `|A ∩ [0,x]| + |B ∩ [0,x]| ≤ x + 1`. -/
theorem left_count (h : Normal A B ℓ m) {x : ℤ} (hx0 : 0 ≤ x) (hxm : x ≤ m) (hx : x ∉ A + B) :
    (#(A ∩ Icc 0 x) : ℤ) + #(B ∩ Icc 0 x) ≤ x + 1 := by
  by_contra hc
  apply hx
  apply mem_add_of_card_lt A B 0 x x hx0
  have e1 : Icc (x - x) (x - 0) = Icc 0 x := by congr 1 <;> omega
  rw [e1]
  omega

/-- A missing `y + ℓ` with `y ∈ [0, m]`: `|A ∩ [y+ℓ-m, ℓ]| + |B ∩ [y, m]| ≤ m - y + 1`. -/
theorem right_count (h : Normal A B ℓ m) {y : ℤ} (hy0 : 0 ≤ y) (hym : y ≤ m)
    (hy : y + ℓ ∉ A + B) :
    (#(A ∩ Icc (y + ℓ - m) ℓ) : ℤ) + #(B ∩ Icc y m) ≤ m - y + 1 := by
  by_contra hc
  apply hy
  apply mem_add_of_card_lt A B (y + ℓ - m) ℓ (y + ℓ) (by omega)
  have e1 : Icc (y + ℓ - ℓ) (y + ℓ - (y + ℓ - m)) = Icc y m := by congr 1 <;> omega
  rw [e1]
  omega

/-- If `A` has at most `|B| - 2` holes then, for `x ∈ [1, m]`, not both `x` and `x + ℓ` are missing
from `A + B`. -/
theorem mem_or_add_top_mem (h : Normal A B ℓ m) (hd : ℓ + 1 - #A ≤ (#B : ℤ) - 2) {x : ℤ}
    (hx1 : 1 ≤ x) (hxm : x ≤ m) : x ∈ A + B ∨ x + ℓ ∈ A + B := by
  by_contra hc
  push Not at hc
  have hle := h.le
  have h3 := left_count h (by omega) hxm hc.1
  have h4 := right_count h (by omega) hxm hc.2
  have hA : A ⊆ Icc 0 x ∪ Icc (x + ℓ - m) ℓ ∪ Ioo x (x + ℓ - m) := by
    intro a ha
    have := h.subA ha
    simp only [mem_union, mem_Icc, mem_Ioo] at this ⊢
    omega
  have hB : B ⊆ Icc 0 x ∪ Icc x m ∪ ∅ := by
    intro b hb
    have := h.subB hb
    simp only [mem_union, mem_Icc, notMem_empty] at this ⊢
    omega
  have h1 := card_le_of_subset_union A _ _ _ hA
  have h2 := card_le_of_subset_union B _ _ _ hB
  rw [Int.card_Ioo] at h1
  simp only [card_empty] at h2
  omega

/-- If `A` has at most `|B| - 2` holes then, for `x ∈ [0, ℓ]`, not both `x` and `x + m` are missing
from `A + B`. -/
theorem mem_or_add_top_mem' (h : Normal A B ℓ m) (hd : ℓ + 1 - #A ≤ (#B : ℤ) - 2) {x : ℤ}
    (hx0 : 0 ≤ x) (hxl : x ≤ ℓ) : x ∈ A + B ∨ x + m ∈ A + B := by
  by_contra hc
  push Not at hc
  have hm : 0 ≤ m := (mem_Icc.1 (h.subB h.topB)).1
  have hle := h.le
  have hmid := Icc_subset_add h (by omega : ℓ + 1 - #A ≤ (#B : ℤ) - 1)
  have hxm : x < m := by
    by_contra hge
    exact hc.1 (hmid (mem_Icc.2 ⟨by omega, hxl⟩))
  have hxm' : ℓ < x + m := by
    by_contra hge
    exact hc.2 (hmid (mem_Icc.2 ⟨by omega, by omega⟩))
  have h3 := left_count h hx0 hxm.le hc.1
  have h4 := right_count h (y := x + m - ℓ) (by omega) (by omega)
    (by rw [show x + m - ℓ + ℓ = x + m by ring]; exact hc.2)
  have e1 : x + m - ℓ + ℓ - m = x := by ring
  rw [e1] at h4
  have hA : A ⊆ Icc 0 x ∪ Icc x ℓ ∪ ∅ := by
    intro a ha
    have := h.subA ha
    simp only [mem_union, mem_Icc, notMem_empty] at this ⊢
    omega
  have hB : B ⊆ Icc 0 x ∪ Icc (x + m - ℓ) m ∪ ∅ := by
    intro b hb
    have := h.subB hb
    simp only [mem_union, mem_Icc, notMem_empty] at this ⊢
    omega
  have h1 := card_le_of_subset_union A _ _ _ hA
  have h2 := card_le_of_subset_union B _ _ _ hB
  simp only [card_empty] at h1 h2
  omega

/-- **The shorter set.**  If `A` has at most `|B| - 2` holes then `|A + B| ≥ |A| + m`.
Proof: `z ↦ z` (for `z < m`), `z ↦ z - m` (for `z > ℓ`) injects `[0, ℓ+m] \ (A + B)` into
`[0, ℓ] \ A`, by `Icc_subset_add` and `mem_or_add_top_mem'`. -/
theorem card_add_ge_card_add_top (h : Normal A B ℓ m) (hd : ℓ + 1 - #A ≤ (#B : ℤ) - 2) :
    (#A : ℤ) + m ≤ #(A + B) := by
  have hm : 0 ≤ m := (mem_Icc.1 (h.subB h.topB)).1
  have hle := h.le
  have hmid := Icc_subset_add h (by omega : ℓ + 1 - #A ≤ (#B : ℤ) - 1)
  have hsum : A + B ⊆ Icc 0 (ℓ + m) := by
    intro z hz
    obtain ⟨a, ha, b, hb, rfl⟩ := mem_add.1 hz
    have := mem_Icc.1 (h.subA ha)
    have := mem_Icc.1 (h.subB hb)
    exact mem_Icc.2 ⟨by omega, by omega⟩
  -- every hole of `A + B` is outside the middle interval
  have hout : ∀ z ∈ Icc 0 (ℓ + m) \ (A + B), 0 ≤ z ∧ z ≤ ℓ + m ∧ z ∉ A + B ∧ (z < m ∨ ℓ < z) := by
    intro z hz
    rw [mem_sdiff, mem_Icc] at hz
    refine ⟨hz.1.1, hz.1.2, hz.2, ?_⟩
    by_contra hc
    exact hz.2 (hmid (mem_Icc.2 ⟨by omega, by omega⟩))
  have hcard : #(Icc 0 (ℓ + m) \ (A + B)) ≤ #(Icc 0 ℓ \ A) := by
    apply card_le_card_of_injOn (fun z => if z < m then z else z - m)
    · intro z hz
      obtain ⟨hz0, hz1, hzn, hz2⟩ := hout z hz
      simp only [mem_coe, mem_sdiff, mem_Icc]
      split_ifs with hlt
      · refine ⟨⟨hz0, by omega⟩, fun ha => hzn ?_⟩
        simpa using add_mem_add ha h.zeroB
      · refine ⟨⟨by omega, by omega⟩, fun ha => hzn ?_⟩
        simpa using add_mem_add ha h.topB
    · intro z hz z' hz' heq
      obtain ⟨hz0, hz1, hzn, hz2⟩ := hout z hz
      obtain ⟨hz0', hz1', hzn', hz2'⟩ := hout z' hz'
      simp only at heq
      split_ifs at heq with hlt hlt' hlt'
      · exact heq
      · exfalso
        rcases mem_or_add_top_mem' h hd (x := z) hz0 (by omega) with h1 | h1
        · exact hzn h1
        · exact hzn' (by rwa [show z' = z + m by omega])
      · exfalso
        rcases mem_or_add_top_mem' h hd (x := z') hz0' (by omega) with h1 | h1
        · exact hzn' h1
        · exact hzn (by rwa [show z = z' + m by omega])
      · omega
  rw [card_sdiff_of_subset hsum, card_sdiff_of_subset h.subA, Int.card_Icc, Int.card_Icc] at hcard
  have := card_le_card hsum
  have := card_le_card h.subA
  rw [Int.card_Icc] at *
  omega

end LowDensityLib.Int

#print axioms LowDensityLib.Int.mem_add_of_card_lt
#print axioms LowDensityLib.Int.Icc_subset_add
#print axioms LowDensityLib.Int.left_count
#print axioms LowDensityLib.Int.right_count
#print axioms LowDensityLib.Int.mem_or_add_top_mem
#print axioms LowDensityLib.Int.mem_or_add_top_mem'
#print axioms LowDensityLib.Int.card_add_ge_card_add_top
