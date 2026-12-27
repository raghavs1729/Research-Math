import P.Bridge.Finite.RigAP

/-!
# RIGID: the maximizing graph, tools and few columns

A column set `P = {(i, k) : 0 ≤ k < n i} ⊆ ℤ²` (occupied columns `I`) with `|2P| ≤ 3|P| − 3`. A pair
`(i, j)` is *maximizing* (`MaxPair`) if `n i + n j ≥ n l + n l'` whenever `l + l' = i + j`
(w4.tex l.425–434). `Hub I n`: some `c ∈ I` is joined to every column by a path of length at most
two of maximizing pairs, and every column with `n i ≥ 2` carries a loop. This replaces the
triangulation argument of the source (l.436–447) by direct counting: here two and three columns
(`hub_two`, `hub_three`); four or more columns in `RigCols2`.
-/

open Finset
open scoped Pointwise

namespace BridgePlan.Finite

set_option linter.unusedSectionVars false

/-- A maximizing pair of columns. -/
def MaxPair (I : Finset ℤ) (n : ℤ → ℕ) (i j : ℤ) : Prop :=
  ∀ l ∈ I, ∀ l' ∈ I, l + l' = i + j → n l + n l' ≤ n i + n j

/-- The conclusion of the maximizing-graph step. -/
def Hub (I : Finset ℤ) (n : ℤ → ℕ) : Prop :=
  ∃ c ∈ I, (∀ i ∈ I, 2 ≤ n i → MaxPair I n i i) ∧
    ∀ i ∈ I, i = c ∨ MaxPair I n i c ∨ ∃ j ∈ I, MaxPair I n i j ∧ MaxPair I n j c

theorem MaxPair.symm {I : Finset ℤ} {n : ℤ → ℕ} {i j : ℤ} (h : MaxPair I n i j) :
    MaxPair I n j i := by
  intro l hl l' hl' he
  have := h l hl l' hl' (by rw [he, add_comm])
  omega

/-- A point of a column of `P + P`. -/
theorem colP_mem {n : ℤ → ℕ} {P : Finset (ℤ × ℤ)} (hP : ∀ z, z ∈ P ↔ 0 ≤ z.2 ∧ z.2 < n z.1)
    {i j k : ℤ} (h0 : 0 ≤ k) (hk : k + 2 ≤ n i + n j) (hi : 1 ≤ n i) (hj : 1 ≤ n j) :
    (i + j, k) ∈ P + P := by
  refine mem_add.2 ⟨(i, min k (n i - 1)), (hP _).2 ⟨?_, ?_⟩, (j, k - min k (n i - 1)),
    (hP _).2 ⟨?_, ?_⟩, by simp⟩ <;> simp only <;> omega

/-- Disjoint columns of `P + P` given by pairs with distinct sums. -/
theorem sum_pairs_le {n : ℤ → ℕ} {P : Finset (ℤ × ℤ)} (hP : ∀ z, z ∈ P ↔ 0 ≤ z.2 ∧ z.2 < n z.1)
    {m : ℕ} (q : Fin m → ℤ × ℤ) (hq : ∀ x, 1 ≤ n (q x).1 ∧ 1 ≤ n (q x).2)
    (hinj : ∀ x y, (q x).1 + (q x).2 = (q y).1 + (q y).2 → x = y) :
    ∑ x, (n (q x).1 + n (q x).2 - 1) ≤ (P + P).card := by
  have hsub : (univ : Finset (Fin m)).biUnion (fun x => (range (n (q x).1 + n (q x).2 - 1)).image
      (fun k : ℕ => ((q x).1 + (q x).2, (k : ℤ)))) ⊆ P + P := by
    intro z hz
    obtain ⟨x, -, hz⟩ := mem_biUnion.1 hz
    obtain ⟨k, hk, rfl⟩ := mem_image.1 hz
    rw [mem_range] at hk
    have := hq x
    exact colP_mem hP (by positivity) (by omega) this.1 this.2
  have := card_le_card hsub
  rw [card_biUnion] at this
  · refine le_trans (le_of_eq ?_) this
    refine sum_congr rfl (fun x _ => ?_)
    rw [card_image_of_injective _ (fun a b h => by simpa using h), card_range]
  · intro x _ y _ hne
    rw [Function.onFun, disjoint_left]
    intro z hz hz'
    obtain ⟨k, -, rfl⟩ := mem_image.1 hz
    obtain ⟨k', -, he⟩ := mem_image.1 hz'
    exact hne (hinj y x (congrArg Prod.fst he)).symm

theorem card_colP {I : Finset ℤ} {n : ℤ → ℕ} {P : Finset (ℤ × ℤ)}
    (hP : ∀ z, z ∈ P ↔ 0 ≤ z.2 ∧ z.2 < n z.1) (hI0 : ∀ i ∉ I, n i = 0) :
    P.card = ∑ i ∈ I, n i := by
  have hPe : P = I.biUnion (fun i => (range (n i)).image (fun k : ℕ => (i, (k : ℤ)))) := by
    ext ⟨i, k⟩
    rw [hP, mem_biUnion]
    simp only [mem_image, mem_range, Prod.mk.injEq]
    constructor
    · rintro ⟨h0, hk⟩
      have hi : i ∈ I := by by_contra h; rw [hI0 i h] at hk; omega
      exact ⟨i, hi, k.toNat, by omega, rfl, by omega⟩
    · rintro ⟨i', -, k', hk', rfl, rfl⟩
      exact ⟨by positivity, by exact_mod_cast hk'⟩
  rw [hPe, card_biUnion]
  · exact sum_congr rfl (fun i _ => by
      rw [card_image_of_injective _ (fun a b h => by simpa using h), card_range])
  · intro x _ y _ hne
    rw [Function.onFun, disjoint_left]
    intro z hz hz'
    obtain ⟨k, -, rfl⟩ := mem_image.1 hz
    obtain ⟨k', -, he⟩ := mem_image.1 hz'
    exact hne (congrArg Prod.fst he).symm

/-- Two columns. -/
theorem hub_two {n : ℤ → ℕ} {i1 i2 : ℤ} (h12 : i1 < i2) : Hub {i1, i2} n := by
  have mem2 : ∀ l ∈ ({i1, i2} : Finset ℤ), l = i1 ∨ l = i2 := by
    intro l hl; simpa using hl
  refine ⟨i1, by simp, ?_, ?_⟩
  · intro i hi _ l hl l' hl' he
    rcases mem2 i hi with rfl | rfl <;> rcases mem2 l hl with rfl | rfl <;>
      rcases mem2 l' hl' with rfl | rfl <;> omega
  · intro i hi
    right; left
    intro l hl l' hl' he
    rcases mem2 i hi with rfl | rfl <;> rcases mem2 l hl with rfl | rfl <;>
      rcases mem2 l' hl' with rfl | rfl <;> omega

/-- Three columns. -/
theorem hub_three {I : Finset ℤ} {n : ℤ → ℕ} {P : Finset (ℤ × ℤ)}
    (hP : ∀ z, z ∈ P ↔ 0 ≤ z.2 ∧ z.2 < n z.1) (hI0 : ∀ i ∉ I, n i = 0)
    (hI1 : ∀ i ∈ I, 1 ≤ n i) (htall : ∃ i ∈ I, 2 ≤ n i)
    (hcard : (P + P).card + 3 ≤ 3 * P.card) {i1 i2 i3 : ℤ} (h12 : i1 < i2) (h23 : i2 < i3)
    (hI : I = {i1, i2, i3}) : Hub I n := by
  have mem3 : ∀ l ∈ I, l = i1 ∨ l = i2 ∨ l = i3 := by
    intro l hl; rw [hI] at hl; simpa using hl
  have m1 : i1 ∈ I := by rw [hI]; simp
  have m2 : i2 ∈ I := by rw [hI]; simp
  have m3 : i3 ∈ I := by rw [hI]; simp
  have n1 := hI1 i1 m1
  have n2 := hI1 i2 m2
  have n3 := hI1 i3 m3
  have hPc : P.card = n i1 + n i2 + n i3 := by
    rw [card_colP hP hI0, hI, sum_insert (by simp; omega), sum_insert (by simp; omega),
      sum_singleton]; ring
  have ha : 4 ≤ n i1 + n i2 + n i3 := by
    obtain ⟨i, hi, h2⟩ := htall
    rcases mem3 i hi with rfl | rfl | rfl <;> omega
  -- the columns force an arithmetic progression
  have hap : i1 + i3 = 2 * i2 := by
    by_contra hne
    let q : Fin 6 → ℤ × ℤ := ![(i1, i1), (i1, i2), (i2, i2), (i1, i3), (i2, i3), (i3, i3)]
    have := sum_pairs_le hP q (by intro x; fin_cases x <;> simp [q] <;> omega)
      (by intro x y h; fin_cases x <;> fin_cases y <;> simp [q] at h ⊢ <;> omega)
    simp [Fin.sum_univ_succ, q] at this
    omega
  have hb1 : n i1 + n i3 ≤ n i2 + 2 := by
    let q : Fin 5 → ℤ × ℤ := ![(i1, i1), (i1, i2), (i1, i3), (i2, i3), (i3, i3)]
    have := sum_pairs_le hP q (by intro x; fin_cases x <;> simp [q] <;> omega)
      (by intro x y h; fin_cases x <;> fin_cases y <;> simp [q] at h ⊢ <;> omega)
    simp [Fin.sum_univ_succ, q] at this
    omega
  have hb2 : n i2 ≤ 2 := by
    let q : Fin 5 → ℤ × ℤ := ![(i1, i1), (i1, i2), (i2, i2), (i2, i3), (i3, i3)]
    have := sum_pairs_le hP q (by intro x; fin_cases x <;> simp [q] <;> omega)
      (by intro x y h; fin_cases x <;> fin_cases y <;> simp [q] at h ⊢ <;> omega)
    simp [Fin.sum_univ_succ, q] at this
    omega
  refine ⟨i2, m2, ?_, ?_⟩
  · intro i hi hi2 l hl l' hl' he
    rcases mem3 i hi with e1 | e1 | e1 <;> rcases mem3 l hl with e2 | e2 | e2 <;>
      rcases mem3 l' hl' with e3 | e3 | e3 <;> rw [e1] at hi2 he ⊢ <;> rw [e2] at he ⊢ <;>
      rw [e3] at he ⊢ <;> omega
  · intro i hi
    rcases eq_or_ne i i2 with h | h
    · exact Or.inl h
    right; left
    intro l hl l' hl' he
    rcases mem3 i hi with rfl | rfl | rfl <;> rcases mem3 l hl with rfl | rfl | rfl <;>
      rcases mem3 l' hl' with rfl | rfl | rfl <;> omega

end BridgePlan.Finite
