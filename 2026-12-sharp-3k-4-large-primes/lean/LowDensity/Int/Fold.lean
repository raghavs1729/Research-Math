/-
Integer 3k-4 theorem: folding a set of integers in `[0, 2n]` modulo `n`.

For `C ⊆ [0, 2n]`, every residue class modulo `n` has at most two representatives in `[0, 2n)`.
`dbl n C` is the set of residues both of whose representatives lie in `C`; then
`|C| ≥ |C mod n| + |dbl n C| + [2n ∈ C]`.
-/
import LowDensity.Int.Defs

open Finset
open scoped Pointwise

namespace LowDensityLib.Int

/-- Reduction modulo `n` of a finite set of integers. -/
def red (n : ℕ) (X : Finset ℤ) : Finset (ZMod n) := X.image (fun x : ℤ => (x : ZMod n))

/-- Residues `g` such that both the representative of `g` in `[0, n)` and the one in `[n, 2n)`
belong to `C`. -/
def dbl (n : ℕ) (C : Finset ℤ) : Finset (ZMod n) :=
  red n (C.filter (fun x => x < n)) ∩ red n (C.filter (fun x => (n : ℤ) ≤ x ∧ x < 2 * n))

variable {n : ℕ} [NeZero n]

theorem red_add (X Y : Finset ℤ) : red n (X + Y) = red n X + red n Y := by
  unfold red
  exact Finset.image_add (Int.castRingHom (ZMod n))

theorem red_mono {X Y : Finset ℤ} (h : X ⊆ Y) : red n X ⊆ red n Y := image_subset_image h

theorem red_union (X Y : Finset ℤ) : red n (X ∪ Y) = red n X ∪ red n Y := image_union _ _

/-- Reduction is injective on any window of `n` consecutive integers. -/
theorem card_red_of_subset_Ico {X : Finset ℤ} {c : ℤ} (hX : X ⊆ Ico c (c + n)) :
    #(red n X) = #X := by
  apply card_image_of_injOn
  intro x hx y hy hxy
  have hx' := mem_Ico.1 (hX hx)
  have hy' := mem_Ico.1 (hX hy)
  have hd : (n : ℤ) ∣ y - x := (ZMod.intCast_eq_intCast_iff_dvd_sub x y n).1 hxy
  have h0 : y - x = 0 := Int.eq_zero_of_abs_lt_dvd hd (by rw [abs_lt]; constructor <;> linarith)
  linarith

theorem mem_dbl_of_mem {C : Finset ℤ} {x : ℤ} (h0 : 0 ≤ x) (hn : x < n) (hx : x ∈ C)
    (hxn : x + n ∈ C) : ((x : ℤ) : ZMod n) ∈ dbl n C := by
  unfold dbl red
  rw [mem_inter]
  constructor
  · exact mem_image_of_mem _ (mem_filter.2 ⟨hx, hn⟩)
  · refine mem_image.2 ⟨x + n, mem_filter.2 ⟨hxn, by linarith, by linarith⟩, by simp⟩

/-- Counting a subset of `[0, 2n)` through its two halves: the two halves reduce injectively, so
`|X| = |red X₀ ∪ red X₁| + |red X₀ ∩ red X₁|`. -/
theorem card_eq_union_add_inter {X : Finset ℤ} (hX : X ⊆ Ico 0 (2 * n)) :
    #X = #(red n (X.filter (fun x : ℤ => x < n)) ∪
        red n (X.filter (fun x : ℤ => (n : ℤ) ≤ x ∧ x < 2 * n))) +
      #(red n (X.filter (fun x : ℤ => x < n)) ∩
        red n (X.filter (fun x : ℤ => (n : ℤ) ≤ x ∧ x < 2 * n))) := by
  have h0 : #(red n (X.filter (fun x : ℤ => x < n))) = #(X.filter (fun x : ℤ => x < n)) := by
    apply card_red_of_subset_Ico (c := 0)
    intro x hx
    have := mem_Ico.1 (hX (mem_filter.1 hx).1)
    exact mem_Ico.2 ⟨this.1, by simpa using (mem_filter.1 hx).2⟩
  have h1 : #(red n (X.filter (fun x : ℤ => (n : ℤ) ≤ x ∧ x < 2 * n))) =
      #(X.filter (fun x : ℤ => (n : ℤ) ≤ x ∧ x < 2 * n)) := by
    apply card_red_of_subset_Ico (c := n)
    intro x hx
    have := (mem_filter.1 hx).2
    exact mem_Ico.2 ⟨this.1, by linarith⟩
  have hsplit : X = X.filter (fun x : ℤ => x < n) ∪ X.filter (fun x : ℤ => (n : ℤ) ≤ x ∧ x < 2 * n) := by
    ext x
    simp only [mem_union, mem_filter]
    constructor
    · intro hx
      have := mem_Ico.1 (hX hx)
      rcases lt_or_ge x (n : ℤ) with h | h
      · exact Or.inl ⟨hx, h⟩
      · exact Or.inr ⟨hx, h, this.2⟩
    · rintro (h | h) <;> exact h.1
  have hdisj : Disjoint (X.filter (fun x : ℤ => x < n))
      (X.filter (fun x : ℤ => (n : ℤ) ≤ x ∧ x < 2 * n)) := by
    rw [disjoint_left]
    intro x hx hx'
    have := (mem_filter.1 hx).2
    have := (mem_filter.1 hx').2.1
    linarith
  rw [card_union_add_card_inter, h0, h1, ← card_union_of_disjoint hdisj, ← hsplit]

/-- The folding inequality.  Proof: split `C` into `C ∩ [0,n)`, `C ∩ [n,2n)`, `C ∩ {2n}`; reduction
is injective on the first two pieces, their images have union `red n C` (the residue of `2n` is
that of `0`) and intersection `dbl n C`. -/
theorem fold_card_le {C : Finset ℤ} (hC : C ⊆ Icc 0 (2 * n)) (h0 : (2 * n : ℤ) ∈ C → (0 : ℤ) ∈ C) :
    (#(red n C) : ℤ) + #(dbl n C) + (if (2 * n : ℤ) ∈ C then 1 else 0) ≤ #C := by
  have hnpos : (0 : ℤ) < n := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne n)
  set X := C.filter (fun x => x < 2 * (n : ℤ)) with hXdef
  have hXI : X ⊆ Ico 0 (2 * n) := by
    intro x hx
    have := mem_Icc.1 (hC (mem_filter.1 hx).1)
    exact mem_Ico.2 ⟨this.1, (mem_filter.1 hx).2⟩
  have hf0 : X.filter (fun x : ℤ => x < n) = C.filter (fun x : ℤ => x < n) := by
    ext x
    simp only [hXdef, mem_filter]
    constructor
    · rintro ⟨⟨a, -⟩, b⟩; exact ⟨a, b⟩
    · rintro ⟨a, b⟩; exact ⟨⟨a, by linarith⟩, b⟩
  have hf1 : X.filter (fun x : ℤ => (n : ℤ) ≤ x ∧ x < 2 * n) =
      C.filter (fun x : ℤ => (n : ℤ) ≤ x ∧ x < 2 * n) := by
    ext x
    simp only [hXdef, mem_filter]
    constructor
    · rintro ⟨⟨a, -⟩, b⟩; exact ⟨a, b⟩
    · rintro ⟨a, b⟩; exact ⟨⟨a, b.2⟩, b⟩
  have hcard := card_eq_union_add_inter hXI
  rw [hf0, hf1] at hcard
  -- the union of the two reduced halves is all of `red n C`
  have hun : red n C ⊆ red n (C.filter (fun x : ℤ => x < n)) ∪
      red n (C.filter (fun x : ℤ => (n : ℤ) ≤ x ∧ x < 2 * n)) := by
    intro g hg
    obtain ⟨x, hx, rfl⟩ := mem_image.1 hg
    have hxI := mem_Icc.1 (hC hx)
    rw [mem_union]
    rcases lt_or_ge x (n : ℤ) with h | h
    · exact Or.inl (mem_image_of_mem _ (mem_filter.2 ⟨hx, h⟩))
    · rcases lt_or_eq_of_le hxI.2 with h2 | h2
      · exact Or.inr (mem_image_of_mem _ (mem_filter.2 ⟨hx, h, h2⟩))
      · left
        refine mem_image.2 ⟨0, mem_filter.2 ⟨h0 (h2 ▸ hx), hnpos⟩, ?_⟩
        subst h2
        simp
  have hle := card_le_card hun
  have hCX : #X + (if (2 * n : ℤ) ∈ C then 1 else 0) = #C := by
    by_cases h : (2 * n : ℤ) ∈ C
    · rw [if_pos h]
      have : C = insert (2 * (n : ℤ)) X := by
        ext x
        simp only [hXdef, mem_insert, mem_filter]
        constructor
        · intro hx
          have := mem_Icc.1 (hC hx)
          rcases lt_or_eq_of_le this.2 with h2 | h2
          · exact Or.inr ⟨hx, h2⟩
          · exact Or.inl h2
        · rintro (rfl | h2)
          · exact h
          · exact h2.1
      conv_rhs => rw [this]
      rw [card_insert_of_notMem (by simp [hXdef])]
    · rw [if_neg h, add_zero]
      congr 1
      ext x
      simp only [hXdef, mem_filter, and_iff_left_iff_imp]
      intro hx
      have := mem_Icc.1 (hC hx)
      exact lt_of_le_of_ne this.2 (fun h2 => h (h2 ▸ hx))
  have hdbl : dbl n C = red n (C.filter (fun x : ℤ => x < n)) ∩
      red n (C.filter (fun x : ℤ => (n : ℤ) ≤ x ∧ x < 2 * n)) := rfl
  rw [← hdbl] at hcard
  split_ifs at hCX ⊢ <;> omega

/-- A subset `X ⊆ C ∩ [0, 2n)` whose residues lie in `T` forces at least `|X| - |T|` doubly
represented residues inside `T`.  Proof: as for `fold_card_le`, applied to `X`. -/
theorem card_le_card_add_card_dbl_inter {C X : Finset ℤ} {T : Finset (ZMod n)} (hXC : X ⊆ C)
    (hX : X ⊆ Ico 0 (2 * n)) (hT : red n X ⊆ T) :
    #X ≤ #T + #(dbl n C ∩ T) := by
  rw [card_eq_union_add_inter hX]
  have a0 : red n (X.filter (fun x : ℤ => x < n)) ⊆ red n X := red_mono (filter_subset _ _)
  have a1 : red n (X.filter (fun x : ℤ => (n : ℤ) ≤ x ∧ x < 2 * n)) ⊆ red n X :=
    red_mono (filter_subset _ _)
  apply Nat.add_le_add
  · exact card_le_card (union_subset (a0.trans hT) (a1.trans hT))
  · apply card_le_card
    intro g hg
    rw [mem_inter] at hg
    refine mem_inter.2 ⟨?_, hT (a0 hg.1)⟩
    exact mem_inter.2 ⟨red_mono (filter_subset_filter _ hXC) hg.1,
      red_mono (filter_subset_filter _ hXC) hg.2⟩

end LowDensityLib.Int

#print axioms LowDensityLib.Int.red_add
#print axioms LowDensityLib.Int.card_red_of_subset_Ico
#print axioms LowDensityLib.Int.mem_dbl_of_mem
#print axioms LowDensityLib.Int.fold_card_le
#print axioms LowDensityLib.Int.card_le_card_add_card_dbl_inter
