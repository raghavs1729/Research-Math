/-
Integer 3k-4 theorem: residues modulo `ℓ = max A` of a normalised pair.

Here `ℓ = n` is a positive natural number.  `A.erase n` and `B.erase n` are complete sets of
representatives in `[0, n)` of the residues of `A` and `B`.
-/
import LowDensity.Int.Fold

open Finset
open scoped Pointwise

namespace LowDensityLib.Int

variable {n : ℕ} [NeZero n] {A B : Finset ℤ} {m : ℤ}

/-- Erasing `n` from a set containing `0` does not change its set of residues modulo `n`. -/
theorem red_erase_self {X : Finset ℤ} (h0 : (0 : ℤ) ∈ X) : red n (X.erase n) = red n X := by
  have hn : (n : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr (NeZero.ne n)
  apply Finset.Subset.antisymm (Finset.image_subset_image (Finset.erase_subset _ _))
  intro g hg
  obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hg
  by_cases hxn : x = n
  · refine Finset.mem_image.mpr ⟨0, Finset.mem_erase.mpr ⟨fun h => hn h.symm, h0⟩, ?_⟩
    simp [hxn]
  · exact Finset.mem_image.mpr ⟨x, Finset.mem_erase.mpr ⟨hxn, hx⟩, rfl⟩

omit [NeZero n] in
/-- A subset of `[0, n]` with `n` removed lies in `[0, n)`. -/
theorem erase_subset_Ico {X : Finset ℤ} (hX : X ⊆ Icc 0 (n : ℤ)) :
    X.erase n ⊆ Ico 0 (0 + (n : ℤ)) := by
  intro x hx
  obtain ⟨hxn, hx⟩ := Finset.mem_erase.mp hx
  have := Finset.mem_Icc.mp (hX hx)
  exact Finset.mem_Ico.mpr ⟨this.1, by omega⟩

omit [NeZero n] in
theorem Normal.subB' (h : Normal A B n m) : B ⊆ Icc 0 (n : ℤ) :=
  h.subB.trans (Finset.Icc_subset_Icc_right h.le)

omit [NeZero n] in
/-- `n ∈ B` exactly when `m = n`. -/
theorem Normal.mem_right_iff (h : Normal A B n m) : (n : ℤ) ∈ B ↔ m = n := by
  constructor
  · intro hn
    have := (Finset.mem_Icc.mp (h.subB hn)).2
    exact le_antisymm h.le this
  · rintro rfl
    exact h.topB

omit [NeZero n] in
/-- `2n ∈ A + B` exactly when `m = n`. -/
theorem Normal.two_mul_mem_add_iff (h : Normal A B n m) : (2 * n : ℤ) ∈ A + B ↔ m = n := by
  constructor
  · intro hn
    obtain ⟨a, ha, b, hb, hab⟩ := Finset.mem_add.mp hn
    have h1 := (Finset.mem_Icc.mp (h.subA ha)).2
    have h2 := (Finset.mem_Icc.mp (h.subB hb)).2
    have := h.le
    omega
  · rintro rfl
    exact Finset.mem_add.mpr ⟨n, h.topA, n, h.topB, by ring⟩

/-- `(A + B) mod n = (A \ {n}) mod n + (B \ {n}) mod n` since `n ≡ 0` and `0 ∈ A ∩ B`. -/
theorem red_add_eq (h : Normal A B n m) :
    red n (A + B) = red n (A.erase n) + red n (B.erase n) := by
  rw [red_add, red_erase_self h.zeroA, red_erase_self h.zeroB]

theorem card_red_erase_left (h : Normal A B n m) : (#(red n (A.erase n)) : ℤ) = #A - 1 := by
  rw [card_red_of_subset_Ico (erase_subset_Ico h.subA), Finset.card_erase_of_mem h.topA]
  have : 1 ≤ #A := Finset.card_pos.mpr ⟨_, h.topA⟩
  omega

theorem card_red_erase_right (h : Normal A B n m) :
    (#(red n (B.erase n)) : ℤ) = #B - (if m = n then 1 else 0) := by
  rw [card_red_of_subset_Ico (erase_subset_Ico h.subB')]
  by_cases hm : m = n
  · have hn : (n : ℤ) ∈ B := h.mem_right_iff.mpr hm
    rw [Finset.card_erase_of_mem hn]
    simp only [hm, ↓reduceIte]
    have : 1 ≤ #B := Finset.card_pos.mpr ⟨_, hn⟩
    omega
  · have hn : (n : ℤ) ∉ B := fun hn => hm (h.mem_right_iff.mp hn)
    rw [Finset.erase_eq_of_notMem hn]
    simp only [hm, ↓reduceIte, sub_zero]

/-- `|A + B| ≥ |(A + B) mod n| + |dbl| + [m = n]`: from `fold_card_le`, as `A + B ⊆ [0, 2n]` and
`2n ∈ A + B ↔ m = n`. -/
theorem card_add_ge_fold (h : Normal A B n m) :
    (#(red n (A + B)) : ℤ) + #(dbl n (A + B)) + (if m = n then 1 else 0) ≤ #(A + B) := by
  have hsub : A + B ⊆ Icc 0 (2 * (n : ℤ)) := by
    intro x hx
    obtain ⟨a, ha, b, hb, rfl⟩ := Finset.mem_add.mp hx
    have h1 := Finset.mem_Icc.mp (h.subA ha)
    have h2 := Finset.mem_Icc.mp (h.subB' hb)
    exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  have h0 : (0 : ℤ) ∈ A + B := Finset.mem_add.mpr ⟨0, h.zeroA, 0, h.zeroB, by ring⟩
  have key := fold_card_le (n := n) hsub (fun _ => h0)
  by_cases hm : m = n
  · simp only [h.two_mul_mem_add_iff, hm, ↓reduceIte] at key ⊢
    exact key
  · simp only [h.two_mul_mem_add_iff, hm, ↓reduceIte] at key ⊢
    exact key

/-- Every residue of `B` is doubly represented: `b = 0 + b` and `b + n = n + b`. -/
theorem red_erase_right_subset_dbl (h : Normal A B n m) :
    red n (B.erase n) ⊆ dbl n (A + B) := by
  intro g hg
  obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hg
  have hb' := Finset.mem_Ico.mp (erase_subset_Ico h.subB' hb)
  have hbB : b ∈ B := Finset.mem_of_mem_erase hb
  exact mem_dbl_of_mem hb'.1 (by omega)
    (Finset.mem_add.mpr ⟨0, h.zeroA, b, hbB, by ring⟩)
    (Finset.mem_add.mpr ⟨n, h.topA, b, hbB, by ring⟩)

/-- If `m = n`, every residue of `A` is doubly represented: `a = a + 0` and `a + n = a + m`. -/
theorem red_erase_left_subset_dbl (h : Normal A B n m) (hm : m = n) :
    red n (A.erase n) ⊆ dbl n (A + B) := by
  intro g hg
  obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hg
  have ha' := Finset.mem_Ico.mp (erase_subset_Ico h.subA ha)
  have haA : a ∈ A := Finset.mem_of_mem_erase ha
  exact mem_dbl_of_mem ha'.1 (by omega)
    (Finset.mem_add.mpr ⟨a, haA, 0, h.zeroB, by ring⟩)
    (Finset.mem_add.mpr ⟨a, haA, n, h.mem_right_iff.mpr hm, rfl⟩)

/-- Doubly represented residues in a set `T` containing the residues of `A' + B'`.  Proof:
`X = A' + B' ⊆ (A + B) ∩ [0, 2n)` has at least `|A'| + |B'| - 1` elements (sumsets in `ℤ`,
`Finset.card_add_card_sub_one_le_card_add`-type bound, e.g. `cauchy_davenport_of_isTorsionFree`
or the linear-order version); apply `card_le_card_add_card_dbl_inter`. -/
theorem card_add_card_le_dbl_inter (h : Normal A B n m) {A' B' : Finset ℤ}
    (hA' : A' ⊆ A.erase n) (hB' : B' ⊆ B.erase n) (hA'ne : A'.Nonempty) (hB'ne : B'.Nonempty)
    {T : Finset (ZMod n)} (hT : red n A' + red n B' ⊆ T) :
    #A' + #B' ≤ #T + #(dbl n (A + B) ∩ T) + 1 := by
  have hXC : A' + B' ⊆ A + B :=
    Finset.add_subset_add (hA'.trans (Finset.erase_subset _ _))
      (hB'.trans (Finset.erase_subset _ _))
  have hX : A' + B' ⊆ Ico 0 (2 * (n : ℤ)) := by
    intro x hx
    obtain ⟨a, ha, b, hb, rfl⟩ := Finset.mem_add.mp hx
    have h1 := Finset.mem_Ico.mp (erase_subset_Ico h.subA (hA' ha))
    have h2 := Finset.mem_Ico.mp (erase_subset_Ico h.subB' (hB' hb))
    exact Finset.mem_Ico.mpr ⟨by omega, by omega⟩
  have hred : red n (A' + B') ⊆ T := by rw [red_add]; exact hT
  have h1 := card_le_card_add_card_dbl_inter hXC hX hred
  have h2 := cauchy_davenport_add_of_linearOrder_isCancelAdd hA'ne hB'ne
  omega

end LowDensityLib.Int

#print axioms LowDensityLib.Int.red_add_eq
#print axioms LowDensityLib.Int.card_red_erase_left
#print axioms LowDensityLib.Int.card_red_erase_right
#print axioms LowDensityLib.Int.card_add_ge_fold
#print axioms LowDensityLib.Int.red_erase_right_subset_dbl
#print axioms LowDensityLib.Int.red_erase_left_subset_dbl
#print axioms LowDensityLib.Int.card_add_card_le_dbl_inter
