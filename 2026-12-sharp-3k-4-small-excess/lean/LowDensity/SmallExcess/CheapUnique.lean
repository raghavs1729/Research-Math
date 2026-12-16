/-
No singly represented sums in `A + B` for an extremal failure (smallexcess/notes/lean-plan.md,
step 5, "caps"), and the boundary case `|A| = R`, `|B| = R + 1` (`R = trioR + 3`).

The exchange: if `z = x + y` (`x ∈ A`, `y ∈ B`) has only one representation, delete `x` from `A`
(or `y` from `B`) and add `-z` to `C`.  The excess is unchanged, the sum of squared sizes strictly
increases (the enlarged set is a largest one), and a solution of the new trio would give a
`PairCover` of the two sets that were kept or enlarged, of total length `≤ p + 1`, so `Prop211`
would solve the original trio.  Hence by extremality the new trio is not admissible
(`Extremal.not_admissible_erase_left/right`).  Checking every `delta` then gives:
* `Extremal.two_le_card_rep`: if `|A| ≤ |B| ≤ |C|` and (`|A| ≥ R + 1` or `|B| ≥ R + 2`), every
  `z ∈ A + B` has at least two representations;
* `Extremal.isTranslate_erase`: if `|A| = R`, `|B| = R + 1 ≤ |C|` and `x + y` has only one
  representation, then `B \ {y}` is a translate of `A`.
-/
import LowDensity.SmallExcess.Defs
import LowDensity.Density

open Finset
open scoped Pointwise

namespace LowDensity.SmallExcess

variable {p : ℕ} [Fact p.Prime]

/-- Deleting `x ∈ A` from `A` and adding `-(x + y)` (`y ∈ B`) to `C` gives a trio that is not
admissible when `|A| ≤ |C|`.  (Its avoidance condition says that `x` is the only `A`-component of
a representation of `x + y`; that is where uniqueness enters.) -/
theorem Extremal.not_admissible_erase_left {A B C : Finset (ZMod p)} (h : Extremal A B C)
    (P : Prop211 p) (hac : A.card ≤ C.card) {x y : ZMod p} (hx : x ∈ A) (hy : y ∈ B) :
    ¬ Admissible (A.erase x) B (insert (-(x + y)) C) := by
  intro hadm
  obtain ⟨hA, hB, hC, hav, cA, cB, cC⟩ := h.bad.1
  have hzC : -(x + y) ∉ C := fun hc => hav x hx y hy _ hc (by ring)
  have hA1 : (A.erase x).card + 1 = A.card := Finset.card_erase_add_one hx
  have hC1 : (insert (-(x + y)) C).card = C.card + 1 := Finset.card_insert_of_notMem hzC
  have hr : trioR (A.erase x) B (insert (-(x + y)) C) = trioR A B C := by
    unfold trioR; omega
  have hns : ¬ Solved (trioR A B C) (A.erase x) B (insert (-(x + y)) C) := by
    rintro ⟨d, hd, -, ⟨b0, n, hn, hBs⟩, ⟨c0, m, hm, hCs⟩⟩
    apply h.bad.2
    refine P A B C h.bad.1 ⟨d, hd, b0, c0, n, m, ?_, hBs, (Finset.subset_insert _ _).trans hCs⟩
    have hd0 := delta_nonneg (trioR A B C) A B C
    have : trioR A B C = (p : ℤ) - A.card - B.card - C.card := rfl
    omega
  have hbad : Bad (A.erase x) B (insert (-(x + y)) C) := ⟨hadm, by rw [hr]; exact hns⟩
  have hg := h.greatest _ _ _ hbad hr
  unfold squares at hg
  have e1 : ((A.erase x).card : ℤ) = A.card - 1 := by omega
  have e2 : ((insert (-(x + y)) C).card : ℤ) = C.card + 1 := by rw [hC1]; push_cast; ring
  rw [e1, e2] at hg
  have : (A.card : ℤ) ≤ C.card := by exact_mod_cast hac
  nlinarith

/-- Deleting `y ∈ B` from `B` and adding `-(x + y)` (`x ∈ A`) to `C` gives a trio that is not
admissible when `|B| ≤ |C|`. -/
theorem Extremal.not_admissible_erase_right {A B C : Finset (ZMod p)} (h : Extremal A B C)
    (P : Prop211 p) (hbc : B.card ≤ C.card) {x y : ZMod p} (hx : x ∈ A) (hy : y ∈ B) :
    ¬ Admissible A (B.erase y) (insert (-(x + y)) C) := by
  intro hadm
  have key := Extremal.not_admissible_erase_left h.swap P hbc hy hx
  rw [add_comm y x] at key
  exact key hadm.swap

/-- A representation count of at most one forces uniqueness of both components. -/
theorem unique_of_card_filter_le_one {A B : Finset (ZMod p)} {x y : ZMod p} (hx : x ∈ A)
    (hy : y ∈ B) (h1 : ((A ×ˢ B).filter (fun q => q.1 + q.2 = x + y)).card ≤ 1) :
    ∀ a ∈ A, ∀ b ∈ B, a + b = x + y → a = x ∧ b = y := by
  intro a ha b hb e
  have m1 : (a, b) ∈ (A ×ˢ B).filter (fun q => q.1 + q.2 = x + y) := by
    rw [Finset.mem_filter, Finset.mem_product]
    exact ⟨⟨ha, hb⟩, e⟩
  have m2 : (x, y) ∈ (A ×ˢ B).filter (fun q => q.1 + q.2 = x + y) := by
    rw [Finset.mem_filter, Finset.mem_product]
    exact ⟨⟨hx, hy⟩, rfl⟩
  exact Prod.mk_inj.mp (Finset.card_le_one.mp h1 _ m1 _ m2)

/-- TARGET 4, pointwise form: if `|A| ≤ |B| ≤ |C|` and (`|A| ≥ R + 1` or `|B| ≥ R + 2`), no
`x + y` (`x ∈ A`, `y ∈ B`) has a unique representation. -/
theorem Extremal.not_unique_rep {A B C : Finset (ZMod p)} (h : Extremal A B C) (P : Prop211 p)
    (hab : A.card ≤ B.card) (hbc : B.card ≤ C.card)
    (hsize : (A.card : ℤ) ≥ trioR A B C + 4 ∨ (B.card : ℤ) ≥ trioR A B C + 5)
    {x y : ZMod p} (hx : x ∈ A) (hy : y ∈ B)
    (huniq : ∀ a ∈ A, ∀ b ∈ B, a + b = x + y → a = x ∧ b = y) : False := by
  obtain ⟨hA, hB, hC, hav, cA, cB, cC⟩ := h.bad.1
  have hr0 := trioR_ge_neg_one hA hB hC hav
  have hzC : -(x + y) ∉ C := fun hc => hav x hx y hy _ hc (by ring)
  have hC1 : (insert (-(x + y)) C).card = C.card + 1 := Finset.card_insert_of_notMem hzC
  have dA0 := delta_nonneg (trioR A B C) A B C
  have dB0 := delta_nonneg (trioR A B C) B A C
  have dC0 := delta_nonneg (trioR A B C) C A B
  rcases hsize with hA4 | hB5
  · -- delete `x` from `A`
    apply Extremal.not_admissible_erase_left h P (hab.trans hbc) hx hy
    have hA1 : (A.erase x).card + 1 = A.card := Finset.card_erase_add_one hx
    have hr : trioR (A.erase x) B (insert (-(x + y)) C) = trioR A B C := by
      unfold trioR; omega
    refine ⟨?_, hB, Finset.insert_nonempty _ _, ?_, ?_, ?_, ?_⟩
    · apply Finset.card_pos.mp; omega
    · intro a ha b hb c hc
      rcases Finset.mem_insert.mp hc with rfl | hc
      · intro e
        exact Finset.ne_of_mem_erase ha
          (huniq a (Finset.mem_of_mem_erase ha) b hb (by linear_combination e)).1
      · exact hav a (Finset.mem_of_mem_erase ha) b hb c hc
    · rw [hr]
      rcases delta_cases (trioR A B C) (A.erase x) B (insert (-(x + y)) C) with
        h0 | ⟨_, t | t⟩ | ⟨_, _, u, v⟩
      · rw [h0]; omega
      · have := t.card_eq; omega
      · have := t.card_eq; omega
      · omega
    · rw [hr]
      rcases delta_cases (trioR A B C) B (A.erase x) (insert (-(x + y)) C) with
        h0 | ⟨_, t | t⟩ | ⟨_, t, u, v⟩
      · rw [h0]; omega
      · have := t.card_eq; omega
      · have := t.card_eq; omega
      · have := t.card_eq; omega
    · rw [hr]
      have := delta_le_one (trioR A B C) (insert (-(x + y)) C) (A.erase x) B
      omega
  · -- delete `y` from `B`
    apply Extremal.not_admissible_erase_right h P hbc hx hy
    have hB1 : (B.erase y).card + 1 = B.card := Finset.card_erase_add_one hy
    have hr : trioR A (B.erase y) (insert (-(x + y)) C) = trioR A B C := by
      unfold trioR; omega
    refine ⟨hA, ?_, Finset.insert_nonempty _ _, ?_, ?_, ?_, ?_⟩
    · apply Finset.card_pos.mp; omega
    · intro a ha b hb c hc
      rcases Finset.mem_insert.mp hc with rfl | hc
      · intro e
        exact Finset.ne_of_mem_erase hb
          (huniq a ha b (Finset.mem_of_mem_erase hb) (by linear_combination e)).2
      · exact hav a ha b (Finset.mem_of_mem_erase hb) c hc
    · rw [hr]
      have := delta_le_one (trioR A B C) A (B.erase y) (insert (-(x + y)) C)
      rcases delta_cases (trioR A B C) A (B.erase y) (insert (-(x + y)) C) with
        h0 | ⟨_, t | t⟩ | ⟨_, _, u, v⟩
      · rw [h0]; omega
      · have := t.card_eq; omega
      · have := t.card_eq; omega
      · omega
    · rw [hr]
      have := delta_le_one (trioR A B C) (B.erase y) A (insert (-(x + y)) C)
      omega
    · rw [hr]
      have := delta_le_one (trioR A B C) (insert (-(x + y)) C) A (B.erase y)
      omega

/-- TARGET 4: if `|A| ≤ |B| ≤ |C|` and (`|A| ≥ R + 1` or `|B| ≥ R + 2`), every `z ∈ A + B` has at
least two representations `z = a + b`. -/
theorem Extremal.two_le_card_rep {A B C : Finset (ZMod p)} (h : Extremal A B C) (P : Prop211 p)
    (hab : A.card ≤ B.card) (hbc : B.card ≤ C.card)
    (hsize : (A.card : ℤ) ≥ trioR A B C + 4 ∨ (B.card : ℤ) ≥ trioR A B C + 5)
    (z : ZMod p) (hz : z ∈ A + B) :
    2 ≤ ((A ×ˢ B).filter (fun q => q.1 + q.2 = z)).card := by
  by_contra hlt
  push Not at hlt
  obtain ⟨x, hx, y, hy, rfl⟩ := Finset.mem_add.mp hz
  exact Extremal.not_unique_rep h P hab hbc hsize hx hy
    (unique_of_card_filter_le_one hx hy (by omega))

/-- TARGET 5, pointwise form: if `|A| = R`, `|B| = R + 1 ≤ |C|` and `y` is the only `B`-component
of a representation of `x + y`, then `B \ {y}` is a translate of `A`. -/
theorem Extremal.isTranslate_erase_of_unique {A B C : Finset (ZMod p)} (h : Extremal A B C)
    (P : Prop211 p) (ha : (A.card : ℤ) = trioR A B C + 3) (hb : (B.card : ℤ) = trioR A B C + 4)
    (hbc : B.card ≤ C.card) {x y : ZMod p} (hx : x ∈ A) (hy : y ∈ B)
    (huniq : ∀ a ∈ A, ∀ b ∈ B, a + b = x + y → b = y) :
    IsTranslate (B.erase y) A := by
  by_contra hnot
  obtain ⟨hA, hB, hC, hav, cA, cB, cC⟩ := h.bad.1
  have hr0 := trioR_ge_neg_one hA hB hC hav
  have hzC : -(x + y) ∉ C := fun hc => hav x hx y hy _ hc (by ring)
  have hC1 : (insert (-(x + y)) C).card = C.card + 1 := Finset.card_insert_of_notMem hzC
  have dC0 := delta_nonneg (trioR A B C) C A B
  apply Extremal.not_admissible_erase_right h P hbc hx hy
  have hB1 : (B.erase y).card + 1 = B.card := Finset.card_erase_add_one hy
  have hr : trioR A (B.erase y) (insert (-(x + y)) C) = trioR A B C := by
    unfold trioR; omega
  refine ⟨hA, ?_, Finset.insert_nonempty _ _, ?_, ?_, ?_, ?_⟩
  · apply Finset.card_pos.mp; omega
  · intro a ha b hb c hc
    rcases Finset.mem_insert.mp hc with rfl | hc
    · intro e
      exact Finset.ne_of_mem_erase hb
        (huniq a ha b (Finset.mem_of_mem_erase hb) (by linear_combination e))
    · exact hav a ha b (Finset.mem_of_mem_erase hb) c hc
  · rw [hr]
    rcases delta_cases (trioR A B C) A (B.erase y) (insert (-(x + y)) C) with
      h0 | ⟨_, t | t⟩ | ⟨_, _, u, v⟩
    · rw [h0]; omega
    · exact absurd t.symm hnot
    · have := t.card_eq; omega
    · omega
  · rw [hr]
    rcases delta_cases (trioR A B C) (B.erase y) A (insert (-(x + y)) C) with
      h0 | ⟨_, t | t⟩ | ⟨_, _, u, v⟩
    · rw [h0]; omega
    · exact absurd t hnot
    · have := t.card_eq; omega
    · omega
  · rw [hr]
    have := delta_le_one (trioR A B C) (insert (-(x + y)) C) A (B.erase y)
    omega

/-- TARGET 5: if `|A| = R`, `|B| = R + 1 ≤ |C|` and `z = x + y` (`x ∈ A`, `y ∈ B`) has exactly one
representation, then `B \ {y}` is a translate of `A`. -/
theorem Extremal.isTranslate_erase {A B C : Finset (ZMod p)} (h : Extremal A B C)
    (P : Prop211 p) (ha : (A.card : ℤ) = trioR A B C + 3) (hb : (B.card : ℤ) = trioR A B C + 4)
    (hbc : B.card ≤ C.card) {x y : ZMod p} (hx : x ∈ A) (hy : y ∈ B)
    (hone : ((A ×ˢ B).filter (fun q => q.1 + q.2 = x + y)).card ≤ 1) :
    IsTranslate (B.erase y) A :=
  Extremal.isTranslate_erase_of_unique h P ha hb hbc hx hy
    (fun a ha' b hb' e => (unique_of_card_filter_le_one hx hy hone a ha' b hb' e).2)

end LowDensity.SmallExcess

#print axioms LowDensity.SmallExcess.Extremal.not_admissible_erase_left
#print axioms LowDensity.SmallExcess.Extremal.not_admissible_erase_right
#print axioms LowDensity.SmallExcess.Extremal.not_unique_rep
#print axioms LowDensity.SmallExcess.Extremal.two_le_card_rep
#print axioms LowDensity.SmallExcess.Extremal.isTranslate_erase_of_unique
#print axioms LowDensity.SmallExcess.Extremal.isTranslate_erase
