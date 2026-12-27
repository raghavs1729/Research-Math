import P.Bridge.Finite.Sat

/-!
# Contacts in an extremal failure (Lemmas `w9-contact`, `w9-unique`)

For an extremal failure `(A, B, C)`: every first element `s` of a run of `A` is in a start contact
`s + y + z = 1` with first elements `y ∈ B`, `z ∈ C` (`start_contact`), every last element in an end
contact `s + y + z = -1` (`end_contact`) — saturation. If two first elements `s ≠ s'` of `A` each have
exactly one start contact, the two contacts have different elements of `B` (`unique_start`), by the
descent through `(A ∪ {s-1, s'-1}, B ∖ {y}, C)` and `diam_pair` (named input `DiamPairH`).
-/

open Finset

namespace BridgePlan.Finite2

open LowDensity

variable {p : ℕ} [Fact p.Prime]

/-- `diam_pair` (1.5(b)), as a named input. -/
def DiamPairH : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (A B C : Finset (ZMod p)), Extremal A B C → ∀ d : ZMod p, d ≠ 0 →
    ∀ n m : ℕ, DiamLE d B n → DiamLE d C m → p ≤ n + m

/-- First element of a run (direction `1`). -/
def IsFirst (X : Finset (ZMod p)) (x : ZMod p) : Prop := x ∈ X ∧ x - 1 ∉ X

/-- Last element of a run. -/
def IsLast (X : Finset (ZMod p)) (x : ZMod p) : Prop := x ∈ X ∧ x + 1 ∉ X

theorem avoids_of {A B C : Finset (ZMod p)} (h : Extremal A B C) : Avoids A B C := h.bad.1.2.2.2.1

/-- **Start contacts** (Lemma `w9-contact`). -/
theorem start_contact {A B C : Finset (ZMod p)} (h : Extremal A B C) {s : ZMod p} (hs : IsFirst A s) :
    ∃ y z, IsFirst B y ∧ IsFirst C z ∧ s + y + z = 1 := by
  obtain ⟨y, hy, z, hz, e⟩ := Finite.extremal_saturated h (s - 1) hs.2
  have hav := avoids_of h
  refine ⟨y, z, ⟨hy, fun h' => hav s hs.1 _ h' z hz (by linear_combination e)⟩,
    ⟨hz, fun h' => hav s hs.1 y hy _ h' (by linear_combination e)⟩, by linear_combination e⟩

/-- **End contacts**. -/
theorem end_contact {A B C : Finset (ZMod p)} (h : Extremal A B C) {s : ZMod p} (hs : IsLast A s) :
    ∃ y z, IsLast B y ∧ IsLast C z ∧ s + y + z = -1 := by
  obtain ⟨y, hy, z, hz, e⟩ := Finite.extremal_saturated h (s + 1) hs.2
  have hav := avoids_of h
  refine ⟨y, z, ⟨hy, fun h' => hav s hs.1 _ h' z hz (by linear_combination e)⟩,
    ⟨hz, fun h' => hav s hs.1 y hy _ h' (by linear_combination e)⟩, by linear_combination e⟩

theorem coveredBy_mono {d : ZMod p} {L L' : ℤ} {X X' : Finset (ZMod p)} (h : CoveredBy d L X)
    (hX : X' ⊆ X) (hL : L ≤ L') : CoveredBy d L' X' := by
  obtain ⟨a, n, hn, hs⟩ := h
  exact ⟨a, n, hn.trans hL, hX.trans hs⟩

theorem delta_le_one'' (r : ℤ) (X Y Z : Finset (ZMod p)) : delta r X Y Z ≤ 1 := by
  unfold delta; split_ifs <;> norm_num

theorem card_translate {X Y : Finset (ZMod p)} (h : IsTranslate X Y) : X.card = Y.card := by
  obtain ⟨t, rfl⟩ := h; exact card_image_of_injective _ (add_left_injective t)

/-- The common descent: a solved admissible trio `(A', B', C)` with `A ⊆ A'`, of excess `r - 1`, whose
first set has two more and whose second set has one less element, contradicts `diam_pair`. -/
theorem descent_contra (hD : DiamPairH) {A B C A' B' : Finset (ZMod p)} (h : Extremal A B C)
    (hr : 1 ≤ trioR A B C) (hAA : A ⊆ A') (hsol : Solved (trioR A' B' C) A' B' C)
    (hrr : trioR A' B' C = trioR A B C - 1) (hcA : (A'.card : ℤ) = A.card + 2) : False := by
  obtain ⟨d, hd, hA', -, hC'⟩ := hsol
  have hBsz := h.bad.1.2.2.2.2.2.1
  have hδ := Finite.delta_nonneg' (trioR A B C) B A C
  have h1 : DiamLE d A (A.card + trioR A B C + 1).toNat := by
    unfold DiamLE; refine coveredBy_mono hA' hAA ?_; push_cast; omega
  have h2 : DiamLE d C (C.card + trioR A B C - 1).toNat := by
    unfold DiamLE; refine coveredBy_mono hC' le_rfl ?_; push_cast; omega
  have := hD p B A C h.swap12 d hd _ _ h1 h2
  have hp : (p : ℤ) = trioR A B C + A.card + B.card + C.card := by unfold trioR; ring
  omega

/-- **Unique start contacts** (Lemma `w9-unique`), the element of `B`. -/
theorem unique_start (hD : DiamPairH) {A B C : Finset (ZMod p)} (h : Extremal A B C)
    (hr : 1 ≤ trioR A B C) {s s' y z y' z' : ZMod p} (hs : IsFirst A s) (hs' : IsFirst A s')
    (hne : s ≠ s') (hc : s + y + z = 1) (hc' : s' + y' + z' = 1) (hy : y ∈ B)
    (hu : ∀ y₁ z₁, IsFirst B y₁ → IsFirst C z₁ → s + y₁ + z₁ = 1 → y₁ = y)
    (hu' : ∀ y₁ z₁, IsFirst B y₁ → IsFirst C z₁ → s' + y₁ + z₁ = 1 → y₁ = y') : y ≠ y' := by
  classical
  intro hyy
  subst hyy
  set A' := insert (s - 1) (insert (s' - 1) A)
  set B' := B.erase y
  have hav := avoids_of h
  obtain ⟨⟨hAne, hBne, hCne, -, cA, cB, cC⟩, hns⟩ := h.bad
  have hs1 : s - 1 ∉ insert (s' - 1) A := by
    simp only [mem_insert, not_or]; exact ⟨fun e => hne (by linear_combination e), hs.2⟩
  have hcA : (A'.card : ℤ) = A.card + 2 := by
    rw [card_insert_of_notMem hs1, card_insert_of_notMem hs'.2]; push_cast; ring
  have hcB : (B'.card : ℤ) = B.card - 1 := by
    rw [card_erase_of_mem hy]; have := card_pos.2 hBne; omega
  have hrr : trioR A' B' C = trioR A B C - 1 := by unfold trioR; rw [hcA, hcB]; ring
  -- `(A', B', C)` avoids `0`
  have hav' : Avoids A' B' C := by
    intro a ha b hb c hc0 e
    have hbB := (mem_erase.1 hb).2
    rcases mem_insert.1 ha with rfl | ha
    · have hb1 : b - 1 ∉ B := fun h' => hav s hs.1 _ h' c hc0 (by linear_combination e)
      have hc1 : c - 1 ∉ C := fun h' => hav s hs.1 b hbB _ h' (by linear_combination e)
      exact (mem_erase.1 hb).1 (hu b c ⟨hbB, hb1⟩ ⟨hc0, hc1⟩ (by linear_combination e))
    rcases mem_insert.1 ha with rfl | ha
    · have hb1 : b - 1 ∉ B := fun h' => hav s' hs'.1 _ h' c hc0 (by linear_combination e)
      have hc1 : c - 1 ∉ C := fun h' => hav s' hs'.1 b hbB _ h' (by linear_combination e)
      exact (mem_erase.1 hb).1 (hu' b c ⟨hbB, hb1⟩ ⟨hc0, hc1⟩ (by linear_combination e))
    · exact hav a ha b hbB c hc0 e
  have hdA := delta_le_one'' (trioR A' B' C) A' B' C
  have hdC := delta_le_one'' (trioR A' B' C) C A' B'
  have hdA0 := Finite.delta_nonneg' (trioR A B C) A B C
  have hdC0 := Finite.delta_nonneg' (trioR A B C) C A B
  have hdB0 := Finite.delta_nonneg' (trioR A B C) B A C
  -- the correction of `B'` vanishes when `|B'| = r' + 3`
  have hdB : (B'.card : ℤ) ≥ trioR A' B' C + 3 + delta (trioR A' B' C) B' A' C := by
    by_cases hbig : (B'.card : ℤ) ≥ trioR A' B' C + 4
    · have := delta_le_one'' (trioR A' B' C) B' A' C; omega
    · have h0 : delta (trioR A' B' C) B' A' C = 0 := by
        unfold delta
        rw [if_neg]
        rintro (⟨-, ht | ht⟩ | ⟨-, -, hA4, -⟩)
        · have := card_translate ht; omega
        · have := card_translate ht; omega
        · omega
      omega
  have hB'ne : B'.Nonempty := card_pos.1 (by omega)
  have hadm : Admissible A' B' C :=
    ⟨insert_nonempty _ _, hB'ne, hCne, hav', by omega, hdB, by omega⟩
  have hsol : Solved (trioR A' B' C) A' B' C := by
    by_contra hns'
    have := h.least A' B' C ⟨hadm, hns'⟩
    omega
  exact descent_contra hD h hr (by intro x hx; simp [A', hx]) hsol hrr hcA

/-- **Unique end contacts**, the element of `B`. -/
theorem unique_end (hD : DiamPairH) {A B C : Finset (ZMod p)} (h : Extremal A B C)
    (hr : 1 ≤ trioR A B C) {s s' y z y' z' : ZMod p} (hs : IsLast A s) (hs' : IsLast A s')
    (hne : s ≠ s') (hc : s + y + z = -1) (hc' : s' + y' + z' = -1) (hy : y ∈ B)
    (hu : ∀ y₁ z₁, IsLast B y₁ → IsLast C z₁ → s + y₁ + z₁ = -1 → y₁ = y)
    (hu' : ∀ y₁ z₁, IsLast B y₁ → IsLast C z₁ → s' + y₁ + z₁ = -1 → y₁ = y') : y ≠ y' := by
  classical
  intro hyy
  subst hyy
  set A' := insert (s + 1) (insert (s' + 1) A)
  set B' := B.erase y
  have hav := avoids_of h
  obtain ⟨⟨hAne, hBne, hCne, -, cA, cB, cC⟩, hns⟩ := h.bad
  have hs1 : s + 1 ∉ insert (s' + 1) A := by
    simp only [mem_insert, not_or]; exact ⟨fun e => hne (by linear_combination e), hs.2⟩
  have hcA : (A'.card : ℤ) = A.card + 2 := by
    rw [card_insert_of_notMem hs1, card_insert_of_notMem hs'.2]; push_cast; ring
  have hcB : (B'.card : ℤ) = B.card - 1 := by
    rw [card_erase_of_mem hy]; have := card_pos.2 hBne; omega
  have hrr : trioR A' B' C = trioR A B C - 1 := by unfold trioR; rw [hcA, hcB]; ring
  -- `(A', B', C)` avoids `0`
  have hav' : Avoids A' B' C := by
    intro a ha b hb c hc0 e
    have hbB := (mem_erase.1 hb).2
    rcases mem_insert.1 ha with rfl | ha
    · have hb1 : b + 1 ∉ B := fun h' => hav s hs.1 _ h' c hc0 (by linear_combination e)
      have hc1 : c + 1 ∉ C := fun h' => hav s hs.1 b hbB _ h' (by linear_combination e)
      exact (mem_erase.1 hb).1 (hu b c ⟨hbB, hb1⟩ ⟨hc0, hc1⟩ (by linear_combination e))
    rcases mem_insert.1 ha with rfl | ha
    · have hb1 : b + 1 ∉ B := fun h' => hav s' hs'.1 _ h' c hc0 (by linear_combination e)
      have hc1 : c + 1 ∉ C := fun h' => hav s' hs'.1 b hbB _ h' (by linear_combination e)
      exact (mem_erase.1 hb).1 (hu' b c ⟨hbB, hb1⟩ ⟨hc0, hc1⟩ (by linear_combination e))
    · exact hav a ha b hbB c hc0 e
  have hdA := delta_le_one'' (trioR A' B' C) A' B' C
  have hdC := delta_le_one'' (trioR A' B' C) C A' B'
  have hdA0 := Finite.delta_nonneg' (trioR A B C) A B C
  have hdC0 := Finite.delta_nonneg' (trioR A B C) C A B
  have hdB0 := Finite.delta_nonneg' (trioR A B C) B A C
  -- the correction of `B'` vanishes when `|B'| = r' + 3`
  have hdB : (B'.card : ℤ) ≥ trioR A' B' C + 3 + delta (trioR A' B' C) B' A' C := by
    by_cases hbig : (B'.card : ℤ) ≥ trioR A' B' C + 4
    · have := delta_le_one'' (trioR A' B' C) B' A' C; omega
    · have h0 : delta (trioR A' B' C) B' A' C = 0 := by
        unfold delta
        rw [if_neg]
        rintro (⟨-, ht | ht⟩ | ⟨-, -, hA4, -⟩)
        · have := card_translate ht; omega
        · have := card_translate ht; omega
        · omega
      omega
  have hB'ne : B'.Nonempty := card_pos.1 (by omega)
  have hadm : Admissible A' B' C :=
    ⟨insert_nonempty _ _, hB'ne, hCne, hav', by omega, hdB, by omega⟩
  have hsol : Solved (trioR A' B' C) A' B' C := by
    by_contra hns'
    have := h.least A' B' C ⟨hadm, hns'⟩
    omega
  exact descent_contra hD h hr (by intro x hx; simp [A', hx]) hsol hrr hcA

end BridgePlan.Finite2
