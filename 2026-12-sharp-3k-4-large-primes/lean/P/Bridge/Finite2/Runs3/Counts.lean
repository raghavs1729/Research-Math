import P.Bridge.Finite2.Runs3.Contacts

/-!
# Run counts in an extremal failure (Lemma `w9-r3counts`)

If `A` has three runs (direction `1`) and `C` has `c ≥ 4`, then `e_A = |A| - r - 3 ≤ 5 - c`: otherwise the
trio `(A ∩ (A + 1), B, C ∪ (C - 1))`, of excess `r + 3 - c < r`, is admissible, hence solved, and its
solution contradicts `diam_pair` (`eA_le`).
-/

open Finset

namespace BridgePlan.Finite2

open LowDensity

variable {p : ℕ} [Fact p.Prime]

theorem card_le_of_coveredBy {d : ZMod p} {L : ℤ} {X : Finset (ZMod p)} (h : CoveredBy d L X) :
    (X.card : ℤ) ≤ L := by
  obtain ⟨a, n, hn, hs⟩ := h
  have := card_le_card hs
  have := card_image_le (s := range n) (f := fun i : ℕ => a + (i : ZMod p) * d)
  rw [card_range] at this
  omega

theorem card_filter_pred (A : Finset (ZMod p)) :
    ((A.filter (fun x => x - 1 ∈ A)).card : ℤ) = A.card - BridgePlan.runs A 1 := by
  unfold BridgePlan.runs
  have := card_filter_add_card_filter_not (s := A) (fun x => x - 1 ∈ A)
  omega

theorem card_union_pred (C : Finset (ZMod p)) :
    ((C ∪ C.image (fun z => z - 1)).card : ℤ) = C.card + BridgePlan.runs C 1 := by
  classical
  have e : C ∪ C.image (fun z => z - 1) = C ∪ (C.filter (fun z => z - 1 ∉ C)).image (fun z => z - 1) := by
    ext x; simp only [mem_union, mem_image, mem_filter]
    constructor
    · rintro (h | ⟨z, hz, rfl⟩)
      · exact Or.inl h
      · by_cases h : z - 1 ∈ C
        · exact Or.inl h
        · exact Or.inr ⟨z, ⟨hz, h⟩, rfl⟩
    · rintro (h | ⟨z, ⟨hz, -⟩, rfl⟩)
      · exact Or.inl h
      · exact Or.inr ⟨z, hz, rfl⟩
  have hd : Disjoint C ((C.filter (fun z => z - 1 ∉ C)).image (fun z => z - 1)) := by
    rw [disjoint_left]
    intro x hx hx'
    obtain ⟨z, hz, rfl⟩ := mem_image.1 hx'
    exact (mem_filter.1 hz).2 hx
  rw [e, card_union_of_disjoint hd, card_image_of_injective _ (sub_left_injective)]
  unfold BridgePlan.runs
  push_cast; ring

/-- **`e_A ≤ 5 - c`.** -/
theorem eA_le (hD : DiamPairH) {A B C : Finset (ZMod p)} (h : Extremal A B C)
    (hr : 1 ≤ trioR A B C) (hA3 : BridgePlan.runs A 1 = 3) (hc4 : 4 ≤ BridgePlan.runs C 1) :
    (A.card : ℤ) - trioR A B C - 3 ≤ 5 - BridgePlan.runs C 1 := by
  classical
  by_contra hcon
  push Not at hcon
  have hcA := card_filter_pred A
  have hcC := card_union_pred C
  rw [hA3] at hcA
  set c := BridgePlan.runs C 1
  set A' := A.filter (fun x => x - 1 ∈ A)
  set C' := C ∪ C.image (fun z => z - 1)
  obtain ⟨⟨hAne, hBne, hCne, hav, cA, cB, cC⟩, hns⟩ := h.bad
  have hδA := Finite.delta_nonneg' (trioR A B C) A B C
  have hδB := Finite.delta_nonneg' (trioR A B C) B A C
  have hδC := Finite.delta_nonneg' (trioR A B C) C A B
  have hr' : trioR A' B C' = trioR A B C + 3 - c := by unfold trioR; rw [hcA, hcC]; ring
  have hav' : Avoids A' B C' := by
    intro a ha x hx z hz e
    have ha1 := (mem_filter.1 ha).2
    rcases mem_union.1 hz with hz | hz
    · exact hav a (mem_filter.1 ha).1 x hx z hz e
    · obtain ⟨w, hw, rfl⟩ := mem_image.1 hz
      exact hav (a - 1) ha1 x hx w hw (by linear_combination e)
  have hdA : (A'.card : ℤ) ≥ trioR A' B C' + 3 + delta (trioR A' B C') A' B C' := by
    by_cases hbig : (A'.card : ℤ) ≥ trioR A' B C' + 4
    · have := delta_le_one'' (trioR A' B C') A' B C'; omega
    · have h0 : delta (trioR A' B C') A' B C' = 0 := by
        unfold delta
        rw [if_neg]
        rintro (⟨-, ht | ht⟩ | ⟨-, -, hB4, hC4⟩)
        · have := card_translate ht; omega
        · have := card_translate ht; omega
        · omega
      omega
  have hadm : Admissible A' B C' :=
    ⟨card_pos.1 (by omega), hBne, hCne.mono subset_union_left, hav', hdA,
      by have := delta_le_one'' (trioR A' B C') B A' C'; omega,
      by have := delta_le_one'' (trioR A' B C') C' A' B; omega⟩
  have hsol : Solved (trioR A' B C') A' B C' := by
    by_contra hns'
    have := h.least A' B C' ⟨hadm, hns'⟩
    omega
  obtain ⟨d, hd, -, hB', hC'⟩ := hsol
  have hBL := card_le_of_coveredBy hB'
  have h1 : DiamLE d B (B.card + trioR A' B C').toNat := by
    unfold DiamLE; exact coveredBy_mono hB' le_rfl (by omega)
  have h2 : DiamLE d C (C'.card + trioR A' B C').toNat := by
    unfold DiamLE; exact coveredBy_mono hC' subset_union_left (by omega)
  have := hD p A B C h d hd _ _ h1 h2
  have hp : (p : ℤ) = trioR A B C + A.card + B.card + C.card := by unfold trioR; ring
  omega

end BridgePlan.Finite2
