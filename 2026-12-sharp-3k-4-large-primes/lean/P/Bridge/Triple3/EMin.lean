import P.Bridge.Finite2.Runs3.Counts

/-!
# Run counts `(3, 3, 3)`: the excess of the smallest set

For an extremal failure with `1 ≤ r` in which `A` and `C` have three runs (direction `1`) and `A` is a
set of least size, `e_A = |A| - r - 3 ≤ 2` (`eA_le_two`). Otherwise the trio
`(A ∩ (A + 1), B, C ∪ (C - 1))`, of the same excess `r` and sizes `|A| - 3`, `|B|`, `|C| + 3`, is
admissible; it has a larger sum of squared sizes (`|C| ≥ |A|`), so by `Extremal.greatest` it is not a
failure, hence solved, and its solution contradicts `diam_pair`. This replaces Lemma `w9-r3counts`
(`eA_le`, which needs `c ≥ 4`) when `c = 3`.
-/

open Finset

set_option linter.deprecated false

namespace BridgePlan.Triple3

open LowDensity BridgePlan.Finite2

variable {p : ℕ} [Fact p.Prime]

/-- **`e_A ≤ 2`** for a smallest set `A` of an extremal failure, when `A` and `C` have three runs. -/
theorem eA_le_two (hD : DiamPairH) {A B C : Finset (ZMod p)} (h : Extremal A B C)
    (hr : 1 ≤ trioR A B C) (hA3 : BridgePlan.runs A 1 = 3) (hC3 : BridgePlan.runs C 1 = 3)
    (hAB : A.card ≤ B.card) (hAC : A.card ≤ C.card) :
    (A.card : ℤ) - trioR A B C - 3 ≤ 2 := by
  classical
  by_contra hcon
  push Not at hcon
  have hcA := card_filter_pred A
  have hcC := card_union_pred C
  rw [hA3] at hcA
  rw [hC3] at hcC
  set A' := A.filter (fun x => x - 1 ∈ A)
  set C' := C ∪ C.image (fun z => z - 1)
  obtain ⟨⟨hAne, hBne, hCne, hav, cA, cB, cC⟩, hns⟩ := h.bad
  have hr' : trioR A' B C' = trioR A B C := by unfold trioR; rw [hcA, hcC]; push_cast; ring
  have hav' : Avoids A' B C' := by
    intro a ha x hx z hz e
    have ha1 := (mem_filter.1 ha).2
    rcases mem_union.1 hz with hz | hz
    · exact hav a (mem_filter.1 ha).1 x hx z hz e
    · obtain ⟨w, hw, rfl⟩ := mem_image.1 hz
      exact hav (a - 1) ha1 x hx w hw (by linear_combination e)
  have hABz : (A.card : ℤ) ≤ B.card := by exact_mod_cast hAB
  have hACz : (A.card : ℤ) ≤ C.card := by exact_mod_cast hAC
  have hdA : (A'.card : ℤ) ≥ trioR A' B C' + 3 + delta (trioR A' B C') A' B C' := by
    by_cases hbig : (A'.card : ℤ) ≥ trioR A' B C' + 4
    · have := delta_le_one'' (trioR A' B C') A' B C'; omega
    · have h0 : delta (trioR A' B C') A' B C' = 0 := by
        unfold delta
        rw [if_neg]
        rintro (⟨-, ht | ht⟩ | ⟨-, -, hB4, hC4⟩)
        · have := card_translate ht; push_cast at hcA hcC; omega
        · have := card_translate ht; push_cast at hcA hcC; omega
        · push_cast at hcA hcC; omega
      push_cast at hcA hcC; omega
  have hadm : Admissible A' B C' :=
    ⟨card_pos.1 (by push_cast at hcA; omega), hBne, hCne.mono subset_union_left, hav', hdA,
      by have := delta_le_one'' (trioR A' B C') B A' C'; push_cast at hcA hcC; omega,
      by have := delta_le_one'' (trioR A' B C') C' A' B; push_cast at hcA hcC; omega⟩
  have hsol : Solved (trioR A' B C') A' B C' := by
    by_contra hns'
    have hsq := h.greatest A' B C' ⟨hadm, hns'⟩ hr'
    unfold squares at hsq
    rw [hcA, hcC] at hsq
    push_cast at hsq
    nlinarith
  obtain ⟨d, hd, -, hB', hC'⟩ := hsol
  have hBL := card_le_of_coveredBy hB'
  have h1 : DiamLE d B (B.card + trioR A' B C').toNat := by
    unfold DiamLE; exact coveredBy_mono hB' le_rfl (by omega)
  have h2 : DiamLE d C (C'.card + trioR A' B C').toNat := by
    unfold DiamLE; exact coveredBy_mono hC' subset_union_left (by omega)
  have := hD p A B C h d hd _ _ h1 h2
  have hp : (p : ℤ) = trioR A B C + A.card + B.card + C.card := by unfold trioR; ring
  push_cast at hcA hcC
  omega

end BridgePlan.Triple3
