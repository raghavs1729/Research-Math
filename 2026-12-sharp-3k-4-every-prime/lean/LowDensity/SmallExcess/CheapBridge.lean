/-
The pair/trio bridge at a fixed prime (smallexcess/notes/lean-plan.md, step 1).

* `solved_of_pair` (pair ⇒ trio, excess-restricted): if Conjecture 1.2 holds at `p` for all pairs
  of excess `≤ k`, every admissible trio with `trioR ≤ k` is solved.  For an admissible trio sort
  `|A| ≥ |B|`, put `C* = negCompl A B ⊇ C` and `r* = excess A B ≤ r`; `Hyp A B` holds (if `r* < r`
  the size conditions have a unit to spare, if `r* = r` then `C* = C`), and `Concl A B` solves
  the trio since `|C*| + r* + 1 = |C| + r + 1`.
* `concl_of_trio` (trio ⇒ pair, excess-restricted, at a fixed prime): the argument of
  `lowDensityTarget_of_trio` (Trio.lean) with the density condition replaced by `excess ≤ k`.
* `trio_of_conjecture12 : Conjecture12 p → ∀ A B C, Admissible A B C → Solved (trioR A B C) A B C`
  and `conjecture12_iff_trioConjecture : Conjecture12 p ↔ TrioConjecture p`.
-/
import LowDensity.Extremal

open Finset
open scoped Pointwise

namespace LowDensity.SmallExcess

variable {p : ℕ} [Fact p.Prime]

theorem coveredBy_mono {d : ZMod p} {L L' : ℤ} {X Y : Finset (ZMod p)} (hL : L ≤ L')
    (hYX : Y ⊆ X) (h : CoveredBy d L X) : CoveredBy d L' Y := by
  obtain ⟨a, n, hn, hX⟩ := h
  exact ⟨a, n, hn.trans hL, hYX.trans hX⟩

theorem subset_negCompl {A B C : Finset (ZMod p)} (hav : Avoids A B C) : C ⊆ negCompl A B := by
  intro c hc
  unfold negCompl
  rw [Finset.mem_image]
  refine ⟨-c, ?_, neg_neg c⟩
  rw [Finset.mem_compl]
  intro hx
  obtain ⟨a, ha, b, hb, e⟩ := Finset.mem_add.mp hx
  exact hav a ha b hb c hc (by linear_combination e)

theorem solved_of_pair_aux {k : ℤ}
    (H : ∀ A B : Finset (ZMod p), Hyp A B → excess A B ≤ k → Concl A B)
    {A B C : Finset (ZMod p)} (hadm : Admissible A B C) (hk : trioR A B C ≤ k)
    (hle : B.card ≤ A.card) : Solved (trioR A B C) A B C := by
  obtain ⟨hA, hB, hC, hav, cA, cB, cC⟩ := hadm
  have hsub := subset_negCompl hav
  have hcn := card_negCompl A B
  have hCle : C.card ≤ (negCompl A B).card := Finset.card_le_card hsub
  have hr : trioR A B C = (p : ℤ) - A.card - B.card - C.card := rfl
  have hex : excess A B = ((A + B).card : ℤ) - A.card - B.card := rfl
  have hrs : excess A B ≤ trioR A B C := by omega
  have hne : A + B ≠ Finset.univ := by
    obtain ⟨c, hc⟩ := hC
    intro hu
    have := hsub hc
    unfold negCompl at this
    rw [hu] at this
    simp at this
  have dB0 := delta_nonneg (trioR A B C) B A C
  have dC0 := delta_nonneg (trioR A B C) C A B
  have dB1 := delta_le_one (excess A B) B A (negCompl A B)
  have dC1 := delta_le_one (excess A B) (negCompl A B) A B
  have hyp : Hyp A B := by
    refine ⟨hA, hB, hne, hle, ?_, ?_⟩
    · rcases lt_or_eq_of_le hrs with hlt | heq
      · omega
      · have hCeq : C = negCompl A B := Finset.eq_of_subset_of_card_le hsub (by omega)
        rw [← hCeq, heq]
        omega
    · rcases lt_or_eq_of_le hrs with hlt | heq
      · omega
      · have hCeq : C = negCompl A B := Finset.eq_of_subset_of_card_le hsub (by omega)
        have hcc : (C.card : ℤ) = (negCompl A B).card := by rw [← hCeq]
        rw [← hCeq, heq]
        omega
  obtain ⟨d, hd, hcA, hcB, hcC⟩ := H A B hyp (hrs.trans hk)
  exact ⟨d, hd, coveredBy_mono (by omega) subset_rfl hcA, coveredBy_mono (by omega) subset_rfl hcB,
    coveredBy_mono (by omega) hsub hcC⟩

/-- Pair form ⇒ trio form at the prime `p`, restricted to excess `≤ k`. -/
theorem solved_of_pair {k : ℤ}
    (H : ∀ A B : Finset (ZMod p), Hyp A B → excess A B ≤ k → Concl A B)
    (A B C : Finset (ZMod p)) (hadm : Admissible A B C) (hk : trioR A B C ≤ k) :
    Solved (trioR A B C) A B C := by
  rcases le_total B.card A.card with hle | hle
  · exact solved_of_pair_aux H hadm hk hle
  · have hr : trioR B A C = trioR A B C := by unfold trioR; ring
    have hs := solved_of_pair_aux H hadm.swap (by rw [hr]; exact hk) hle
    rw [hr] at hs
    obtain ⟨d, hd, hB, hA, hC⟩ := hs
    exact ⟨d, hd, hA, hB, hC⟩

/-- TARGET 8: Conjecture 1.2 at `p` implies the trio form at `p`. -/
theorem trio_of_conjecture12 :
    Conjecture12 p → ∀ A B C : Finset (ZMod p), Admissible A B C → Solved (trioR A B C) A B C := by
  intro H A B C hadm
  have hr0 : trioR A B C ≤ trioR A B C := le_rfl
  exact solved_of_pair (k := trioR A B C) (fun A' B' hyp _ => H A' B' hyp) A B C hadm hr0

/-- Trio form ⇒ pair form at the prime `p`, restricted to excess `≤ k` (the argument of
`lowDensityTarget_of_trio` at a single prime). -/
theorem concl_of_trio {k : ℤ}
    (H : ∀ A B C : Finset (ZMod p), Admissible A B C → trioR A B C ≤ k →
      Solved (trioR A B C) A B C)
    (A B : Finset (ZMod p)) (hyp : Hyp A B) (hk : excess A B ≤ k) : Concl A B := by
  obtain ⟨hA, hB, hne, hle, h1, h2⟩ := hyp
  have hcard := card_negCompl A B
  have hr : trioR A B (negCompl A B) = excess A B := by
    unfold trioR excess; rw [hcard]; ring
  have hCne : (negCompl A B).Nonempty := by
    unfold negCompl
    apply Finset.Nonempty.image
    by_contra hc
    rw [Finset.not_nonempty_iff_eq_empty, Finset.compl_eq_empty_iff] at hc
    exact hne hc
  have hav : Avoids A B (negCompl A B) := by
    intro a ha b hb c hc h0
    unfold negCompl at hc
    rw [Finset.mem_image] at hc
    obtain ⟨x, hx, rfl⟩ := hc
    rw [Finset.mem_compl] at hx
    apply hx
    have : a + b = x := by linear_combination h0
    rw [← this]
    exact Finset.add_mem_add ha hb
  have hle' : (B.card : ℤ) ≤ A.card := by exact_mod_cast hle
  have hBge : (B.card : ℤ) ≥ excess A B + 3 + delta (excess A B) B A (negCompl A B) := by
    have : excess A B = ((A + B).card : ℤ) - A.card - B.card := rfl
    linarith
  have hCge : ((negCompl A B).card : ℤ) ≥
      excess A B + 3 + delta (excess A B) (negCompl A B) A B := by
    rw [hcard]; linarith
  have hAge : (A.card : ℤ) ≥ excess A B + 3 + delta (excess A B) A B (negCompl A B) := by
    have hd1 := delta_le_one (excess A B) A B (negCompl A B)
    have hdB := delta_nonneg (excess A B) B A (negCompl A B)
    rcases delta_cases (excess A B) A B (negCompl A B) with h0 | ⟨hr0, ht | ht⟩ | ⟨_, _, hb4, _⟩
    · rw [h0]; linarith
    · have := delta_eq_one (r := excess A B) (X := B) (Y := A) (Z := negCompl A B)
        (Or.inl ⟨hr0, Or.inl ht.symm⟩)
      linarith
    · have := delta_eq_one (r := excess A B) (X := negCompl A B) (Y := A) (Z := B)
        (Or.inl ⟨hr0, Or.inl ht.symm⟩)
      have hc : (A.card : ℤ) = (negCompl A B).card := by exact_mod_cast ht.card_eq
      linarith
    · linarith
  have adm : Admissible A B (negCompl A B) := by
    refine ⟨hA, hB, hCne, hav, ?_, ?_, ?_⟩ <;> rw [hr] <;> assumption
  have hs := H A B (negCompl A B) adm (by rw [hr]; exact hk)
  rw [hr] at hs
  exact hs

/-- Conjecture 1.2 and its trio form are equivalent at each prime. -/
theorem conjecture12_iff_trioConjecture : Conjecture12 p ↔ TrioConjecture p := by
  constructor
  · intro H A B C hadm
    exact trio_of_conjecture12 H A B C hadm
  · intro H A B hyp
    exact concl_of_trio (k := excess A B) (fun A' B' C' hadm _ => H A' B' C' hadm) A B hyp le_rfl

/-- The excess-restricted equivalence: Conjecture 1.2 for pairs of excess `≤ k` at `p` iff the trio
form for admissible trios with `trioR ≤ k` at `p`. -/
theorem pair_iff_trio_le (k : ℤ) :
    (∀ A B : Finset (ZMod p), Hyp A B → excess A B ≤ k → Concl A B) ↔
    (∀ A B C : Finset (ZMod p), Admissible A B C → trioR A B C ≤ k →
      Solved (trioR A B C) A B C) :=
  ⟨fun H => solved_of_pair H, fun H => concl_of_trio H⟩

end LowDensity.SmallExcess

#print axioms LowDensity.SmallExcess.solved_of_pair
#print axioms LowDensity.SmallExcess.trio_of_conjecture12
#print axioms LowDensity.SmallExcess.concl_of_trio
#print axioms LowDensity.SmallExcess.conjecture12_iff_trioConjecture
#print axioms LowDensity.SmallExcess.pair_iff_trio_le
