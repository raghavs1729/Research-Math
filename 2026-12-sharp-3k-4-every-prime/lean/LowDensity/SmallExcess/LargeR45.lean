/-
Conjecture 1.2 for excess `≤ 4` at every prime `p ≥ 776` and for excess `≤ 5` at every prime
`p ≥ 929`, with no hypotheses.

As in `LargeR3.lean`: a failure gives an extremal failure with sorted sizes
`|A| = a ≤ |B| = b ≤ |C|` and excess `0 ≤ r' ≤ r` (`exists_extremal`, `Extremal.exists_sorted`,
`Bad.zero_le_trioR`).  For `r' ≤ 3`, `Extremal.p_lt_622` gives `p < 622`.  For `r' ∈ {4, 5}` and
`p ≥ 100`, Serra–Zémor and the overlap caps give `r' + 3 ≤ a ≤ 2r' + 4` and `b ≤ 2r' + 5`
(`Extremal.sizes_of_ge_100`: Serra–Zémor needs `|B| + C(r'+4, 2) < p`, and `2|B| ≤ p`,
`C(9, 2) = 36`), so the line `(r', a, b, T)` is in `fourierTable45` with `T ≤ 776` (`r' = 4`) or
`T ≤ 929` (`r' = 5`) (`exists_line45`, a Boolean check evaluated by the kernel), and
`Extremal.p_lt_sizes45` gives `p < T`.

The largest lines are `(4, 7, 7, 776)` and `(5, 8, 8, 929)` (FourierSizes45.lean).
-/
import LowDensity.SmallExcess.LargeR3
import LowDensity.SmallExcess.FourierSizes45

open Finset
open scoped Pointwise

namespace LowDensity.SmallExcess

open LowDensity

variable {p : ℕ} [Fact p.Prime]

/-! ### The size table for `r = 4, 5` -/

/-- The largest `T` among the lines of `fourierTable45` with excess `r` (`r = 4, 5`). -/
def tmax45 (r : ℕ) : ℤ := if r = 4 then 776 else 929

/-- Boolean form of the table check: every size triple `(r, a, b)` with `r ∈ {4, 5}`,
`r + 3 ≤ a ≤ b`, `a ≤ 2r + 4`, `b ≤ 2r + 5` has a line `(r, a, b, T)` in `fourierTable45` with
`T ≤ tmax45 r`. -/
def tableCheck45 : Bool :=
  [4, 5].all fun r => (List.range 15).all fun a => (List.range 16).all fun b =>
    !(decide (r + 3 ≤ a ∧ a ≤ b ∧ a ≤ 2 * r + 4 ∧ b ≤ 2 * r + 5)) ||
      fourierTable45.any fun e =>
        decide (e.1 = (r : ℤ) ∧ e.2.1 = a ∧ e.2.2.1 = b ∧ e.2.2.2 ≤ tmax45 r)

theorem tableCheck45_eq : tableCheck45 = true := by decide +kernel

theorem exists_line45 {r a b : ℕ} (hr : r = 4 ∨ r = 5) (h1 : r + 3 ≤ a) (h2 : a ≤ b)
    (h3 : a ≤ 2 * r + 4) (h4 : b ≤ 2 * r + 5) :
    ∃ T : ℤ, ((r : ℤ), a, b, T) ∈ fourierTable45 ∧ T ≤ tmax45 r := by
  have h := tableCheck45_eq
  unfold tableCheck45 at h
  simp only [List.all_eq_true, List.mem_range] at h
  have hmem : r ∈ [4, 5] := by rcases hr with rfl | rfl <;> simp
  have h' := h r hmem a (by omega) b (by omega)
  have hc : decide (r + 3 ≤ a ∧ a ≤ b ∧ a ≤ 2 * r + 4 ∧ b ≤ 2 * r + 5) = true :=
    decide_eq_true ⟨h1, h2, h3, h4⟩
  rw [hc, Bool.not_true, Bool.false_or, List.any_eq_true] at h'
  obtain ⟨⟨r', a', b', T⟩, hm, he⟩ := h'
  simp only [decide_eq_true_eq] at he
  obtain ⟨rfl, rfl, rfl, hT⟩ := he
  exact ⟨T, hm, hT⟩

/-! ### The bounds on `p` -/

/-- An extremal failure with sorted sizes and excess `r ∈ {4, 5}` has `p < tmax45 r`. -/
theorem Extremal.p_lt_tmax45 {A B C : Finset (ZMod p)} (h : Extremal A B C)
    (hab : A.card ≤ B.card) (hbc : B.card ≤ C.card) {r : ℕ} (hr : trioR A B C = r)
    (hr45 : r = 4 ∨ r = 5) : (p : ℤ) < tmax45 r := by
  by_contra hp
  push Not at hp
  have htm : 776 ≤ tmax45 r := by rcases hr45 with rfl | rfl <;> decide
  have hr5 : r ≤ 5 := by rcases hr45 with rfl | rfl <;> norm_num
  obtain ⟨ha1, ha2, hb2⟩ := Extremal.sizes_of_ge_100 h hab hbc hr hr5 (by omega)
  obtain ⟨T, hmem, hT⟩ := exists_line45 hr45 ha1 hab ha2 hb2
  have := Extremal.p_lt_sizes45 h hab hbc hmem hr rfl rfl
  omega

/-- An extremal failure with sorted sizes and excess `≤ 4` has `p < 776`. -/
theorem Extremal.p_lt_776 {A B C : Finset (ZMod p)} (h : Extremal A B C)
    (hab : A.card ≤ B.card) (hbc : B.card ≤ C.card) (hr4 : trioR A B C ≤ 4) : p < 776 := by
  rcases le_or_gt (trioR A B C) 3 with h3 | h3
  · have := Extremal.p_lt_622 h hab hbc h3
    omega
  · have hr : trioR A B C = ((4 : ℕ) : ℤ) := by omega
    have := Extremal.p_lt_tmax45 h hab hbc hr (Or.inl rfl)
    have e : tmax45 4 = 776 := by decide
    omega

/-- An extremal failure with sorted sizes and excess `≤ 5` has `p < 929`. -/
theorem Extremal.p_lt_929 {A B C : Finset (ZMod p)} (h : Extremal A B C)
    (hab : A.card ≤ B.card) (hbc : B.card ≤ C.card) (hr5 : trioR A B C ≤ 5) : p < 929 := by
  rcases le_or_gt (trioR A B C) 4 with h4 | h4
  · have := Extremal.p_lt_776 h hab hbc h4
    omega
  · have hr : trioR A B C = ((5 : ℕ) : ℤ) := by omega
    have := Extremal.p_lt_tmax45 h hab hbc hr (Or.inr rfl)
    have e : tmax45 5 = 929 := by decide
    omega

/-! ### Conjecture 1.2 for large primes -/

/-- Conjecture 1.2 for excess `≤ 4` at every prime `p ≥ 776`. -/
theorem excess_le_four_ge : ∀ (p : ℕ) [Fact p.Prime] (A B : Finset (ZMod p)),
    Hyp A B → excess A B ≤ 4 → 776 ≤ p → Concl A B := by
  intro p _ A B hyp hk hp
  refine concl_of_trio (k := 4) (fun A' B' C' hadm hk' => ?_) A B hyp hk
  by_contra hns
  obtain ⟨A₁, B₁, C₁, hext, hle⟩ := exists_extremal (⟨hadm, hns⟩ : Bad A' B' C')
  obtain ⟨A₂, B₂, C₂, hext', hr, h1, h2⟩ := hext.exists_sorted
  have := Extremal.p_lt_776 hext' h1 h2 (by rw [hr]; exact hle.trans hk')
  omega

/-- Conjecture 1.2 for excess `≤ 5` at every prime `p ≥ 929`. -/
theorem excess_le_five_ge : ∀ (p : ℕ) [Fact p.Prime] (A B : Finset (ZMod p)),
    Hyp A B → excess A B ≤ 5 → 929 ≤ p → Concl A B := by
  intro p _ A B hyp hk hp
  refine concl_of_trio (k := 5) (fun A' B' C' hadm hk' => ?_) A B hyp hk
  by_contra hns
  obtain ⟨A₁, B₁, C₁, hext, hle⟩ := exists_extremal (⟨hadm, hns⟩ : Bad A' B' C')
  obtain ⟨A₂, B₂, C₂, hext', hr, h1, h2⟩ := hext.exists_sorted
  have := Extremal.p_lt_929 hext' h1 h2 (by rw [hr]; exact hle.trans hk')
  omega

end LowDensity.SmallExcess

#print axioms LowDensity.SmallExcess.exists_line45
#print axioms LowDensity.SmallExcess.Extremal.p_lt_tmax45
#print axioms LowDensity.SmallExcess.Extremal.p_lt_776
#print axioms LowDensity.SmallExcess.Extremal.p_lt_929
#print axioms LowDensity.SmallExcess.excess_le_four_ge
#print axioms LowDensity.SmallExcess.excess_le_five_ge
