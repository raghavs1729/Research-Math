/-
Conjecture 1.2 for excess `≤ 3` at every prime `p ≥ 622`, with no hypotheses.

A failure gives an extremal failure with sorted sizes `|A| = a ≤ |B| = b ≤ |C|` and excess
`0 ≤ r ≤ 3` (`exists_extremal`, `Extremal.exists_sorted`, `Bad.zero_le_trioR`).  For `p` large
compared with `|B|` (here `|B| + C(r+4, 2) < p`), Serra–Zémor (`serra_zemor`) gives directions in
which `A` and `B` have at most `r + 2` runs, and the overlap caps (`Extremal.ov_le_smallest`,
`Extremal.ov_le_second`) then give `a ≤ 2r + 4` and `b ≤ 2r + 5` (`Extremal.sizes_of_large`; for
`r ≤ 5` and `p ≥ 100` this applies since `2|B| ≤ p` and `C(9, 2) = 36`, `Extremal.sizes_of_ge_100`).
Every such `(r, a, b)` has a line `(r, a, b, T)` in `fourierTable` with `T ≤ 622` (`exists_line3`,
a Boolean check evaluated by the kernel), so `p < T ≤ 622` (`Extremal.p_lt_sizes`), a
contradiction.  The pair form follows from the trio form restricted to `trioR ≤ 3`
(`concl_of_trio`).

The file imports only what it uses (not `Reduction.lean`): Lake copies the import warnings of
the dependencies into each `.trace` file, and the copies multiply with each import layer.
-/
import LowDensity.SmallExcess.FourierSizes
import LowDensity.SmallExcess.SerraZemor
import LowDensity.SmallExcess.CheapOverlap
import LowDensity.SmallExcess.CheapBridge

open Finset
open scoped Pointwise

namespace LowDensity.SmallExcess

open LowDensity

variable {p : ℕ} [Fact p.Prime]

/-! ### Size bounds -/

/-- Size bounds for an extremal failure with sorted sizes and excess `r`, when `p` is large
compared with the middle size: `r + 3 ≤ a ≤ 2r + 4` and `b ≤ 2r + 5`. -/
theorem Extremal.sizes_of_large {A B C : Finset (ZMod p)} (h : Extremal A B C)
    (hab : A.card ≤ B.card) (hbc : B.card ≤ C.card) {r : ℕ} (hr : trioR A B C = r)
    (hp : B.card + (r + 4).choose 2 < p) :
    r + 3 ≤ A.card ∧ A.card ≤ 2 * r + 4 ∧ B.card ≤ 2 * r + 5 := by
  have P : Prop211 p := prop211_of_published' (prop211Published_of_int intThreeKFour)
  obtain ⟨hAne, hBne, hCne, hav, cA, cB, cC⟩ := h.bad.1
  have dA := delta_nonneg (trioR A B C) A B C
  have dC := delta_nonneg (trioR A B C) C A B
  have hrdef : trioR A B C = (p : ℤ) - A.card - B.card - C.card := rfl
  have hcard := h.card_add
  have hac : A.card ≤ C.card := hab.trans hbc
  have ha_ge : r + 3 ≤ A.card := by omega
  -- a direction with at most `r + 2` runs of `A`
  obtain ⟨d, hd, hrunsA⟩ := serra_zemor r A B (by omega) (by omega) (by omega) (by omega)
    (by omega)
  have hovA := Extremal.ov_le_smallest h P hab hac d hd
  have eA := ov_add_runs A d
  rw [hr] at hovA
  -- a direction with at most `r + 2` runs of `B`
  obtain ⟨d', hd', hrunsB⟩ := serra_zemor r B A (by omega) (by omega) (by omega)
    (by rw [add_comm B A]; omega) (by rw [add_comm B A]; omega)
  have hovB := Extremal.ov_le_second h P hab hbc d' hd'
  have eB := ov_add_runs B d'
  rw [hr] at hovB
  exact ⟨ha_ge, by omega, by omega⟩

/-- An extremal failure with sorted sizes has `2 |B| ≤ p`. -/
theorem Extremal.two_mul_card_le {A B C : Finset (ZMod p)} (h : Extremal A B C)
    (hbc : B.card ≤ C.card) : 2 * B.card ≤ p := by
  have hr0 : 0 ≤ trioR A B C := h.bad.zero_le_trioR
  have hrdef : trioR A B C = (p : ℤ) - A.card - B.card - C.card := rfl
  omega

/-- `C(r+4, 2) ≤ 36` for `r ≤ 5`. -/
theorem choose_le_36 {r : ℕ} (hr : r ≤ 5) : (r + 4).choose 2 ≤ 36 := by
  interval_cases r <;> decide

/-- Size bounds for an extremal failure with sorted sizes and excess `r ≤ 5` at a prime
`p ≥ 100`: `r + 3 ≤ a ≤ 2r + 4` and `b ≤ 2r + 5`. -/
theorem Extremal.sizes_of_ge_100 {A B C : Finset (ZMod p)} (h : Extremal A B C)
    (hab : A.card ≤ B.card) (hbc : B.card ≤ C.card) {r : ℕ} (hr : trioR A B C = r)
    (hr5 : r ≤ 5) (hp : 100 ≤ p) :
    r + 3 ≤ A.card ∧ A.card ≤ 2 * r + 4 ∧ B.card ≤ 2 * r + 5 := by
  have hch := choose_le_36 hr5
  have h2B := Extremal.two_mul_card_le h hbc
  exact Extremal.sizes_of_large h hab hbc hr (by omega)

/-! ### The size table for `r ≤ 3` -/

/-- Boolean form of the table check: every size triple `(r, a, b)` with `r ≤ 3`,
`r + 3 ≤ a ≤ b`, `a ≤ 2r + 4`, `b ≤ 2r + 5` has a line `(r, a, b, T)` in `fourierTable` with
`T ≤ 622`. -/
def tableCheck3 : Bool :=
  (List.range 4).all fun r => (List.range 11).all fun a => (List.range 12).all fun b =>
    !(decide (r + 3 ≤ a ∧ a ≤ b ∧ a ≤ 2 * r + 4 ∧ b ≤ 2 * r + 5)) ||
      fourierTable.any fun e =>
        decide (e.1 = (r : ℤ) ∧ e.2.1 = a ∧ e.2.2.1 = b ∧ e.2.2.2 ≤ 622)

theorem tableCheck3_eq : tableCheck3 = true := by decide +kernel

theorem exists_line3 {r a b : ℕ} (hr : r ≤ 3) (h1 : r + 3 ≤ a) (h2 : a ≤ b)
    (h3 : a ≤ 2 * r + 4) (h4 : b ≤ 2 * r + 5) :
    ∃ T : ℤ, ((r : ℤ), a, b, T) ∈ fourierTable ∧ T ≤ 622 := by
  have h := tableCheck3_eq
  unfold tableCheck3 at h
  simp only [List.all_eq_true, List.mem_range] at h
  have h' := h r (by omega) a (by omega) b (by omega)
  have hc : decide (r + 3 ≤ a ∧ a ≤ b ∧ a ≤ 2 * r + 4 ∧ b ≤ 2 * r + 5) = true :=
    decide_eq_true ⟨h1, h2, h3, h4⟩
  rw [hc, Bool.not_true, Bool.false_or, List.any_eq_true] at h'
  obtain ⟨⟨r', a', b', T⟩, hm, he⟩ := h'
  simp only [decide_eq_true_eq] at he
  obtain ⟨rfl, rfl, rfl, hT⟩ := he
  exact ⟨T, hm, hT⟩

/-! ### Conjecture 1.2 for excess `≤ 3` and `p ≥ 622` -/

/-- An extremal failure with sorted sizes and excess `≤ 3` has `p < 622`. -/
theorem Extremal.p_lt_622 {A B C : Finset (ZMod p)} (h : Extremal A B C)
    (hab : A.card ≤ B.card) (hbc : B.card ≤ C.card) (hr3 : trioR A B C ≤ 3) : p < 622 := by
  by_contra hp
  push Not at hp
  have hr0 : 0 ≤ trioR A B C := h.bad.zero_le_trioR
  obtain ⟨r, hr⟩ : ∃ r : ℕ, trioR A B C = r :=
    ⟨(trioR A B C).toNat, (Int.toNat_of_nonneg hr0).symm⟩
  have hr3' : r ≤ 3 := by omega
  obtain ⟨ha1, ha2, hb2⟩ := Extremal.sizes_of_ge_100 h hab hbc hr (by omega) (by omega)
  obtain ⟨T, hmem, hT⟩ := exists_line3 hr3' ha1 hab ha2 hb2
  have := Extremal.p_lt_sizes h hab hbc hmem hr rfl rfl
  omega

/-- Conjecture 1.2 for excess `≤ 3` at every prime `p ≥ 622`. -/
theorem smallExcess_ge_622 : ∀ (p : ℕ) [Fact p.Prime] (A B : Finset (ZMod p)),
    Hyp A B → excess A B ≤ 3 → 622 ≤ p → Concl A B := by
  intro p _ A B hyp hk hp
  refine concl_of_trio (k := 3) (fun A' B' C' hadm hk' => ?_) A B hyp hk
  by_contra hns
  obtain ⟨A₁, B₁, C₁, hext, hle⟩ := exists_extremal (⟨hadm, hns⟩ : Bad A' B' C')
  obtain ⟨A₂, B₂, C₂, hext', hr, h1, h2⟩ := hext.exists_sorted
  have := Extremal.p_lt_622 hext' h1 h2 (by rw [hr]; exact hle.trans hk')
  omega

end LowDensity.SmallExcess

#print axioms LowDensity.SmallExcess.Extremal.sizes_of_large
#print axioms LowDensity.SmallExcess.Extremal.sizes_of_ge_100
#print axioms LowDensity.SmallExcess.exists_line3
#print axioms LowDensity.SmallExcess.Extremal.p_lt_622
#print axioms LowDensity.SmallExcess.smallExcess_ge_622
