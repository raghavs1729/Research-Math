import P.LargePrimesFinal
import P.Bridge.Extremal.Port

/-!
# Small doubling at large primes

For every sufficiently large prime `p`, suppose that a set `A` in the cyclic group of
order `p` satisfies `|A + A| ≤ 3|A| − 4` and `|A| ≤ p/4 + 1`. Then one nonzero step
gives both a progression of at most `|A + A| − |A| + 1` terms covering `A` and a
progression of `2|A| − 1` terms inside `A + A`.
-/

open Finset
open scoped Pointwise

namespace BridgePlan.Assemble

open LowDensity

/-- The two size bounds absorb both corrections, each at most one. -/
private theorem doubling_hyp {p : ℕ} [Fact p.Prime] (A : Finset (ZMod p))
    (h₂ : ((A + A).card : ℤ) ≤ 3 * A.card - 4) (h₄ : 4 * (A.card : ℤ) ≤ p + 4) :
    Hyp A A := by
  have hA : A.Nonempty := card_pos.mp (by omega)
  refine ⟨hA, hA, ?_, le_rfl, ?_, ?_⟩
  · intro h
    rw [h, card_univ, ZMod.card] at h₂
    omega
  · have := Port.delta_le_one (excess A A) A A (negCompl A A)
    omega
  · have := Port.delta_le_one (excess A A) (negCompl A A) A A
    unfold excess at *
    omega

/-- If the negative complement is covered by `c, c+d, …, c+(n−1)d`, the first
`p−n` terms starting at `−c+d` with step `d` avoid the complement. -/
private theorem inner_progression {p : ℕ} [Fact p.Prime] (A : Finset (ZMod p))
    {d : ZMod p} (hd : d ≠ 0)
    (hC : CoveredBy d ((negCompl A A).card + excess A A + 1) (negCompl A A)) :
    ∃ a : ZMod p, ∀ i : ℕ, i < 2 * A.card - 1 → a + (i : ZMod p) * d ∈ A + A := by
  obtain ⟨c, n, hn, hcov⟩ := hC
  rw [Port.card_negCompl, excess] at hn
  refine ⟨-c + d, ?_⟩
  intro i hi
  by_contra h
  have hneg : -(-c + d + (i : ZMod p) * d) ∈ negCompl A A :=
    mem_image_of_mem (fun x => -x) (mem_compl.mpr h)
  obtain ⟨j, hj, heq⟩ := mem_image.mp (hcov hneg)
  have hjn := mem_range.mp hj
  -- A collision would give a positive multiple of p strictly below p.
  have hz : ((j + i + 1 : ℕ) : ZMod p) * d = 0 := by
    push_cast
    calc
      _ = (c + (j : ZMod p) * d) + (-c + d + (i : ZMod p) * d) := by ring
      _ = 0 := add_eq_zero_iff_eq_neg.mpr heq
  have hdiv := (mul_eq_zero.mp hz).resolve_right hd
  rw [ZMod.natCast_eq_zero_iff] at hdiv
  have := Nat.le_of_dvd (by omega) hdiv
  omega

/-- The case `A = B` of the large-prime theorem, with both progressions written out. -/
theorem corollaryAA_final :
    ∃ P0 : ℕ, ∀ (p : ℕ), p.Prime → P0 ≤ p → ∀ A : Finset (ZMod p),
      ((A + A).card : ℤ) ≤ 3 * A.card - 4 → 4 * (A.card : ℤ) ≤ p + 4 →
      ∃ d : ZMod p, d ≠ 0 ∧
        (∃ (b : ZMod p) (n : ℕ), (n : ℤ) ≤ ((A + A).card : ℤ) - A.card + 1 ∧
          A ⊆ (range n).image (fun i : ℕ => b + (i : ZMod p) * d)) ∧
        ∃ a : ZMod p, ∀ i : ℕ, i < 2 * A.card - 1 → a + (i : ZMod p) * d ∈ A + A := by
  obtain ⟨P0, h⟩ := largePrimeTheorem_final
  refine ⟨P0, ?_⟩
  intro p hp hp₀ A h₂ h₄
  let : Fact p.Prime := ⟨hp⟩
  obtain ⟨d, hd, ⟨b, n, hn, hcov⟩, _, hC⟩ := h p hp hp₀ A A (doubling_hyp A h₂ h₄)
  refine ⟨d, hd, ⟨b, n, ?_, hcov⟩, inner_progression A hd hC⟩
  unfold excess at hn
  omega

example : BridgePlan.CorollaryAA := corollaryAA_final

end BridgePlan.Assemble

#print axioms BridgePlan.Assemble.corollaryAA_final
