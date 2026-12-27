import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots
import Mathlib.RingTheory.RootsOfUnity.Complex

/-!
# Curve/OnePoleCount — block C of the one-pole grid: the count (w2-a7.tex l.652–664, l.670–673)

With `ζ = e^{2πi/Q}` and `0 ≤ m ≤ Q`: `hPoly Q m = ∏_{s=1}^{m} (X - ζ^s)` (the points of `𝒮` and the band),
`cPoly Q m = ∏_{n=m+1}^{Q} (X - ζ^n)` (the points of `Ω'`). Then `hPoly * cPoly = X^Q - 1`, `cPoly` vanishes at the
`Q - m` consecutive powers `ζ^{m+1+s}`, and for `m = ⌊aQ⌋`, `0 ≤ a ≤ 1`: `(1 - a) Q ≤ Q - m`.
-/

open Polynomial

noncomputable section

namespace CirclePlan.Curve

/-- `e^{2πi/Q}` -/
def zetaQ (Q : ℕ) : ℂ := Complex.exp (2 * Real.pi * Complex.I / Q)

/-- `∏_{s=1}^{m} (X - ζ^s)` -/
def hPoly (Q m : ℕ) : ℂ[X] := ∏ s ∈ Finset.Ioc 0 m, (X - C (zetaQ Q ^ s))

/-- `∏_{n=m+1}^{Q} (X - ζ^n)` -/
def cPoly (Q m : ℕ) : ℂ[X] := ∏ n ∈ Finset.Ioc m Q, (X - C (zetaQ Q ^ n))

theorem zetaQ_primitive {Q : ℕ} (hQ : 0 < Q) : IsPrimitiveRoot (zetaQ Q) Q :=
  Complex.isPrimitiveRoot_exp Q hQ.ne'

theorem prod_Ioc_zetaQ {Q : ℕ} (hQ : 0 < Q) :
    ∏ s ∈ Finset.Ioc 0 Q, (X - C (zetaQ Q ^ s)) = (X ^ Q - 1 : ℂ[X]) := by
  classical
  have hζ := zetaQ_primitive hQ
  have hinj : Set.InjOn (fun s : ℕ => zetaQ Q ^ s) (Finset.Ioc 0 Q : Finset ℕ) := by
    have key : ∀ i j : ℕ, i ≤ j → j ≤ Q → 0 < i → zetaQ Q ^ i = zetaQ Q ^ j → i = j := by
      intro i j hij hj hi h
      have h1 : zetaQ Q ^ (j - i) = 1 := by
        have h0 : zetaQ Q ^ i ≠ 0 := pow_ne_zero _ (hζ.ne_zero hQ.ne')
        have : zetaQ Q ^ i * zetaQ Q ^ (j - i) = zetaQ Q ^ i * 1 := by
          rw [← pow_add, Nat.add_sub_cancel' hij, mul_one, h]
        exact mul_left_cancel₀ h0 this
      have h2 := (hζ.pow_eq_one_iff_dvd _).1 h1
      have h3 : j - i < Q := by omega
      have := Nat.eq_zero_of_dvd_of_lt h2 h3
      omega
    intro i hi j hj h
    rw [Finset.coe_Ioc, Set.mem_Ioc] at hi hj
    rcases le_total i j with hij | hij
    · exact key i j hij hj.2 hi.1 h
    · exact (key j i hij hi.2 hj.1 h.symm).symm
  have himg : (Finset.Ioc 0 Q).image (fun s : ℕ => zetaQ Q ^ s) = nthRootsFinset Q (1 : ℂ) := by
    refine Finset.eq_of_subset_of_card_le (fun y hy => ?_) ?_
    · obtain ⟨s, -, rfl⟩ := Finset.mem_image.1 hy
      rw [mem_nthRootsFinset hQ, ← pow_mul, mul_comm, pow_mul, hζ.pow_eq_one, one_pow]
    · rw [hζ.card_nthRootsFinset, Finset.card_image_of_injOn hinj, Nat.card_Ioc]; omega
  rw [X_pow_sub_one_eq_prod hQ hζ, ← himg, Finset.prod_image hinj]

/-- `hPoly * cPoly = X^Q - 1` -/
theorem hPoly_mul_cPoly {Q m : ℕ} (hQ : 0 < Q) (hm : m ≤ Q) : hPoly Q m * cPoly Q m = X ^ Q - 1 := by
  rw [hPoly, cPoly, Finset.prod_Ioc_consecutive _ (Nat.zero_le m) hm, prod_Ioc_zetaQ hQ]

/-- `cPoly` vanishes at `Q - m` consecutive powers of `ζ` -/
theorem cPoly_eval {Q m : ℕ} (s : ℕ) (hs : s < Q - m) : (cPoly Q m).eval (zetaQ Q ^ (m + 1 + s)) = 0 := by
  rw [cPoly, eval_prod]
  refine Finset.prod_eq_zero (i := m + 1 + s) (Finset.mem_Ioc.2 ⟨by omega, by omega⟩) ?_
  simp

/-- `(1 - a) Q ≤ Q - ⌊aQ⌋` -/
theorem count_le {Q : ℕ} {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) :
    (1 - a) * Q ≤ ((Q - ⌊a * Q⌋₊ : ℕ) : ℝ) := by
  have hQ0 : (0 : ℝ) ≤ Q := Nat.cast_nonneg Q
  have h1 : (⌊a * Q⌋₊ : ℝ) ≤ a * Q := Nat.floor_le (mul_nonneg ha0 hQ0)
  have h2 : ⌊a * Q⌋₊ ≤ Q := by
    have : (⌊a * Q⌋₊ : ℝ) ≤ Q := h1.trans (by nlinarith)
    exact_mod_cast this
  rw [Nat.cast_sub h2]
  linarith

/-- **block C**: the combinatorial part of `OnePoleAt` / `OnePoleValAt` at `m = ⌊aQ⌋` -/
theorem onePole_count {Q : ℕ} (hQ : 0 < Q) {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) :
    ∃ (h c : ℂ[X]) (s₀ N : ℕ), h = hPoly Q ⌊a * Q⌋₊ ∧ c = cPoly Q ⌊a * Q⌋₊ ∧
      h * c = X ^ Q - 1 ∧ (1 - a) * Q ≤ N ∧
      ∀ s < N, c.eval (Complex.exp (2 * Real.pi * Complex.I / Q) ^ (s₀ + s)) = 0 := by
  have h2 : ⌊a * Q⌋₊ ≤ Q := by
    have h1 : (⌊a * Q⌋₊ : ℝ) ≤ a * Q := Nat.floor_le (mul_nonneg ha0 (Nat.cast_nonneg Q))
    have : (⌊a * Q⌋₊ : ℝ) ≤ Q := h1.trans (by nlinarith [Nat.cast_nonneg (α := ℝ) Q])
    exact_mod_cast this
  exact ⟨_, _, ⌊a * Q⌋₊ + 1, Q - ⌊a * Q⌋₊, rfl, rfl, hPoly_mul_cPoly hQ h2, count_le ha0 ha1,
    fun s hs => cPoly_eval s hs⟩

end CirclePlan.Curve

#print axioms CirclePlan.Curve.onePole_count
