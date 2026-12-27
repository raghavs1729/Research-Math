import P.Curve.OnePoleCount

/-!
# Curve/OnePoleCount0 — block C, variant with the point `n = 0` (`T = 1`) among the possible poles

The Lean grid has `det G = 0` also at `T = 1` (row exponent `j` instead of the paper's `j − 1`), so `T = 1 = ζ^Q` is
moved from `c` to `h`: `hPoly0 Q m = (X − ζ^Q) ∏_{s=1}^{m} (X − ζ^s)`, `cPoly0 Q m = ∏_{n=m+1}^{Q−1} (X − ζ^n)`,
`N = Q − 1 − m`. For `m = ⌊aQ⌋`, `a ≤ 1/3`, `12 ≤ Q`: `(1 − 5/12) Q ≤ N`.
-/

open Polynomial

noncomputable section

namespace CirclePlan.Curve

/-- `(X − ζ^Q) ∏_{s=1}^{m} (X − ζ^s)` -/
def hPoly0 (Q m : ℕ) : ℂ[X] := hPoly Q m * (X - C (zetaQ Q ^ Q))

/-- `∏_{n=m+1}^{Q−1} (X − ζ^n)` -/
def cPoly0 (Q m : ℕ) : ℂ[X] := ∏ n ∈ Finset.Ioc m (Q - 1), (X - C (zetaQ Q ^ n))

theorem hPoly0_mul_cPoly0 {Q m : ℕ} (hQ : 0 < Q) (hm : m < Q) : hPoly0 Q m * cPoly0 Q m = X ^ Q - 1 := by
  have h1 : cPoly Q m = cPoly0 Q m * (X - C (zetaQ Q ^ Q)) := by
    rw [cPoly, cPoly0, ← Finset.prod_Ioc_consecutive _ (show m ≤ Q - 1 by omega) (Nat.sub_le Q 1)]
    congr 1
    have : Finset.Ioc (Q - 1) Q = {Q} := by
      ext x; simp only [Finset.mem_Ioc, Finset.mem_singleton]; omega
    rw [this, Finset.prod_singleton]
  rw [← hPoly_mul_cPoly hQ hm.le, h1, hPoly0]
  ring

theorem cPoly0_eval {Q m : ℕ} (s : ℕ) (hs : s < Q - 1 - m) :
    (cPoly0 Q m).eval (zetaQ Q ^ (m + 1 + s)) = 0 := by
  rw [cPoly0, eval_prod]
  refine Finset.prod_eq_zero (i := m + 1 + s) (Finset.mem_Ioc.2 ⟨by omega, by omega⟩) ?_
  simp

/-- **block C, variant**: `h = hPoly0`, `c = cPoly0`, `a' = 5/12` -/
theorem onePole_count0 {Q : ℕ} (hQ : 12 ≤ Q) {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1 / 3) :
    ∃ (h c : ℂ[X]) (s₀ N : ℕ), h = hPoly0 Q ⌊a * Q⌋₊ ∧ c = cPoly0 Q ⌊a * Q⌋₊ ∧
      h * c = X ^ Q - 1 ∧ (1 - (5 / 12 : ℝ)) * Q ≤ N ∧
      ∀ s < N, c.eval (Complex.exp (2 * Real.pi * Complex.I / Q) ^ (s₀ + s)) = 0 := by
  have hQ0 : (0 : ℝ) ≤ Q := Nat.cast_nonneg Q
  have hQ12 : (12 : ℝ) ≤ Q := by exact_mod_cast hQ
  have h1 : (⌊a * Q⌋₊ : ℝ) ≤ a * Q := Nat.floor_le (mul_nonneg ha0 hQ0)
  have h2 : ⌊a * Q⌋₊ + 1 ≤ Q := by
    have : (⌊a * Q⌋₊ : ℝ) + 1 ≤ Q := by nlinarith
    exact_mod_cast this
  refine ⟨_, _, ⌊a * Q⌋₊ + 1, Q - 1 - ⌊a * Q⌋₊, rfl, rfl, hPoly0_mul_cPoly0 (by omega) (by omega), ?_,
    fun s hs => cPoly0_eval s hs⟩
  have h3 : ((Q - 1 - ⌊a * Q⌋₊ : ℕ) : ℝ) = (Q : ℝ) - 1 - ⌊a * Q⌋₊ := by
    rw [Nat.sub_sub, Nat.cast_sub (by omega)]; push_cast; ring
  rw [h3]
  nlinarith

end CirclePlan.Curve

#print axioms CirclePlan.Curve.onePole_count0
