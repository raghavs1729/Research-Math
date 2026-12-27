import P.Curve.OnePoleK
import P.Curve.OnePoleVal
import P.Curve.OnePoleCount0

/-!
# Curve/OnePoleKVal — the shifted one-pole function in valuation form (block V at the quarter)

The circle's `OnePoleValAt` / `onePoleAt_of_val` (Curve/OnePoleVal.lean) with the quarter's change at `T = ∞`
(`OnePoleAtK`, Curve/OnePoleK.lean): over the places `P ≠ Ps` with `z ∉ O_P` only `T^{−k_Q} f` is asked to be
regular. Class-free (no section class, no grid): only `F`, `z`, the place and the root `T` of `T^Q = z`.

* `OnePoleValAtK z Ps a Q kQ` — the valuation form of `OnePoleAtK`;
* **`onePoleAtK_of_val`** : `OnePoleValAtK → OnePoleAtK` (for `z` transcendental, `0 < Q`);
* **`onePole_countK`** — block C at `a = 1/4` with the `m = ⌊Q/4⌋` points `ζ^n`, `n < m` (`T = 1 = ζ^0` among them):
  `h = hPoly0 Q (m − 1)`, `c = cPoly0 Q (m − 1)`, `N = Q − m ≥ (3/4) Q`.
-/

open Polynomial

noncomputable section

namespace CirclePlan.Curve

universe u

variable {F : Type u} [Field F] [Algebra ℂ F]

/-- the valuation form of `OnePoleAtK` -/
def OnePoleValAtK (z : F) (Ps : Place F) (a : ℝ) (Q kQ : ℕ) : Prop :=
  ∃ (f : AdjoinRoot (X ^ Q - C z : F[X])) (h c : ℂ[X]) (s₀ N : ℕ),
    h * c = X ^ Q - 1 ∧ (1 - a) * Q ≤ N ∧
    (∀ s < N, c.eval (Complex.exp (2 * Real.pi * Complex.I / Q) ^ (s₀ + s)) = 0) ∧
    (∀ (L : Type u) [Field L] (φ : AdjoinRoot (X ^ Q - C z : F[X]) →+* L) (V : ValuationSubring L)
        (P : Place F), (∀ x : F, φ (AdjoinRoot.of (X ^ Q - C z : F[X]) x) ∈ V ↔ x ∈ P.1) →
        (P ≠ Ps → z ∈ P.1 → φ f ∈ V) ∧
        (P ≠ Ps → z ∉ P.1 → φ (rootInv z Q ^ kQ * f) ∈ V) ∧
        (P = Ps → φ (Polynomial.aeval (AdjoinRoot.root (X ^ Q - C z : F[X])) h * f) ∈ V)) ∧
    ∃ (L : Type u) (_ : Field L) (φ : AdjoinRoot (X ^ Q - C z : F[X]) →+* L) (V : ValuationSubring L),
      (∀ x ∈ Ps.1, φ (AdjoinRoot.of (X ^ Q - C z : F[X]) x) ∈ V) ∧ φ f ∉ V

/-- **block V at the quarter**: the valuation form gives `OnePoleAtK` -/
theorem onePoleAtK_of_val {z : F} (hz : Transcendental ℂ z)
    [FiniteDimensional (IntermediateField.adjoin ℂ {z}) F] {Ps : Place F} {a : ℝ} {Q kQ : ℕ} (hQ : 0 < Q)
    (h : OnePoleValAtK z Ps a Q kQ) : OnePoleAtK z Ps a Q kQ := by
  obtain ⟨f, hh, c, s₀, N, h1, h2, h3, h4, L, _, φ, V, hV, hf⟩ := h
  refine ⟨f, hh, c, s₀, N, h1, h2, h3, fun P hP hzP => ?_, fun P hP hzP => ?_, ?_, fun hint => hf ?_⟩
  · exact isIntegral_place_of_val hz hQ P f fun L _ φ V hV => (h4 L φ V P hV).1 hP hzP
  · exact isIntegral_place_of_val hz hQ P _ fun L _ φ V hV => (h4 L φ V P hV).2.1 hP hzP
  · exact isIntegral_place_of_val hz hQ Ps _ fun L _ φ V hV => (h4 L φ V Ps hV).2.2 rfl
  · exact mem_valuationSubring_of_isIntegral (R := Ps.1) φ V (fun r => hV r.1 r.2) hint

/-- **block C at the quarter**: the `m` points `ζ^n`, `n < m`, `1 ≤ m < Q`, `m ≤ Q/4` -/
theorem onePole_countK {Q m : ℕ} (hm1 : 1 ≤ m) (hmQ : m < Q) (hm4 : (m : ℝ) ≤ Q / 4) :
    ∃ (h c : ℂ[X]) (s₀ N : ℕ), h = hPoly0 Q (m - 1) ∧ c = cPoly0 Q (m - 1) ∧
      h * c = X ^ Q - 1 ∧ (1 - (1 / 4 : ℝ)) * Q ≤ N ∧
      ∀ s < N, c.eval (Complex.exp (2 * Real.pi * Complex.I / Q) ^ (s₀ + s)) = 0 := by
  refine ⟨_, _, m - 1 + 1, Q - 1 - (m - 1), rfl, rfl, hPoly0_mul_cPoly0 (by omega) (by omega), ?_,
    fun s hs => cPoly0_eval s hs⟩
  have e : ((Q - 1 - (m - 1) : ℕ) : ℝ) = (Q : ℝ) - m := by
    rw [show Q - 1 - (m - 1) = Q - m by omega, Nat.cast_sub hmQ.le]
  rw [e]
  linarith

end CirclePlan.Curve
