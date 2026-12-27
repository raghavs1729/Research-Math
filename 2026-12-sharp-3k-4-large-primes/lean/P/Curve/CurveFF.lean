import P.Curve.FundEq
import P.Poly.PowerCover

/-!
# The named hypothesis `CurveFunctionField` of B4.13, discharged

Every field `F` finite over `ℂ(z)`, `z` transcendental, carries the structure `CurveFunctionField F (Place F)`
(`P/Poly/CurveModel.lean`), with point set the places of `F` and divisor `P ↦ ord_P`. So the curve part of
B4.13 (`CurveFunctionField.power_cover`, `power_cover_of_run`) holds with no curve hypothesis:
`power_cover_of_run'` below.
-/

open IntermediateField Finset

namespace CirclePlan.Curve

universe u

variable {F : Type u} [Field F] [Algebra ℂ F] {z : F} (hz : Transcendental ℂ z) [FiniteDimensional ℂ⟮z⟯ F]

/-- **`CurveFunctionField` discharged**: the curve structure on the places of `F` -/
noncomputable def curveFunctionField : CirclePlan.Poly.CurveFunctionField F (Place F) :=
  (functionFieldPlaces hz).toCurve

theorem curveFunctionField_divisor {f : F} (hf : f ≠ 0) (P : Place F) :
    (curveFunctionField hz).divisor f P = P.ord f :=
  (functionFieldPlaces hz).divisor_apply hf P

include hz in
/-- every function field of one variable over `ℂ` is a `CurveFunctionField` -/
theorem nonempty_curveFunctionField :
    Nonempty (CirclePlan.Poly.CurveFunctionField F (Place F)) := ⟨curveFunctionField hz⟩

/-- **B4.13, curve part, without the curve hypothesis** (`CurveFunctionField.power_cover_of_run` for the
places of `F`) -/
theorem power_cover_of_run' [DecidableEq F] [DecidableEq (Place F)] {w₀ : F} (hw₀ : ∀ c : ℂ, w₀ ≠ algebraMap ℂ F c) (Ps : Place F)
    (hPs : 0 < (curveFunctionField hz).divisor (w₀ - 1) Ps) {a : ℝ} (ha : a < 1 / 2)
    (hfam : ∀ Q₀ : ℕ, ∃ Q : ℕ, Q₀ ≤ Q ∧ 0 < Q ∧ ∃ f : ℕ → F,
      (∀ k < Q, f k ≠ 0 → ∀ P, 0 ≤ (curveFunctionField hz).divisor (f k) P + (if P = Ps then 1 else 0) +
        ⌊(k : ℝ) / Q * (curveFunctionField hz).divisor w₀ P⌋) ∧
      ∃ R : Polynomial ℂ, R ≠ 0 ∧ (∀ k ∈ R.support, k < Q) ∧ (∀ k ∈ R.support, f k ≠ 0) ∧
        ∃ s₀ N : ℕ, (1 - a) * Q ≤ N ∧
          ∀ s < N, R.eval (Complex.exp (2 * Real.pi * Complex.I / Q) ^ (s₀ + s)) = 0) :
    ∃ w : F, IntermediateField.adjoin ℂ {w} = ⊤ ∧
      w₀ = w ^ (((curveFunctionField hz).divisor w₀).sum fun _ n => n.toNat) ∧
      0 < (curveFunctionField hz).divisor (w - 1) Ps :=
  (curveFunctionField hz).power_cover_of_run hw₀ Ps hPs ha hfam

end CirclePlan.Curve
