import P.Curve.OnePoleKFourier
import P.Curve.OnePoleKProof

/-!
# Curve/OnePoleKCover — the power cover at the quarter from the one-pole grid with shift

w3-norm.tex `prop:w3-cover` (l.169–199): if for arbitrarily large `Q` there is a one-pole function with pole order
`≤ k_Q ≤ εQ + C` over `T = ∞` (`OnePoleAtK`, `a = 1/4`), at a place `P_*` with `ord_{P_*}(z − 1) = 1`, and
`8 d ε < 1` (`d = deg z`), then `F = ℂ(w)`, `z = w^d`, `w(P_*) = 1`. From `hfamK_of_onePoleK` and `powerCoverK`.
-/

open Polynomial IntermediateField

namespace CirclePlan.Curve

/-- **the power cover at the quarter from the one-pole grid with shift** -/
theorem powerCover_of_onePoleK {F : Type} [Field F] [Algebra ℂ F] {z : F} (hz : Transcendental ℂ z)
    [FiniteDimensional ℂ⟮z⟯ F] [DecidableEq F] [DecidableEq (Place F)] (Ps : Place F)
    (hPs : Ps.ord (z - 1) = 1) (ε : ℝ) (C : ℕ) (hε : 0 < ε)
    (h8 : 8 * (((curveFunctionField hz).divisor z).sum fun _ n => n.toNat : ℕ) * ε < 1)
    (hgrid : ∀ Q₀ : ℕ, ∃ Q : ℕ, Q₀ ≤ Q ∧ 0 < Q ∧ ∃ kQ : ℕ, (kQ : ℝ) ≤ ε * Q + C ∧
      OnePoleAtK z Ps (1 / 4) Q kQ) :
    ∃ w : F, IntermediateField.adjoin ℂ {w} = ⊤ ∧
      z = w ^ (((curveFunctionField hz).divisor z).sum fun _ n => n.toNat) ∧
      0 < (curveFunctionField hz).divisor (w - 1) Ps := by
  have hz1 : z - 1 ≠ 0 := fun h0 => hz (by rw [sub_eq_zero.1 h0]; exact isAlgebraic_one)
  have hPs' : 0 < (curveFunctionField hz).divisor (z - 1) Ps := by
    rw [curveFunctionField_divisor hz hz1 Ps, hPs]; exact one_pos
  refine powerCoverK hz Ps hPs' ε C hε h8 fun Q₀ => ?_
  obtain ⟨Q, hQ, hQ0, kQ, hkQ, hop⟩ := hgrid Q₀
  obtain ⟨f, hf, hrun⟩ := hfamK_of_onePoleK hz Ps hPs hQ0 hop
  exact ⟨Q, hQ, hQ0, kQ, hkQ, f, hf, hrun⟩

end CirclePlan.Curve
