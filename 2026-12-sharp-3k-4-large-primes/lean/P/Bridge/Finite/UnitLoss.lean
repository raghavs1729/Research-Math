import P.Bridge.FiniteStatements

/-!
# 2.3a: the loss is invariant under a common unit dilation (LARGEPRIMES l.165–168)

Given lifts `U', V'` of `U, V` and a unit `u`, multiply both lifts by a positive integer `n ≡ u`
(mod `p`): this is a lift of `uU, uV`, and both the ordinary and the modular sumset are dilated
injectively, so the loss is unchanged.
-/

open Finset
open scoped Pointwise

namespace BridgePlan.Finite

open LowDensity

variable {p : ℕ} [Fact p.Prime]

theorem image_mul_add (n : ℤ) (X Y : Finset ℤ) :
    (X + Y).image (n * ·) = X.image (n * ·) + Y.image (n * ·) :=
  image_add (AddMonoidHom.mulLeft n)

theorem image_mul_add' (u : ZMod p) (X Y : Finset (ZMod p)) :
    (X + Y).image (u * ·) = X.image (u * ·) + Y.image (u * ·) :=
  image_add (AddMonoidHom.mulLeft u)

/-- Dilating a lift by an integer representing a unit gives a lift of the dilate. -/
theorem isLift_mul {U : Finset (ZMod p)} {U' : Finset ℤ} (hU : IsLift U' U) (u : ZMod p)
    (hu : u ≠ 0) (n : ℤ) (hn : (n : ZMod p) = u) (hn0 : n ≠ 0) :
    IsLift (U'.image (n * ·)) (U.image (u * ·)) := by
  obtain ⟨h1, h2⟩ := hU
  constructor
  · rw [← h1, image_image, image_image]
    congr 1; funext z; simp [hn]
  · rw [card_image_of_injective _ (mul_right_injective₀ hn0),
      card_image_of_injective _ (mul_right_injective₀ hu), h2]

/-- **2.3a** (`loss_unit_invariant_proof`), with equality of losses. -/
theorem loss_unit_invariant_proof (U V : Finset (ZMod p)) (u : ZMod p) (hu : u ≠ 0)
    (U' V' : Finset ℤ) (hU : IsLift U' U) (hV : IsLift V' V) :
    ∃ U'' V'' : Finset ℤ, IsLift U'' (U.image (u * ·)) ∧ IsLift V'' (V.image (u * ·)) ∧
      loss U'' V'' (U.image (u * ·)) (V.image (u * ·)) ≤ loss U' V' U V := by
  set n : ℤ := ((u.val : ℕ) : ℤ)
  have hn : (n : ZMod p) = u := by simp [n]
  have hn0 : n ≠ 0 := by
    intro h; apply hu; rw [← hn, h, Int.cast_zero]
  refine ⟨U'.image (n * ·), V'.image (n * ·), isLift_mul hU u hu n hn hn0,
    isLift_mul hV u hu n hn hn0, le_of_eq ?_⟩
  unfold loss
  rw [← image_mul_add, ← image_mul_add', card_image_of_injective _ (mul_right_injective₀ hn0),
    card_image_of_injective _ (mul_right_injective₀ hu)]

end BridgePlan.Finite
