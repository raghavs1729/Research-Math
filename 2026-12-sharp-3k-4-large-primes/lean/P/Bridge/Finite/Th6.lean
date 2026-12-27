import P.Bridge.Finite.Th5
import P.Bridge.Finite.UnitLoss
import P.Bridge.Finite.SpNorm

/-!
# THRESHOLD: minimizing lifts and the affine normalization

* `exists_min_lift`: among the lifts of `(X, Y)` one has least loss (losses are nonnegative
  integers), at most that of a given lift;
* `isLift_translate`, `loss_translate`: translating lifts by integers representing `t, t'`;
* `min_transfer`: a minimizing lift of `(X, Y)` has loss at most that of every lift of
  `(u⁻¹(X − t), u⁻¹(Y − t'))` (dilate by `u` with `loss_unit_invariant`, then translate back).
-/

open Finset
open scoped Pointwise

namespace BridgePlan.Finite

open LowDensity

set_option linter.unusedSectionVars false

variable {p : ℕ} [Fact p.Prime]

theorem loss_nonneg {X Y : Finset (ZMod p)} {U V : Finset ℤ} (hU : IsLift U X) (hV : IsLift V Y) :
    0 ≤ loss U V X Y := by
  unfold loss
  rw [← image_cast_add hU hV]
  have := card_image_le (s := U + V) (f := fun z : ℤ => (z : ZMod p))
  omega

/-- **A minimizing lift exists.** -/
theorem exists_min_lift {X Y : Finset (ZMod p)} {U' V' : Finset ℤ} (hU : IsLift U' X)
    (hV : IsLift V' Y) :
    ∃ U0 V0 : Finset ℤ, IsLift U0 X ∧ IsLift V0 Y ∧ loss U0 V0 X Y ≤ loss U' V' X Y ∧
      ∀ U V : Finset ℤ, IsLift U X → IsLift V Y → loss U0 V0 X Y ≤ loss U V X Y := by
  classical
  have hex : ∃ n : ℕ, ∃ U V : Finset ℤ, IsLift U X ∧ IsLift V Y ∧ loss U V X Y = n :=
    ⟨(loss U' V' X Y).toNat, U', V', hU, hV, (Int.toNat_of_nonneg (loss_nonneg hU hV)).symm⟩
  obtain ⟨U0, V0, hU0, hV0, he⟩ := Nat.find_spec hex
  refine ⟨U0, V0, hU0, hV0, ?_, fun U V hU1 hV1 => ?_⟩
  · have := Nat.find_min' hex ⟨U', V', hU, hV, (Int.toNat_of_nonneg (loss_nonneg hU hV)).symm⟩
    rw [he]
    have h2 := Int.toNat_of_nonneg (loss_nonneg hU hV)
    omega
  · have := Nat.find_min' hex ⟨U, V, hU1, hV1, (Int.toNat_of_nonneg (loss_nonneg hU1 hV1)).symm⟩
    rw [he]
    have h2 := Int.toNat_of_nonneg (loss_nonneg hU1 hV1)
    omega

theorem isLift_translate {U : Finset ℤ} {S : Finset (ZMod p)} (hU : IsLift U S) (τ : ℤ) :
    IsLift (U.image (· + τ)) (S.image (· + (τ : ZMod p))) := by
  obtain ⟨h1, h2⟩ := hU
  constructor
  · rw [← h1, image_image, image_image]
    congr 1; funext z; simp
  · rw [card_image_of_injective _ (add_left_injective τ), card_image_of_injective _
      (add_left_injective _)]
    exact h2

theorem image_add_translate {α : Type*} [AddCommGroup α] [DecidableEq α] (U V : Finset α) (s t : α) :
    U.image (· + s) + V.image (· + t) = (U + V).image (· + (s + t)) := by
  ext z; simp only [mem_add, mem_image]
  constructor
  · rintro ⟨_, ⟨x, hx, rfl⟩, _, ⟨y, hy, rfl⟩, rfl⟩
    exact ⟨x + y, ⟨x, hx, y, hy, rfl⟩, by abel⟩
  · rintro ⟨_, ⟨x, hx, y, hy, rfl⟩, rfl⟩
    exact ⟨_, ⟨x, hx, rfl⟩, _, ⟨y, hy, rfl⟩, by abel⟩

theorem loss_translate (U V : Finset ℤ) (X Y : Finset (ZMod p)) (τ τ' : ℤ) :
    loss (U.image (· + τ)) (V.image (· + τ')) (X.image (· + (τ : ZMod p)))
      (Y.image (· + (τ' : ZMod p))) = loss U V X Y := by
  unfold loss
  rw [image_add_translate, image_add_translate, card_image_of_injective _ (add_left_injective _),
    card_image_of_injective _ (add_left_injective _)]

theorem aff_back (X : Finset (ZMod p)) {u : ZMod p} (hu : u ≠ 0) (t : ZMod p) :
    ((X.image (aff u t)).image (u * ·)).image (· + t) = X := by
  rw [image_image, image_image]
  have : (((· + t) ∘ (u * ·)) ∘ aff u t) = id := by
    funext x; simp only [Function.comp, aff, id]; field_simp; ring
  rw [this, image_id]

/-- **Minimality survives the affine normalization.** -/
theorem min_transfer {X Y : Finset (ZMod p)} {e : ℤ}
    (hmin : ∀ U V : Finset ℤ, IsLift U X → IsLift V Y → e ≤ loss U V X Y)
    {u : ZMod p} (hu : u ≠ 0) (t t' : ZMod p) :
    ∀ U V : Finset ℤ, IsLift U (X.image (aff u t)) → IsLift V (Y.image (aff u t')) →
      e ≤ loss U V (X.image (aff u t)) (Y.image (aff u t')) := by
  intro U V hU hV
  obtain ⟨U'', V'', hU'', hV'', hle⟩ := loss_unit_invariant_proof _ _ u hu U V hU hV
  set τ : ℤ := ((t.val : ℕ) : ℤ)
  set τ' : ℤ := ((t'.val : ℕ) : ℤ)
  have hτ : (τ : ZMod p) = t := by simp [τ]
  have hτ' : (τ' : ZMod p) = t' := by simp [τ']
  have h1 := isLift_translate hU'' τ
  have h2 := isLift_translate hV'' τ'
  rw [hτ, aff_back X hu t] at h1
  rw [hτ', aff_back Y hu t'] at h2
  have h3 := hmin _ _ h1 h2
  have h4 := loss_translate U'' V'' ((X.image (aff u t)).image (u * ·))
    ((Y.image (aff u t')).image (u * ·)) τ τ'
  rw [hτ, hτ', aff_back X hu t, aff_back Y hu t'] at h4
  omega

end BridgePlan.Finite
