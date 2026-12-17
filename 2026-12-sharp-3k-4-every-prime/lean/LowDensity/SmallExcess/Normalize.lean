/-
Affine normalisation of trios (smallexcess/notes/lean-plan.md, step 5, "normalisation").

For `u ≠ 0` put `aff u α X = u X + α = X.image (fun x => u * x + α)`.  The map
`(A, B, C) ↦ (aff u α A, aff u β B, aff u γ C)` with `α + β + γ = 0` preserves sizes, avoidance of
`0` in `A + B + C`, translates, `delta`, `trioR`, `squares`, admissibility, solvability (difference
`d ↦ u * d`), failures, and extremality; the overlap and run counts transform as
`ov (aff u α X) (u * t) = ov X t`, `runs (aff u α X) (u * t) = runs X t`.
-/
import LowDensity.SmallExcess.Defs

open Finset
open scoped Pointwise

namespace LowDensity.SmallExcess

variable {p : ℕ} [Fact p.Prime]

/-- The affine image `u X + α`. -/
def aff (u α : ZMod p) (X : Finset (ZMod p)) : Finset (ZMod p) :=
  X.image (fun x => u * x + α)

theorem mem_aff {u α y : ZMod p} {X : Finset (ZMod p)} :
    y ∈ aff u α X ↔ ∃ x ∈ X, u * x + α = y :=
  Finset.mem_image

theorem mem_aff_of_mem {u α x : ZMod p} {X : Finset (ZMod p)} (hx : x ∈ X) :
    u * x + α ∈ aff u α X :=
  Finset.mem_image_of_mem _ hx

theorem aff_injective {u : ZMod p} (hu : u ≠ 0) (α : ZMod p) :
    Function.Injective (fun x : ZMod p => u * x + α) := by
  intro x y hxy
  exact mul_left_cancel₀ hu (add_right_cancel hxy)

theorem card_aff {u : ZMod p} (hu : u ≠ 0) (α : ZMod p) (X : Finset (ZMod p)) :
    (aff u α X).card = X.card :=
  Finset.card_image_of_injective _ (aff_injective hu α)

theorem aff_nonempty {u α : ZMod p} {X : Finset (ZMod p)} (hX : X.Nonempty) :
    (aff u α X).Nonempty :=
  hX.image _

theorem aff_aff (u α v β : ZMod p) (X : Finset (ZMod p)) :
    aff v β (aff u α X) = aff (v * u) (v * α + β) X := by
  unfold aff
  rw [Finset.image_image]
  congr 1
  funext x
  simp only [Function.comp]
  ring

theorem aff_one_zero (X : Finset (ZMod p)) : aff 1 0 X = X := by
  unfold aff
  simp

/-- The inverse affine map. -/
theorem aff_inv_aff {u : ZMod p} (hu : u ≠ 0) (α : ZMod p) (X : Finset (ZMod p)) :
    aff u⁻¹ (-(u⁻¹ * α)) (aff u α X) = X := by
  rw [aff_aff, inv_mul_cancel₀ hu, show u⁻¹ * α + -(u⁻¹ * α) = 0 by ring, aff_one_zero]

theorem aff_subset_aff {u α : ZMod p} {X Y : Finset (ZMod p)} (h : X ⊆ Y) :
    aff u α X ⊆ aff u α Y :=
  Finset.image_subset_image h

/-! ### Translates and `delta` -/

/-- Affine maps with a common dilation send translates to translates. -/
theorem isTranslate_aff {X Y : Finset (ZMod p)} (h : IsTranslate X Y) (u α β : ZMod p) :
    IsTranslate (aff u α X) (aff u β Y) := by
  obtain ⟨t, rfl⟩ := h
  refine ⟨u * t + α - β, ?_⟩
  unfold aff
  rw [Finset.image_image, Finset.image_image]
  congr 1
  funext y
  simp only [Function.comp]
  ring

theorem isTranslate_aff_iff {u : ZMod p} (hu : u ≠ 0) (α β : ZMod p) {X Y : Finset (ZMod p)} :
    IsTranslate (aff u α X) (aff u β Y) ↔ IsTranslate X Y := by
  refine ⟨fun h => ?_, fun h => isTranslate_aff h u α β⟩
  have := isTranslate_aff h u⁻¹ (-(u⁻¹ * α)) (-(u⁻¹ * β))
  rwa [aff_inv_aff hu, aff_inv_aff hu] at this

theorem delta_aff {u : ZMod p} (hu : u ≠ 0) (r : ℤ) (α β γ : ZMod p) (X Y Z : Finset (ZMod p)) :
    delta r (aff u α X) (aff u β Y) (aff u γ Z) = delta r X Y Z := by
  have key : ((0 ≤ r ∧
        (IsTranslate (aff u α X) (aff u β Y) ∨ IsTranslate (aff u α X) (aff u γ Z))) ∨
      (2 ≤ r ∧ IsTranslate (aff u β Y) (aff u γ Z) ∧ ((aff u β Y).card : ℤ) = r + 4 ∧
        ((aff u γ Z).card : ℤ) = r + 4)) ↔
      ((0 ≤ r ∧ (IsTranslate X Y ∨ IsTranslate X Z)) ∨
      (2 ≤ r ∧ IsTranslate Y Z ∧ (Y.card : ℤ) = r + 4 ∧ (Z.card : ℤ) = r + 4)) := by
    rw [isTranslate_aff_iff hu, isTranslate_aff_iff hu, isTranslate_aff_iff hu, card_aff hu,
      card_aff hu]
  unfold delta
  split_ifs with h1 h2 h2
  · rfl
  · exact absurd (key.mp h1) h2
  · exact absurd (key.mpr h2) h1
  · rfl

/-! ### Trios -/

theorem avoids_aff {u : ZMod p} (hu : u ≠ 0) {α β γ : ZMod p} (hs : α + β + γ = 0)
    {A B C : Finset (ZMod p)} (h : Avoids A B C) :
    Avoids (aff u α A) (aff u β B) (aff u γ C) := by
  intro a' ha' b' hb' c' hc' h0
  obtain ⟨a, ha, rfl⟩ := mem_aff.mp ha'
  obtain ⟨b, hb, rfl⟩ := mem_aff.mp hb'
  obtain ⟨c, hc, rfl⟩ := mem_aff.mp hc'
  apply h a ha b hb c hc
  have : u * (a + b + c) = 0 := by linear_combination h0 - hs
  rcases mul_eq_zero.mp this with h1 | h1
  · exact absurd h1 hu
  · exact h1

theorem trioR_aff {u : ZMod p} (hu : u ≠ 0) (α β γ : ZMod p) (A B C : Finset (ZMod p)) :
    trioR (aff u α A) (aff u β B) (aff u γ C) = trioR A B C := by
  unfold trioR
  rw [card_aff hu, card_aff hu, card_aff hu]

theorem squares_aff {u : ZMod p} (hu : u ≠ 0) (α β γ : ZMod p) (A B C : Finset (ZMod p)) :
    squares (aff u α A) (aff u β B) (aff u γ C) = squares A B C := by
  unfold squares
  rw [card_aff hu, card_aff hu, card_aff hu]

theorem admissible_aff {u : ZMod p} (hu : u ≠ 0) {α β γ : ZMod p} (hs : α + β + γ = 0)
    {A B C : Finset (ZMod p)} (h : Admissible A B C) :
    Admissible (aff u α A) (aff u β B) (aff u γ C) := by
  obtain ⟨hA, hB, hC, hav, cA, cB, cC⟩ := h
  refine ⟨aff_nonempty hA, aff_nonempty hB, aff_nonempty hC, avoids_aff hu hs hav, ?_, ?_, ?_⟩
  · rw [trioR_aff hu, delta_aff hu, card_aff hu]; exact cA
  · rw [trioR_aff hu, delta_aff hu, card_aff hu]; exact cB
  · rw [trioR_aff hu, delta_aff hu, card_aff hu]; exact cC

theorem admissible_aff_iff {u : ZMod p} (hu : u ≠ 0) {α β γ : ZMod p} (hs : α + β + γ = 0)
    {A B C : Finset (ZMod p)} :
    Admissible (aff u α A) (aff u β B) (aff u γ C) ↔ Admissible A B C := by
  refine ⟨fun h => ?_, admissible_aff hu hs⟩
  have hs' : -(u⁻¹ * α) + -(u⁻¹ * β) + -(u⁻¹ * γ) = 0 := by linear_combination -(u⁻¹) * hs
  have := admissible_aff (inv_ne_zero hu) hs' h
  rwa [aff_inv_aff hu, aff_inv_aff hu, aff_inv_aff hu] at this

/-- Covering by a progression transforms with the difference `d ↦ u * d`. -/
theorem coveredBy_aff {d : ZMod p} {L : ℤ} {X : Finset (ZMod p)} (h : CoveredBy d L X)
    (u α : ZMod p) : CoveredBy (u * d) L (aff u α X) := by
  obtain ⟨a, n, hn, hX⟩ := h
  refine ⟨u * a + α, n, hn, ?_⟩
  intro y hy
  obtain ⟨x, hx, rfl⟩ := mem_aff.mp hy
  obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp (hX hx)
  exact Finset.mem_image.mpr ⟨i, hi, by ring⟩

theorem coveredBy_aff_iff {u : ZMod p} (hu : u ≠ 0) (α d : ZMod p) (L : ℤ)
    (X : Finset (ZMod p)) : CoveredBy (u * d) L (aff u α X) ↔ CoveredBy d L X := by
  refine ⟨fun h => ?_, fun h => coveredBy_aff h u α⟩
  have := coveredBy_aff h u⁻¹ (-(u⁻¹ * α))
  rwa [aff_inv_aff hu, ← mul_assoc, inv_mul_cancel₀ hu, one_mul] at this

theorem solved_aff {u : ZMod p} (hu : u ≠ 0) (r : ℤ) (α β γ : ZMod p) {A B C : Finset (ZMod p)}
    (h : Solved r A B C) : Solved r (aff u α A) (aff u β B) (aff u γ C) := by
  obtain ⟨d, hd, cA, cB, cC⟩ := h
  refine ⟨u * d, mul_ne_zero hu hd, ?_, ?_, ?_⟩
  · rw [card_aff hu]; exact coveredBy_aff cA u α
  · rw [card_aff hu]; exact coveredBy_aff cB u β
  · rw [card_aff hu]; exact coveredBy_aff cC u γ

/-- Solvability is affine invariant (any translations; the difference `d` becomes `u * d`). -/
theorem solved_aff_iff {u : ZMod p} (hu : u ≠ 0) (r : ℤ) (α β γ : ZMod p)
    {A B C : Finset (ZMod p)} :
    Solved r (aff u α A) (aff u β B) (aff u γ C) ↔ Solved r A B C := by
  refine ⟨fun h => ?_, solved_aff hu r α β γ⟩
  have := solved_aff (inv_ne_zero hu) r (-(u⁻¹ * α)) (-(u⁻¹ * β)) (-(u⁻¹ * γ)) h
  rwa [aff_inv_aff hu, aff_inv_aff hu, aff_inv_aff hu] at this

theorem bad_aff {u : ZMod p} (hu : u ≠ 0) {α β γ : ZMod p} (hs : α + β + γ = 0)
    {A B C : Finset (ZMod p)} (h : Bad A B C) : Bad (aff u α A) (aff u β B) (aff u γ C) := by
  refine ⟨admissible_aff hu hs h.1, fun hs' => h.2 ?_⟩
  rw [trioR_aff hu] at hs'
  exact (solved_aff_iff hu _ α β γ).mp hs'

theorem bad_aff_iff {u : ZMod p} (hu : u ≠ 0) {α β γ : ZMod p} (hs : α + β + γ = 0)
    {A B C : Finset (ZMod p)} : Bad (aff u α A) (aff u β B) (aff u γ C) ↔ Bad A B C := by
  refine ⟨fun h => ?_, bad_aff hu hs⟩
  have hs' : -(u⁻¹ * α) + -(u⁻¹ * β) + -(u⁻¹ * γ) = 0 := by linear_combination -(u⁻¹) * hs
  have := bad_aff (inv_ne_zero hu) hs' h
  rwa [aff_inv_aff hu, aff_inv_aff hu, aff_inv_aff hu] at this

/-- Extremality is affine invariant (translations summing to `0`).  `least` and `greatest` need no
transport: they compare with `trioR` and `squares`, which are invariant. -/
theorem Extremal.map_aff' {A B C : Finset (ZMod p)} (h : Extremal A B C) {u : ZMod p} (hu : u ≠ 0)
    {α β γ : ZMod p} (hs : α + β + γ = 0) :
    Extremal (aff u α A) (aff u β B) (aff u γ C) := by
  refine ⟨bad_aff hu hs h.bad, fun S U V hb => ?_, fun S U V hb he => ?_⟩
  · rw [trioR_aff hu]
    exact h.least S U V hb
  · rw [trioR_aff hu] at he
    rw [squares_aff hu]
    exact h.greatest S U V hb he

/-- TARGET 7: `Extremal A B C → Extremal (u A + α) (u B + β) (u C - α - β)`. -/
theorem Extremal.map_aff {A B C : Finset (ZMod p)} (h : Extremal A B C) {u : ZMod p} (hu : u ≠ 0)
    (α β : ZMod p) : Extremal (aff u α A) (aff u β B) (aff u (-α - β) C) :=
  Extremal.map_aff' h hu (by ring)

theorem extremal_aff_iff {u : ZMod p} (hu : u ≠ 0) {α β γ : ZMod p} (hs : α + β + γ = 0)
    {A B C : Finset (ZMod p)} :
    Extremal (aff u α A) (aff u β B) (aff u γ C) ↔ Extremal A B C := by
  refine ⟨fun h => ?_, fun h => Extremal.map_aff' h hu hs⟩
  have hs' : -(u⁻¹ * α) + -(u⁻¹ * β) + -(u⁻¹ * γ) = 0 := by linear_combination -(u⁻¹) * hs
  have := Extremal.map_aff' h (inv_ne_zero hu) hs'
  rwa [aff_inv_aff hu, aff_inv_aff hu, aff_inv_aff hu] at this

/-! ### Overlaps and runs -/

theorem aff_image_add (u α t : ZMod p) (X : Finset (ZMod p)) :
    (aff u α X).image (fun x => x + u * t) = aff u α (X.image (fun x => x + t)) := by
  unfold aff
  rw [Finset.image_image, Finset.image_image]
  congr 1
  funext x
  simp only [Function.comp]
  ring

theorem ov_aff {u : ZMod p} (hu : u ≠ 0) (α t : ZMod p) (X : Finset (ZMod p)) :
    ov (aff u α X) (u * t) = ov X t := by
  unfold ov
  rw [aff_image_add]
  unfold aff
  rw [← Finset.image_inter _ _ (aff_injective hu α)]
  exact Finset.card_image_of_injective _ (aff_injective hu α)

theorem runs_aff {u : ZMod p} (hu : u ≠ 0) (α t : ZMod p) (X : Finset (ZMod p)) :
    runs (aff u α X) (u * t) = runs X t := by
  have h1 := ov_add_runs (aff u α X) (u * t)
  have h2 := ov_add_runs X t
  rw [ov_aff hu, card_aff hu] at h1
  omega

/-- Overlaps of the image along an arbitrary step `s` (put `t = u⁻¹ s`). -/
theorem ov_aff' {u : ZMod p} (hu : u ≠ 0) (α s : ZMod p) (X : Finset (ZMod p)) :
    ov (aff u α X) s = ov X (u⁻¹ * s) := by
  rw [← ov_aff hu α (u⁻¹ * s), ← mul_assoc, mul_inv_cancel₀ hu, one_mul]

theorem runs_aff' {u : ZMod p} (hu : u ≠ 0) (α s : ZMod p) (X : Finset (ZMod p)) :
    runs (aff u α X) s = runs X (u⁻¹ * s) := by
  rw [← runs_aff hu α (u⁻¹ * s), ← mul_assoc, mul_inv_cancel₀ hu, one_mul]

/-! ### Normalising a direction to `1` -/

theorem mem_aff_iff {u : ZMod p} (hu : u ≠ 0) (α y : ZMod p) (X : Finset (ZMod p)) :
    y ∈ aff u α X ↔ u⁻¹ * (y - α) ∈ X := by
  constructor
  · intro hy
    obtain ⟨x, hx, rfl⟩ := mem_aff.mp hy
    rw [add_sub_cancel_right, ← mul_assoc, inv_mul_cancel₀ hu, one_mul]
    exact hx
  · intro hy
    refine mem_aff.mpr ⟨_, hy, ?_⟩
    rw [← mul_assoc, mul_inv_cancel₀ hu, one_mul, sub_add_cancel]

/-- Normal form of an extremal failure along a direction `d ≠ 0` with base points `a`, `b`:
`A' = d⁻¹ (A - a)`, `B' = d⁻¹ (B - b)`, `C' = d⁻¹ (C + a + b)` is again extremal, with the same
sizes and `trioR`, and steps `t` of the new trio correspond to steps `d * t` of the old one.
(With `a ∈ A`, `b ∈ B` one gets `0 ∈ A'`, `0 ∈ B'`; `a` is a run start of `A` in direction `d`
iff `-1 ∉ A'`.) -/
theorem Extremal.normalize {A B C : Finset (ZMod p)} (h : Extremal A B C) {d : ZMod p}
    (hd : d ≠ 0) (a b : ZMod p) :
    ∃ A' B' C' : Finset (ZMod p), Extremal A' B' C' ∧
      (∀ y, y ∈ A' ↔ d * y + a ∈ A) ∧ (∀ y, y ∈ B' ↔ d * y + b ∈ B) ∧
      (∀ y, y ∈ C' ↔ d * y - a - b ∈ C) ∧
      A'.card = A.card ∧ B'.card = B.card ∧ C'.card = C.card ∧
      trioR A' B' C' = trioR A B C ∧ squares A' B' C' = squares A B C ∧
      (∀ t, ov A' t = ov A (d * t)) ∧ (∀ t, ov B' t = ov B (d * t)) ∧
      (∀ t, ov C' t = ov C (d * t)) ∧
      (∀ t, runs A' t = runs A (d * t)) ∧ (∀ t, runs B' t = runs B (d * t)) ∧
      (∀ t, runs C' t = runs C (d * t)) := by
  have hu : d⁻¹ ≠ 0 := inv_ne_zero hd
  have hs : -(d⁻¹ * a) + -(d⁻¹ * b) + (d⁻¹ * a + d⁻¹ * b) = 0 := by ring
  refine ⟨aff d⁻¹ (-(d⁻¹ * a)) A, aff d⁻¹ (-(d⁻¹ * b)) B, aff d⁻¹ (d⁻¹ * a + d⁻¹ * b) C,
    Extremal.map_aff' h hu hs, fun y => ?_, fun y => ?_, fun y => ?_, card_aff hu _ _,
    card_aff hu _ _, card_aff hu _ _, trioR_aff hu _ _ _ _ _ _, squares_aff hu _ _ _ _ _ _,
    fun t => ?_, fun t => ?_, fun t => ?_, fun t => ?_, fun t => ?_, fun t => ?_⟩
  · rw [mem_aff_iff hu, inv_inv]
    have : d * (y - -(d⁻¹ * a)) = d * y + a := by
      rw [mul_sub, mul_neg, ← mul_assoc, mul_inv_cancel₀ hd, one_mul, sub_neg_eq_add]
    rw [this]
  · rw [mem_aff_iff hu, inv_inv]
    have : d * (y - -(d⁻¹ * b)) = d * y + b := by
      rw [mul_sub, mul_neg, ← mul_assoc, mul_inv_cancel₀ hd, one_mul, sub_neg_eq_add]
    rw [this]
  · rw [mem_aff_iff hu, inv_inv]
    have : d * (y - (d⁻¹ * a + d⁻¹ * b)) = d * y - a - b := by
      rw [mul_sub, mul_add, ← mul_assoc, ← mul_assoc, mul_inv_cancel₀ hd, one_mul, one_mul]
      ring
    rw [this]
  · rw [ov_aff' hu, inv_inv]
  · rw [ov_aff' hu, inv_inv]
  · rw [ov_aff' hu, inv_inv]
  · rw [runs_aff' hu, inv_inv]
  · rw [runs_aff' hu, inv_inv]
  · rw [runs_aff' hu, inv_inv]

end LowDensity.SmallExcess

#print axioms LowDensity.SmallExcess.card_aff
#print axioms LowDensity.SmallExcess.isTranslate_aff_iff
#print axioms LowDensity.SmallExcess.delta_aff
#print axioms LowDensity.SmallExcess.trioR_aff
#print axioms LowDensity.SmallExcess.squares_aff
#print axioms LowDensity.SmallExcess.admissible_aff_iff
#print axioms LowDensity.SmallExcess.solved_aff_iff
#print axioms LowDensity.SmallExcess.bad_aff_iff
#print axioms LowDensity.SmallExcess.Extremal.map_aff
#print axioms LowDensity.SmallExcess.extremal_aff_iff
#print axioms LowDensity.SmallExcess.ov_aff
#print axioms LowDensity.SmallExcess.runs_aff
#print axioms LowDensity.SmallExcess.Extremal.normalize
