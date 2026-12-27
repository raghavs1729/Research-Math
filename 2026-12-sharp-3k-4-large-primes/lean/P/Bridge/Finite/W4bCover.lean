import P.Bridge.Finite.W4bHyps
import P.Bridge.Finite.Perm

/-!
# Covers of total length at most `p + 1` give a lift of loss at most one

Used to exclude the third alternative of Lemma `lem:w4b-L` ("all inner": the complement of the
reduced sumset lies in a progression of `l` terms, and the smaller side in one of `l + 1` terms, total
`2l + 1 ≤ p + 2`) through part (i) of `prop:loss` (`LossGeTwoHyp`) for the pair `(X, Z)`.
-/

open Finset
open scoped Pointwise

namespace BridgePlan.Finite

open LowDensity

set_option linter.unusedSectionVars false

variable {p : ℕ} [Fact p.Prime]

/-- A lift of `u⁻¹(X − t)` gives a lift of `X` (`i ↦ i·u + t` on integer representatives). -/
def unaff (u t : ZMod p) (i : ℤ) : ℤ := i * (u.val : ℤ) + (t.val : ℤ)

theorem cast_unaff (u t : ZMod p) (i : ℤ) : ((unaff u t i : ℤ) : ZMod p) = (i : ZMod p) * u + t := by
  unfold unaff; push_cast; simp

theorem lin_injective {u : ZMod p} (hu : u ≠ 0) (c : ℤ) :
    Function.Injective (fun s : ℤ => s * (u.val : ℤ) + c) := by
  intro i j e
  simp only at e
  have hU : (u.val : ℤ) ≠ 0 := by
    have := (ZMod.val_ne_zero u).2 hu; omega
  have : (i - j) * (u.val : ℤ) = 0 := by linarith
  rcases mul_eq_zero.1 this with h | h
  · linarith
  · exact absurd h hU

theorem unaff_injective {u : ZMod p} (hu : u ≠ 0) (t : ZMod p) : Function.Injective (unaff u t) :=
  lin_injective hu _

theorem isLift_unaff {u : ZMod p} (hu : u ≠ 0) (t : ZMod p) {A : Finset ℤ} {X : Finset (ZMod p)}
    (h : IsLift A (X.image (aff u t))) : IsLift (A.image (unaff u t)) X := by
  refine ⟨?_, ?_⟩
  · rw [image_image]
    have : (fun z : ℤ => (z : ZMod p)) ∘ unaff u t = (fun y : ZMod p => y * u + t) ∘
        (fun z : ℤ => (z : ZMod p)) := by
      funext i; simp [cast_unaff]
    rw [this, ← image_image, h.1, image_image]
    conv_rhs => rw [← image_id (s := X)]
    apply image_congr
    intro x _
    simp only [Function.comp, aff, id]
    field_simp; ring
  · rw [card_image_of_injective _ (unaff_injective hu t), h.2,
      card_image_of_injective _ (aff_injective hu t)]

theorem add_image_unaff (u t t' : ZMod p) (A B : Finset ℤ) :
    A.image (unaff u t) + B.image (unaff u t') =
      (A + B).image (fun s => s * (u.val : ℤ) + ((t.val : ℤ) + (t'.val : ℤ))) := by
  ext z
  simp only [mem_add, mem_image]
  constructor
  · rintro ⟨_, ⟨x, hx, rfl⟩, _, ⟨y, hy, rfl⟩, rfl⟩
    exact ⟨x + y, ⟨x, hx, y, hy, rfl⟩, by unfold unaff; ring⟩
  · rintro ⟨_, ⟨x, hx, y, hy, rfl⟩, rfl⟩
    exact ⟨_, ⟨x, hx, rfl⟩, _, ⟨y, hy, rfl⟩, by unfold unaff; ring⟩

/-- Reduction modulo `p` loses at most one point of a subset of `[0, p]`. -/
theorem card_le_image_add_one (S : Finset ℤ) (hS : InIcc S p) :
    (S.card : ℤ) ≤ (S.image (fun z : ℤ => (z : ZMod p))).card + 1 := by
  have h1 : ((S.erase (p : ℤ)).image (fun z : ℤ => (z : ZMod p))).card = (S.erase (p : ℤ)).card := by
    apply card_image_of_injOn
    intro x hx y hy e
    simp only [coe_erase, Set.mem_diff, mem_coe, Set.mem_singleton_iff] at hx hy
    have hx' := hS x hx.1; have hy' := hS y hy.1
    have := (ZMod.intCast_eq_intCast_iff' _ _ p).1 e
    rw [Int.emod_eq_of_lt (by omega) (by omega), Int.emod_eq_of_lt (by omega) (by omega)] at this
    exact this
  have h2 := card_le_card (image_subset_image (f := fun z : ℤ => (z : ZMod p)) (erase_subset (p : ℤ) S))
  have h3 := pred_card_le_card_erase (s := S) (a := (p : ℤ))
  omega

/-- **Cover exclusion.** If the smaller side `X` of an extremal failure has a normalized lift
`A ⊆ [0, l]` (`A` lifting `u⁻¹(X − t)`) and the complement of `u⁻¹(X + Y − t − t')` lies in a
progression `w − [0, l − 1]`, with `2l ≤ p + 1` and `|X| ≤ |Z| ≤ |Y|`, contradiction. -/
theorem cover_excl (hL2 : LossGeTwoHyp p) {X Y Z : Finset (ZMod p)} (h : Extremal X Y Z)
    (hXZ : X.card ≤ Z.card) (hZY : Z.card ≤ Y.card) (hr : 10 ≤ trioR X Y Z)
    (A : Finset ℤ) (l : ℤ) (u t t' : ZMod p) (hu : u ≠ 0) (hA : InIcc A l)
    (hLA : IsLift A (X.image (aff u t))) (hl : 2 * l ≤ p + 1) (w : ZMod p)
    (hcov : ∀ s : ZMod p, s ∉ (X + Y).image (aff u (t + t')) →
      ∃ j : ℤ, 0 ≤ j ∧ j ≤ l - 1 ∧ s = w - j) : False := by
  set t'' : ZMod p := -(u * w) - t - t' with ht''
  -- every point of `Z` is in the progression
  have hZ : ∀ z ∈ Z, ∃ j : ℤ, 0 ≤ j ∧ j ≤ l - 1 ∧ aff u t'' z = j := by
    intro z hz
    have hnot : aff u (t + t') (-z) ∉ (X + Y).image (aff u (t + t')) := by
      intro hm
      obtain ⟨s, hs, e⟩ := mem_image.1 hm
      have := aff_injective hu _ e
      obtain ⟨x, hx, y, hy, rfl⟩ := mem_add.1 hs
      exact h.bad.1.2.2.2.1 x hx y hy z hz (by rw [this]; ring)
    obtain ⟨j, hj0, hj1, e⟩ := hcov _ hnot
    refine ⟨j, hj0, hj1, ?_⟩
    unfold aff at e ⊢
    rw [ht'']
    have : (j : ZMod p) = w - u⁻¹ * (-z - (t + t')) := by rw [e]; ring
    rw [this]; field_simp; ring
  set Z' : Finset ℤ := ((Finset.range l.toNat).image (fun j : ℕ => (j : ℤ))).filter
    (fun j => ((j : ℤ) : ZMod p) ∈ Z.image (aff u t'')) with hZ'
  have hZ'sub : InIcc Z' (l - 1) := by
    intro j hj
    obtain ⟨hj, -⟩ := mem_filter.1 hj
    obtain ⟨i, hi, rfl⟩ := mem_image.1 hj
    have := mem_range.1 hi
    omega
  have hinj : Set.InjOn (fun z : ℤ => (z : ZMod p)) Z' := by
    intro x hx y hy e
    have hx' := hZ'sub x hx; have hy' := hZ'sub y hy
    have := (ZMod.intCast_eq_intCast_iff' _ _ p).1 e
    rw [Int.emod_eq_of_lt (by omega) (by omega), Int.emod_eq_of_lt (by omega) (by omega)] at this
    exact this
  have himZ : Z'.image (fun z : ℤ => (z : ZMod p)) = Z.image (aff u t'') := by
    ext s
    constructor
    · intro hs
      obtain ⟨j, hj, rfl⟩ := mem_image.1 hs
      exact (mem_filter.1 hj).2
    · intro hs
      obtain ⟨z, hz, rfl⟩ := mem_image.1 hs
      obtain ⟨j, hj0, hj1, e⟩ := hZ z hz
      refine mem_image.2 ⟨j, mem_filter.2 ⟨mem_image.2 ⟨j.toNat, mem_range.2 (by omega), by omega⟩,
        by rw [← e]; exact mem_image_of_mem _ hz⟩, e.symm⟩
  have hLZ : IsLift Z' (Z.image (aff u t'')) :=
    ⟨himZ, by rw [← himZ, card_image_of_injOn hinj]⟩
  have hX0 := isLift_unaff hu t hLA
  have hZ0 := isLift_unaff hu t'' hLZ
  have hloss := hL2 X Z Y h.swap23 hXZ hZY (by rw [trioR_swap23]; exact hr) _ _ hX0 hZ0
  unfold loss at hloss
  rw [add_image_unaff, card_image_of_injective _ (lin_injective hu _)] at hloss
  have hsum := image_add_aff A Z' X Z u t t'' hLA.1 himZ
  have hcXZ : ((X + Z).card : ℤ) = ((A + Z').image (fun z : ℤ => (z : ZMod p))).card := by
    rw [hsum, card_image_of_injective _ (aff_injective hu _)]
  have hsub : InIcc (A + Z') p := by
    intro s hs
    obtain ⟨x, hx, y, hy, rfl⟩ := mem_add.1 hs
    have := hA x hx; have := hZ'sub y hy
    omega
  have := card_le_image_add_one _ hsub
  omega

end BridgePlan.Finite
