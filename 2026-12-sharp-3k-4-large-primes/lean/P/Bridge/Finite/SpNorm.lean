import P.Bridge.Finite.AffExt
import P.Bridge.Finite.W4bHyps

/-!
# Normalized lifts

`normLift_exists`: any lift `(U', V')` of `(X, Y)` (`|X| ≥ 2`) gives, after translating both to
minimum `0` and dividing by `G = gcd(U₁ ∪ V₁)` (`p ∤ G` since `X` has two residues), a normalized lift
(`IsNormLift`) of `(X, Y)` or of `(Y, X)` (labels chosen so that `l ≤ m`) with the same loss
(w4.tex `def:normlift`, proof of `lem:splitpull`).
-/

open Finset
open scoped Pointwise

namespace BridgePlan.Finite

open LowDensity

set_option linter.unusedSectionVars false

variable {p : ℕ} [Fact p.Prime]

/-- Exact division by a common divisor. -/
theorem image_div_card {S : Finset ℤ} {α G : ℤ} (hG : G ≠ 0) (hd : ∀ x ∈ S, G ∣ x - α) :
    (S.image (fun x => (x - α) / G)).card = S.card := by
  apply card_image_of_injOn
  intro x hx y hy e
  simp only at e
  have h1 := Int.ediv_mul_cancel (hd x hx)
  have h2 := Int.ediv_mul_cancel (hd y hy)
  rw [e] at h1
  linarith

/-- **Normalized lifts exist** (any loss). -/
theorem normLift_exists {X Y : Finset (ZMod p)} (hX2 : 2 ≤ X.card) {U' V' : Finset ℤ}
    (hU : IsLift U' X) (hV : IsLift V' Y) (hY1 : 1 ≤ Y.card) :
    ∃ (A B : Finset ℤ) (l m : ℤ) (u t t' : ZMod p),
      IsNormLift X Y (loss U' V' X Y) A B l m u t t' ∨
        IsNormLift Y X (loss U' V' X Y) A B l m u t t' := by
  obtain ⟨hUi, hUc⟩ := hU
  obtain ⟨hVi, hVc⟩ := hV
  have hUn : U'.Nonempty := by rw [← card_pos]; omega
  have hVn : V'.Nonempty := by rw [← card_pos]; omega
  set α := U'.min' hUn with hα
  set β := V'.min' hVn with hβ
  set S : Finset ℤ := U'.image (· - α) ∪ V'.image (· - β) with hS
  set G := S.gcd id with hGdef
  have hGU : ∀ x ∈ U', G ∣ x - α := fun x hx =>
    gcd_dvd (mem_union_left _ (mem_image_of_mem (· - α) hx))
  have hGV : ∀ y ∈ V', G ∣ y - β := fun y hy =>
    gcd_dvd (mem_union_right _ (mem_image_of_mem (· - β) hy))
  -- `U'` has two residues
  obtain ⟨x1, hx1, x2, hx2, hx12⟩ : ∃ x1 ∈ U', ∃ x2 ∈ U', (x1 : ZMod p) ≠ (x2 : ZMod p) := by
    by_contra hno
    push Not at hno
    obtain ⟨x0, hx0⟩ := hUn
    have : X ⊆ {(x0 : ZMod p)} := by
      intro z hz
      rw [← hUi] at hz
      obtain ⟨x, hx, rfl⟩ := mem_image.1 hz
      rw [hno x hx x0 hx0]; exact mem_singleton_self _
    have := card_le_card this; simp at this; omega
  have hG0 : G ≠ 0 := by
    intro h0
    rw [hGdef, Finset.gcd_eq_zero_iff] at h0
    have e1 := h0 _ (mem_union_left _ (mem_image_of_mem (· - α) hx1))
    have e2 := h0 _ (mem_union_left _ (mem_image_of_mem (· - α) hx2))
    simp only [id] at e1 e2
    exact hx12 (by rw [show x1 = x2 by omega])
  have hGnn : 0 ≤ G := by
    rw [hGdef]
    have := Finset.normalize_gcd (s := S) (f := (id : ℤ → ℤ))
    rw [← this, ← Int.abs_eq_normalize]; exact abs_nonneg _
  have hGpos : 0 < G := lt_of_le_of_ne hGnn (Ne.symm hG0)
  have hGp : (G : ZMod p) ≠ 0 := by
    intro h0
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at h0
    apply hx12
    have d1 := dvd_trans h0 (hGU x1 hx1)
    have d2 := dvd_trans h0 (hGU x2 hx2)
    have : ((x1 - α : ℤ) : ZMod p) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).2 d1
    have : ((x2 - α : ℤ) : ZMod p) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).2 d2
    push_cast at *
    linear_combination (by assumption : (x1 : ZMod p) - α = 0) -
      (by assumption : (x2 : ZMod p) - α = 0)
  -- the normalized sets
  set A0 := U'.image (fun x => (x - α) / G) with hA0
  set B0 := V'.image (fun y => (y - β) / G) with hB0
  have hA0c : A0.card = U'.card := image_div_card hG0 hGU
  have hB0c : B0.card = V'.card := image_div_card hG0 hGV
  have castA : ∀ x ∈ U', (((x - α) / G : ℤ) : ZMod p) = aff (G : ZMod p) (α : ZMod p) (x : ZMod p) := by
    intro x hx
    have e : G * ((x - α) / G) = x - α := Int.mul_ediv_cancel' (hGU x hx)
    unfold aff
    have e' : (G : ZMod p) * (((x - α) / G : ℤ) : ZMod p) = (x : ZMod p) - α := by
      exact_mod_cast congrArg (fun z : ℤ => (z : ZMod p)) e
    field_simp; linear_combination e'
  have castB : ∀ y ∈ V', (((y - β) / G : ℤ) : ZMod p) = aff (G : ZMod p) (β : ZMod p) (y : ZMod p) := by
    intro y hy
    have e : G * ((y - β) / G) = y - β := Int.mul_ediv_cancel' (hGV y hy)
    unfold aff
    have e' : (G : ZMod p) * (((y - β) / G : ℤ) : ZMod p) = (y : ZMod p) - β := by
      exact_mod_cast congrArg (fun z : ℤ => (z : ZMod p)) e
    field_simp; linear_combination e'
  have liftA : IsLift A0 (X.image (aff (G : ZMod p) (α : ZMod p))) := by
    refine ⟨?_, by rw [card_image_aff X hGp, hA0c, hUc]⟩
    rw [← hUi, image_image, image_image]
    apply image_congr
    intro x hx; exact castA x hx
  have liftB : IsLift B0 (Y.image (aff (G : ZMod p) (β : ZMod p))) := by
    refine ⟨?_, by rw [card_image_aff Y hGp, hB0c, hVc]⟩
    rw [← hVi, image_image, image_image]
    apply image_congr
    intro y hy; exact castB y hy
  -- the loss is unchanged
  have hsumc : (A0 + B0).card = (U' + V').card := by
    have : A0 + B0 = (U' + V').image (fun s => (s - (α + β)) / G) := by
      ext z; simp only [mem_add, mem_image, hA0, hB0]
      constructor
      · rintro ⟨_, ⟨x, hx, rfl⟩, _, ⟨y, hy, rfl⟩, rfl⟩
        refine ⟨x + y, ⟨x, hx, y, hy, rfl⟩, ?_⟩
        obtain ⟨k1, hk1⟩ := hGU x hx
        obtain ⟨k2, hk2⟩ := hGV y hy
        rw [show x + y - (α + β) = G * (k1 + k2) by linarith, hk1, hk2,
          Int.mul_ediv_cancel_left _ hG0, Int.mul_ediv_cancel_left _ hG0,
          Int.mul_ediv_cancel_left _ hG0]
      · rintro ⟨_, ⟨x, hx, y, hy, rfl⟩, rfl⟩
        refine ⟨_, ⟨x, hx, rfl⟩, _, ⟨y, hy, rfl⟩, ?_⟩
        obtain ⟨k1, hk1⟩ := hGU x hx
        obtain ⟨k2, hk2⟩ := hGV y hy
        rw [show x + y - (α + β) = G * (k1 + k2) by linarith, hk1, hk2,
          Int.mul_ediv_cancel_left _ hG0, Int.mul_ediv_cancel_left _ hG0,
          Int.mul_ediv_cancel_left _ hG0]
    rw [this]
    apply image_div_card hG0
    intro s hs
    obtain ⟨x, hx, y, hy, rfl⟩ := mem_add.1 hs
    rw [show x + y - (α + β) = (x - α) + (y - β) by ring]
    exact dvd_add (hGU x hx) (hGV y hy)
  have hXYc : (X.image (aff (G : ZMod p) (α : ZMod p)) + Y.image (aff (G : ZMod p) (β : ZMod p))).card =
      (X + Y).card := by
    have : X.image (aff (G : ZMod p) (α : ZMod p)) + Y.image (aff (G : ZMod p) (β : ZMod p)) =
        (X + Y).image (aff (G : ZMod p) ((α : ZMod p) + β)) := by
      ext z; simp only [mem_add, mem_image]
      constructor
      · rintro ⟨_, ⟨x, hx, rfl⟩, _, ⟨y, hy, rfl⟩, rfl⟩
        exact ⟨x + y, ⟨x, hx, y, hy, rfl⟩, by unfold aff; ring⟩
      · rintro ⟨_, ⟨x, hx, y, hy, rfl⟩, rfl⟩
        exact ⟨_, ⟨x, hx, rfl⟩, _, ⟨y, hy, rfl⟩, by unfold aff; ring⟩
    rw [this, card_image_aff _ hGp]
  have hloss : ((A0 + B0).card : ℤ) - (X + Y).card = loss U' V' X Y := by
    unfold loss; rw [hsumc]
  -- endpoints
  have hUmax := U'.max'_mem hUn
  have hVmax := V'.max'_mem hVn
  set l := (U'.max' hUn - α) / G with hl
  set m := (V'.max' hVn - β) / G with hm
  have bndA : InIcc A0 l := by
    intro z hz
    obtain ⟨x, hx, rfl⟩ := mem_image.1 hz
    have h1 := min'_le U' x hx
    have h2 := le_max' U' x hx
    obtain ⟨k, hk⟩ := hGU x hx
    obtain ⟨k', hk'⟩ := hGU _ hUmax
    simp only [hl]
    rw [hk, hk', Int.mul_ediv_cancel_left _ hG0, Int.mul_ediv_cancel_left _ hG0]
    constructor <;> nlinarith
  have bndB : InIcc B0 m := by
    intro z hz
    obtain ⟨y, hy, rfl⟩ := mem_image.1 hz
    have h1 := min'_le V' y hy
    have h2 := le_max' V' y hy
    obtain ⟨k, hk⟩ := hGV y hy
    obtain ⟨k', hk'⟩ := hGV _ hVmax
    simp only [hm]
    rw [hk, hk', Int.mul_ediv_cancel_left _ hG0, Int.mul_ediv_cancel_left _ hG0]
    constructor <;> nlinarith
  have h0A : (0 : ℤ) ∈ A0 := mem_image.2 ⟨α, min'_mem U' hUn, by simp⟩
  have h0B : (0 : ℤ) ∈ B0 := mem_image.2 ⟨β, min'_mem V' hVn, by simp⟩
  have hlA : l ∈ A0 := mem_image_of_mem _ hUmax
  have hmB : m ∈ B0 := mem_image_of_mem _ hVmax
  -- gcd one
  have hgcd : (A0 ∪ B0).gcd id = 1 := by
    set g' := (A0 ∪ B0).gcd id with hg'
    have hGg : G * g' ∣ G := by
      rw [hGdef]
      apply Finset.dvd_gcd
      intro s hs
      rcases mem_union.1 hs with hs | hs
      · obtain ⟨x, hx, rfl⟩ := mem_image.1 hs
        have h1 : g' ∣ (x - α) / G := gcd_dvd (mem_union_left _ (mem_image_of_mem _ hx))
        simp only [id]
        rw [← Int.mul_ediv_cancel' (hGU x hx)]
        exact mul_dvd_mul_left G h1
      · obtain ⟨y, hy, rfl⟩ := mem_image.1 hs
        have h1 : g' ∣ (y - β) / G := gcd_dvd (mem_union_right _ (mem_image_of_mem _ hy))
        simp only [id]
        rw [← Int.mul_ediv_cancel' (hGV y hy)]
        exact mul_dvd_mul_left G h1
    obtain ⟨k, hk⟩ := hGg
    have h1 : g' * k = 1 := by
      have : G * (g' * k) = G * 1 := by rw [mul_one, ← mul_assoc]; exact hk.symm
      exact mul_left_cancel₀ hG0 this
    have hg'nn : 0 ≤ g' := by
      rw [hg']
      have := Finset.normalize_gcd (s := A0 ∪ B0) (f := (id : ℤ → ℤ))
      rw [← this, ← Int.abs_eq_normalize]; exact abs_nonneg _
    exact Int.eq_one_of_mul_eq_one_right hg'nn h1
  rcases le_total l m with hle | hle
  · exact ⟨A0, B0, l, m, G, α, β, Or.inl ⟨hGp, bndA, bndB, h0A, hlA, h0B, hmB, hle, hgcd, liftA,
      liftB, hloss⟩⟩
  · refine ⟨B0, A0, m, l, G, β, α, Or.inr ⟨hGp, bndB, bndA, h0B, hmB, h0A, hlA, hle, ?_, liftB,
      liftA, ?_⟩⟩
    · rw [union_comm]; exact hgcd
    · rw [add_comm B0, add_comm Y]; exact hloss

end BridgePlan.Finite
