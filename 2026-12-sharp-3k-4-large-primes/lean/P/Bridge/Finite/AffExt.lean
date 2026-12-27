import P.Bridge.Finite.Perm
import P.Bridge.Finite.W4bTransfer

/-!
# Extremal failures under a common affine change of coordinates

`Extremal.affine`: for `u ≠ 0` and `t₁ + t₂ + t₃ = 0`, the trio `(u⁻¹(A − t₁), u⁻¹(B − t₂),
u⁻¹(C − t₃))` is again an extremal failure (sizes, `r`, avoidance, translates, the corrections, and
covers in direction `d` versus `u⁻¹ d` all correspond). The w4.tex proofs normalize by "a common
dilation and translations, compensating in the third set"; this is that step.
-/

open Finset
open scoped Pointwise

namespace BridgePlan.Finite

open LowDensity

set_option linter.unusedSectionVars false

variable {p : ℕ} [Fact p.Prime]

theorem mem_image_aff {X : Finset (ZMod p)} {u : ZMod p} (hu : u ≠ 0) (t z : ZMod p) :
    z ∈ X.image (aff u t) ↔ u * z + t ∈ X := by
  rw [mem_image]
  constructor
  · rintro ⟨x, hx, rfl⟩
    unfold aff; field_simp; ring_nf; exact hx
  · intro h
    exact ⟨u * z + t, h, by unfold aff; field_simp; ring⟩

theorem card_image_aff (X : Finset (ZMod p)) {u : ZMod p} (hu : u ≠ 0) (t : ZMod p) :
    (X.image (aff u t)).card = X.card := card_image_of_injective _ (aff_injective hu t)

theorem isTranslate_iff_mem {X Y : Finset (ZMod p)} :
    IsTranslate X Y ↔ ∃ s : ZMod p, ∀ z, z ∈ X ↔ z - s ∈ Y := by
  constructor
  · rintro ⟨s, rfl⟩
    refine ⟨s, fun z => ?_⟩
    rw [mem_image]
    constructor
    · rintro ⟨y, hy, rfl⟩; simpa using hy
    · intro h; exact ⟨z - s, h, by ring⟩
  · rintro ⟨s, hs⟩
    refine ⟨s, ?_⟩
    ext z; rw [hs, mem_image]
    constructor
    · intro h; exact ⟨z - s, h, by ring⟩
    · rintro ⟨y, hy, rfl⟩; simpa using hy

theorem isTranslate_aff {X Y : Finset (ZMod p)} {u : ZMod p} (hu : u ≠ 0) (t t' : ZMod p) :
    IsTranslate (X.image (aff u t)) (Y.image (aff u t')) ↔ IsTranslate X Y := by
  rw [isTranslate_iff_mem, isTranslate_iff_mem]
  constructor
  · rintro ⟨s, hs⟩
    refine ⟨u * s + t - t', fun z => ?_⟩
    have := hs (u⁻¹ * (z - t))
    rw [mem_image_aff hu, mem_image_aff hu] at this
    have e1 : u * (u⁻¹ * (z - t)) + t = z := by field_simp; ring
    have e2 : u * (u⁻¹ * (z - t) - s) + t' = z - (u * s + t - t') := by field_simp; ring
    rwa [e1, e2] at this
  · rintro ⟨s, hs⟩
    refine ⟨u⁻¹ * (s - t + t'), fun z => ?_⟩
    rw [mem_image_aff hu, mem_image_aff hu, hs]
    have : u * z + t - s = u * (z - u⁻¹ * (s - t + t')) + t' := by field_simp; ring
    rw [this]

theorem coveredBy_aff {X : Finset (ZMod p)} {u : ZMod p} (hu : u ≠ 0) (t d : ZMod p) (L : ℤ)
    (h : CoveredBy d L (X.image (aff u t))) : CoveredBy (u * d) L X := by
  obtain ⟨a, n, hn, hsub⟩ := h
  refine ⟨u * a + t, n, hn, fun x hx => ?_⟩
  have : aff u t x ∈ X.image (aff u t) := mem_image_of_mem _ hx
  obtain ⟨i, hi, he⟩ := mem_image.1 (hsub this)
  refine mem_image.2 ⟨i, hi, ?_⟩
  unfold aff at he
  have : x = u * (a + (i : ZMod p) * d) + t := by
    rw [he]; field_simp; ring
  rw [this]; ring

theorem solved_aff {A B C : Finset (ZMod p)} {u : ZMod p} (hu : u ≠ 0) (t1 t2 t3 : ZMod p) (r : ℤ)
    (h : Solved r (A.image (aff u t1)) (B.image (aff u t2)) (C.image (aff u t3))) :
    Solved r A B C := by
  obtain ⟨d, hd, h1, h2, h3⟩ := h
  rw [card_image_aff A hu] at h1
  rw [card_image_aff B hu] at h2
  rw [card_image_aff C hu] at h3
  exact ⟨u * d, mul_ne_zero hu hd, coveredBy_aff hu t1 d _ h1, coveredBy_aff hu t2 d _ h2,
    coveredBy_aff hu t3 d _ h3⟩

theorem trioR_aff (A B C : Finset (ZMod p)) {u : ZMod p} (hu : u ≠ 0) (t1 t2 t3 : ZMod p) :
    trioR (A.image (aff u t1)) (B.image (aff u t2)) (C.image (aff u t3)) = trioR A B C := by
  unfold trioR; rw [card_image_aff A hu, card_image_aff B hu, card_image_aff C hu]

theorem delta_aff (r : ℤ) (X Y Z : Finset (ZMod p)) {u : ZMod p} (hu : u ≠ 0) (t1 t2 t3 : ZMod p) :
    delta r (X.image (aff u t1)) (Y.image (aff u t2)) (Z.image (aff u t3)) = delta r X Y Z := by
  unfold delta
  rw [isTranslate_aff hu, isTranslate_aff hu, isTranslate_aff hu, card_image_aff Y hu,
    card_image_aff Z hu]

theorem squares_aff (A B C : Finset (ZMod p)) {u : ZMod p} (hu : u ≠ 0) (t1 t2 t3 : ZMod p) :
    squares (A.image (aff u t1)) (B.image (aff u t2)) (C.image (aff u t3)) = squares A B C := by
  unfold squares; rw [card_image_aff A hu, card_image_aff B hu, card_image_aff C hu]

/-- **Extremal failures under a common affine map.** -/
theorem _root_.LowDensity.Extremal.affine {A B C : Finset (ZMod p)} (h : Extremal A B C)
    {u : ZMod p} (hu : u ≠ 0) (t1 t2 t3 : ZMod p) (ht : t1 + t2 + t3 = 0) :
    Extremal (A.image (aff u t1)) (B.image (aff u t2)) (C.image (aff u t3)) := by
  obtain ⟨⟨⟨hA, hB, hC, hav, hcA, hcB, hcC⟩, hns⟩, hleast, hgreat⟩ := h
  have hR := trioR_aff A B C hu t1 t2 t3
  refine ⟨⟨⟨hA.image _, hB.image _, hC.image _, ?_, ?_, ?_, ?_⟩, ?_⟩, ?_, ?_⟩
  · intro a ha b hb c hc
    rw [mem_image_aff hu] at ha hb hc
    have := hav _ ha _ hb _ hc
    intro h0
    apply this
    have : u * (a + b + c) = 0 := by rw [h0, mul_zero]
    linear_combination this + ht
  · rw [hR, card_image_aff A hu, delta_aff _ A B C hu]; exact hcA
  · rw [hR, card_image_aff B hu, delta_aff _ B A C hu]; exact hcB
  · rw [hR, card_image_aff C hu, delta_aff _ C A B hu]; exact hcC
  · intro hs
    rw [hR] at hs
    exact hns (solved_aff hu t1 t2 t3 _ hs)
  · intro S U V hb; rw [hR]; exact hleast S U V hb
  · intro S U V hb he
    rw [hR] at he
    rw [squares_aff A B C hu]; exact hgreat S U V hb he

end BridgePlan.Finite
