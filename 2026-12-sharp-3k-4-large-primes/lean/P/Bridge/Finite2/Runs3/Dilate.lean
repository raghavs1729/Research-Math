import P.Bridge.Finite.Perm

/-!
# Dilations of trios

For `u ≠ 0`, `dil u X = u • X`. Admissibility, solvedness, `Bad` and `Extremal` are invariant
(`extremal_dil`), and `runs (dil u X) (u * d) = runs X d` (`runs_dil`).
-/

open Finset

namespace BridgePlan.Finite2

open LowDensity

variable {p : ℕ} [Fact p.Prime]

/-- Dilation of a set. -/
def dil (u : ZMod p) (X : Finset (ZMod p)) : Finset (ZMod p) := X.image (u * ·)

variable {u : ZMod p}

theorem mem_dil (hu : u ≠ 0) {X : Finset (ZMod p)} {x : ZMod p} : x ∈ dil u X ↔ u⁻¹ * x ∈ X := by
  unfold dil; rw [mem_image]
  constructor
  · rintro ⟨y, hy, rfl⟩; rwa [← mul_assoc, inv_mul_cancel₀ hu, one_mul]
  · intro h; exact ⟨_, h, by rw [← mul_assoc, mul_inv_cancel₀ hu, one_mul]⟩

theorem card_dil (hu : u ≠ 0) (X : Finset (ZMod p)) : (dil u X).card = X.card :=
  card_image_of_injective _ (mul_right_injective₀ hu)

theorem dil_dil (hu : u ≠ 0) (X : Finset (ZMod p)) : dil u⁻¹ (dil u X) = X := by
  unfold dil; rw [image_image]
  conv_rhs => rw [← image_id (s := X)]
  refine image_congr fun x _ => ?_
  simp only [Function.comp, id]; rw [← mul_assoc, inv_mul_cancel₀ hu, one_mul]

theorem trioR_dil (hu : u ≠ 0) (A B C : Finset (ZMod p)) :
    trioR (dil u A) (dil u B) (dil u C) = trioR A B C := by
  unfold trioR; rw [card_dil hu, card_dil hu, card_dil hu]

theorem isTranslate_dil (hu : u ≠ 0) {X Y : Finset (ZMod p)} (h : IsTranslate X Y) :
    IsTranslate (dil u X) (dil u Y) := by
  obtain ⟨t, rfl⟩ := h
  refine ⟨u * t, ?_⟩
  unfold dil; rw [image_image, image_image]
  refine image_congr fun x _ => ?_
  simp only [Function.comp]; ring

theorem isTranslate_dil_iff (hu : u ≠ 0) {X Y : Finset (ZMod p)} :
    IsTranslate (dil u X) (dil u Y) ↔ IsTranslate X Y := by
  refine ⟨fun h => ?_, isTranslate_dil hu⟩
  have := isTranslate_dil (inv_ne_zero hu) h
  rwa [dil_dil hu, dil_dil hu] at this

theorem delta_dil (hu : u ≠ 0) (r : ℤ) (X Y Z : Finset (ZMod p)) :
    delta r (dil u X) (dil u Y) (dil u Z) = delta r X Y Z := by
  have e1 := isTranslate_dil_iff hu (X := X) (Y := Y)
  have e2 := isTranslate_dil_iff hu (X := X) (Y := Z)
  have e3 := isTranslate_dil_iff hu (X := Y) (Y := Z)
  unfold delta
  split_ifs with h1 h2 h2 <;> simp_all [card_dil hu]

theorem coveredBy_dil (hu : u ≠ 0) {d : ZMod p} {L : ℤ} {X : Finset (ZMod p)} (h : CoveredBy d L X) :
    CoveredBy (u * d) L (dil u X) := by
  obtain ⟨a, n, hn, hs⟩ := h
  refine ⟨u * a, n, hn, ?_⟩
  intro x hx
  obtain ⟨y, hy, rfl⟩ := mem_image.1 hx
  obtain ⟨i, hi, rfl⟩ := mem_image.1 (hs hy)
  exact mem_image.2 ⟨i, hi, by ring⟩

theorem admissible_dil (hu : u ≠ 0) {A B C : Finset (ZMod p)} (h : Admissible A B C) :
    Admissible (dil u A) (dil u B) (dil u C) := by
  obtain ⟨hA, hB, hC, hav, cA, cB, cC⟩ := h
  refine ⟨hA.image _, hB.image _, hC.image _, ?_, ?_, ?_, ?_⟩
  · intro a ha b hb c hc e
    rw [mem_dil hu] at ha hb hc
    apply hav _ ha _ hb _ hc
    rw [← mul_add, ← mul_add, e, mul_zero]
  · rw [trioR_dil hu, delta_dil hu, card_dil hu]; exact cA
  · rw [trioR_dil hu, delta_dil hu, card_dil hu]; exact cB
  · rw [trioR_dil hu, delta_dil hu, card_dil hu]; exact cC

theorem solved_dil (hu : u ≠ 0) {r : ℤ} {A B C : Finset (ZMod p)} (h : Solved r A B C) :
    Solved r (dil u A) (dil u B) (dil u C) := by
  obtain ⟨d, hd, hA, hB, hC⟩ := h
  refine ⟨u * d, mul_ne_zero hu hd, ?_, ?_, ?_⟩ <;> rw [card_dil hu] <;> exact coveredBy_dil hu ‹_›

theorem bad_dil (hu : u ≠ 0) {A B C : Finset (ZMod p)} (h : Bad A B C) :
    Bad (dil u A) (dil u B) (dil u C) := by
  refine ⟨admissible_dil hu h.1, fun hs => h.2 ?_⟩
  have := solved_dil (inv_ne_zero hu) hs
  rwa [dil_dil hu, dil_dil hu, dil_dil hu, trioR_dil hu] at this

theorem squares_dil (hu : u ≠ 0) (A B C : Finset (ZMod p)) :
    squares (dil u A) (dil u B) (dil u C) = squares A B C := by
  unfold squares; rw [card_dil hu, card_dil hu, card_dil hu]

/-- **Extremality is invariant under dilation.** -/
theorem extremal_dil (hu : u ≠ 0) {A B C : Finset (ZMod p)} (h : Extremal A B C) :
    Extremal (dil u A) (dil u B) (dil u C) := by
  refine ⟨bad_dil hu h.bad, fun S U V hb => ?_, fun S U V hb hr => ?_⟩
  · have := h.least _ _ _ (bad_dil (inv_ne_zero hu) hb)
    rw [trioR_dil (inv_ne_zero hu)] at this
    rw [trioR_dil hu]; exact this
  · have hb' := bad_dil (inv_ne_zero hu) hb
    have := h.greatest _ _ _ hb' (by rw [trioR_dil (inv_ne_zero hu), hr, trioR_dil hu])
    rw [squares_dil (inv_ne_zero hu)] at this
    rw [squares_dil hu]; exact this

/-- Runs transform under dilation. -/
theorem runs_dil (hu : u ≠ 0) (X : Finset (ZMod p)) (d : ZMod p) :
    BridgePlan.runs (dil u X) (u * d) = BridgePlan.runs X d := by
  unfold BridgePlan.runs
  rw [show dil u X = X.image (u * ·) from rfl, filter_image]
  rw [card_image_of_injective _ (mul_right_injective₀ hu)]
  congr 1
  refine filter_congr fun x _ => ?_
  rw [show u * x - u * d = u * (x - d) by ring]
  exact not_congr ⟨fun h => by
    obtain ⟨y, hy, e⟩ := mem_image.1 h
    rwa [mul_right_injective₀ hu e] at hy, fun h => mem_image.2 ⟨_, h, rfl⟩⟩

/-- Negation as a dilation. -/
theorem dil_neg_one (X : Finset (ZMod p)) : dil (-1) X = X.image (fun x => -x) := by
  unfold dil; refine image_congr fun x _ => ?_; simp

end BridgePlan.Finite2
