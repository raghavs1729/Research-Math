import P.Bridge.Finite.RigCor
import P.Bridge.Finite.SpNorm

/-!
# Lifts of loss at most one (w4.tex `lem:splitpull`)

For lifts `A, B` of two sides `X, Y` of an extremal failure (`r ≥ 1`):
* loss `0` is an integer isomorphism, excluded by `NoIntIsoHyp` (`loss_pos`);
* at loss `1` the integer sumset has exactly one congruent pair `s₁ ≠ s₂`; subtracting `κ x`,
  `κ y` with `κ = (h(s₁) − h(s₂))/(s₁ − s₂)` turns any rational height on `(A, B)` into a height on
  `(X, Y)`, constant by `rigid_rational`; so `Rigid A B` (`rigid_loss_one`).
-/

open Finset
open scoped Pointwise

namespace BridgePlan.Finite

open LowDensity

set_option linter.unusedSectionVars false

variable {p : ℕ} [Fact p.Prime]

open Classical in
/-- The lift of a residue in `A`. -/
noncomputable def liftOf (A : Finset ℤ) (z : ZMod p) : ℤ :=
  if h : ∃ a ∈ A, (a : ZMod p) = z then h.choose else 0

theorem isLift_inj {A : Finset ℤ} {X : Finset (ZMod p)} (hA : IsLift A X) :
    Set.InjOn (fun a : ℤ => (a : ZMod p)) A := by
  obtain ⟨hi, hc⟩ := hA
  exact injOn_of_card_image_eq (by rw [hi, hc])

theorem liftOf_mem {A : Finset ℤ} {X : Finset (ZMod p)} (hA : IsLift A X) {z : ZMod p}
    (hz : z ∈ X) : liftOf A z ∈ A ∧ ((liftOf A z : ℤ) : ZMod p) = z := by
  have hex : ∃ a ∈ A, (a : ZMod p) = z := by
    rw [← hA.1] at hz; obtain ⟨a, ha, e⟩ := mem_image.1 hz; exact ⟨a, ha, e⟩
  unfold liftOf
  rw [dif_pos hex]
  exact hex.choose_spec

theorem liftOf_cast {A : Finset ℤ} {X : Finset (ZMod p)} (hA : IsLift A X) {a : ℤ} (ha : a ∈ A) :
    liftOf A (a : ZMod p) = a := by
  have hz : (a : ZMod p) ∈ X := by rw [← hA.1]; exact mem_image_of_mem _ ha
  obtain ⟨h1, h2⟩ := liftOf_mem hA hz
  exact isLift_inj hA h1 ha h2

theorem image_cast_add {A B : Finset ℤ} {X Y : Finset (ZMod p)} (hA : IsLift A X) (hB : IsLift B Y) :
    (A + B).image (fun z : ℤ => (z : ZMod p)) = X + Y := by
  rw [← hA.1, ← hB.1]
  exact image_add (Int.castAddHom (ZMod p))

/-- A single collision. -/
theorem one_collision {S : Finset ℤ} {T : Finset (ZMod p)} (hT : S.image (fun z : ℤ => (z : ZMod p)) = T)
    (hc : S.card = T.card + 1) :
    ∃ s1 ∈ S, ∃ s2 ∈ S, s1 ≠ s2 ∧ (s1 : ZMod p) = (s2 : ZMod p) ∧
      ∀ x ∈ S, ∀ y ∈ S, x ≠ y → (x : ZMod p) = (y : ZMod p) →
        (x = s1 ∧ y = s2) ∨ (x = s2 ∧ y = s1) := by
  have hni : ¬ Set.InjOn (fun z : ℤ => (z : ZMod p)) S := by
    intro hinj
    have := card_image_of_injOn hinj
    rw [hT] at this; omega
  simp only [Set.InjOn, not_forall] at hni
  obtain ⟨s1, hs1, s2, hs2, he, hne⟩ := hni
  refine ⟨s1, hs1, s2, hs2, hne, he, ?_⟩
  have himg : (S.erase s2).image (fun z : ℤ => (z : ZMod p)) = T := by
    rw [← hT]
    ext w; simp only [mem_image, mem_erase]
    constructor
    · rintro ⟨x, ⟨-, hx⟩, rfl⟩; exact ⟨x, hx, rfl⟩
    · rintro ⟨x, hx, rfl⟩
      by_cases hx2 : x = s2
      · exact ⟨s1, ⟨hne, hs1⟩, by rw [hx2]; exact he⟩
      · exact ⟨x, ⟨hx2, hx⟩, rfl⟩
  have hinj : Set.InjOn (fun z : ℤ => (z : ZMod p)) (S.erase s2) :=
    injOn_of_card_image_eq (by rw [himg, card_erase_of_mem hs2]; omega)
  intro x hx y hy hxy e
  by_cases hx2 : x = s2
  · right; refine ⟨hx2, ?_⟩
    by_contra hy1
    have hy2 : y ≠ s2 := fun h => hxy (hx2.trans h.symm)
    exact hy1 (hinj (mem_erase.2 ⟨hy2, hy⟩) (mem_erase.2 ⟨hne, hs1⟩)
      (by simp only; rw [← e, hx2, ← he]))
  · left
    have hy2 : y = s2 := by
      by_contra hy2
      exact hxy (hinj (mem_erase.2 ⟨hx2, hx⟩) (mem_erase.2 ⟨hy2, hy⟩) e)
    refine ⟨?_, hy2⟩
    exact hinj (mem_erase.2 ⟨hx2, hx⟩) (mem_erase.2 ⟨hne, hs1⟩) (by simp only; rw [e, hy2, ← he])

/-- **Loss zero is impossible.** -/
theorem loss_pos (hN : NoIntIsoHyp p) {X Y Z : Finset (ZMod p)} (h : Extremal X Y Z)
    (hr : 1 ≤ trioR X Y Z) {A B : Finset ℤ} (hA : IsLift A X) (hB : IsLift B Y) :
    (X + Y).card < (A + B).card := by
  have himg := image_cast_add hA hB
  have hle : (X + Y).card ≤ (A + B).card := by rw [← himg]; exact card_image_le
  by_contra hcon
  have heq : (A + B).card = (X + Y).card := by omega
  have hinj : Set.InjOn (fun z : ℤ => (z : ZMod p)) ((A + B : Finset ℤ) : Set ℤ) :=
    injOn_of_card_image_eq (by rw [himg, heq])
  have h' : Extremal Z X Y := h.swap23.swap12
  have hr' : 1 ≤ trioR Z X Y := by unfold trioR at hr ⊢; linarith
  apply hN Z X Y h' hr' (liftOf A) (liftOf B)
  · intro z hz z' hz' e
    rw [← (liftOf_mem hA hz).2, ← (liftOf_mem hA hz').2, e]
  · intro z hz z' hz' e
    rw [← (liftOf_mem hB hz).2, ← (liftOf_mem hB hz').2, e]
  · intro z hz z' hz' w hw w' hw'
    obtain ⟨a1, c1⟩ := liftOf_mem hA hz
    obtain ⟨a2, c2⟩ := liftOf_mem hA hz'
    obtain ⟨b1, d1⟩ := liftOf_mem hB hw
    obtain ⟨b2, d2⟩ := liftOf_mem hB hw'
    constructor
    · intro e
      apply hinj (add_mem_add a1 b1) (add_mem_add a2 b2)
      push_cast; rw [c1, c2, d1, d2, e]
    · intro e
      have := congrArg (fun s : ℤ => (s : ZMod p)) e
      push_cast at this
      rwa [c1, c2, d1, d2] at this

/-- **At loss one the lift is rigid.** -/
theorem rigid_loss_one (hV : VosperHyp p) (hI : IntDiamHyp) (hN : NoIntIsoHyp p)
    {X Y Z : Finset (ZMod p)} (h : Extremal X Y Z) (hr : 1 ≤ trioR X Y Z) {A B : Finset ℤ}
    (hA : IsLift A X) (hB : IsLift B Y) (hloss : (A + B).card = (X + Y).card + 1) : Rigid A B := by
  obtain ⟨s1, hs1, s2, hs2, hne, hcong, huniq⟩ := one_collision (image_cast_add hA hB) hloss
  obtain ⟨x1, hx1, y1, hy1, rfl⟩ := mem_add.1 hs1
  obtain ⟨x2, hx2, y2, hy2, rfl⟩ := mem_add.1 hs2
  intro f g hfg
  set κ : ℚ := (f x1 + g y1 - (f x2 + g y2)) / ((x1 + y1 : ℤ) - (x2 + y2 : ℤ)) with hκ
  have hden : ((x1 + y1 : ℤ) : ℚ) - ((x2 + y2 : ℤ) : ℚ) ≠ 0 := by
    intro h0; apply hne; exact_mod_cast sub_eq_zero.1 h0
  set f' : ℤ → ℚ := fun x => f x - κ * x with hf'
  set g' : ℤ → ℚ := fun y => g y - κ * y with hg'
  have hfg' : ∀ x ∈ A, ∀ x' ∈ A, ∀ y ∈ B, ∀ y' ∈ B, x + y = x' + y' → f' x + g' y = f' x' + g' y' := by
    intro x hx x' hx' y hy y' hy' e
    have := hfg x hx x' hx' y hy y' hy' e
    simp only [hf', hg']
    have e' : ((x : ℚ) + y) = (x' : ℚ) + y' := by exact_mod_cast e
    linear_combination this - κ * e'
  have h12 : f' x1 + g' y1 = f' x2 + g' y2 := by
    simp only [hf', hg', hκ]
    push_cast at hden ⊢
    field_simp
    ring
  -- the transported height
  set F : ZMod p → ℚ := fun z => f' (liftOf A z) with hF
  set G : ZMod p → ℚ := fun w => g' (liftOf B w) with hG
  have hFG : ∀ z ∈ X, ∀ z' ∈ X, ∀ w ∈ Y, ∀ w' ∈ Y, z + w = z' + w' → F z + G w = F z' + G w' := by
    intro z hz z' hz' w hw w' hw' e
    obtain ⟨a1, c1⟩ := liftOf_mem hA hz
    obtain ⟨a2, c2⟩ := liftOf_mem hA hz'
    obtain ⟨b1, d1⟩ := liftOf_mem hB hw
    obtain ⟨b2, d2⟩ := liftOf_mem hB hw'
    simp only [hF, hG]
    have hc : ((liftOf A z + liftOf B w : ℤ) : ZMod p) = ((liftOf A z' + liftOf B w' : ℤ) : ZMod p) := by
      push_cast; rw [c1, c2, d1, d2, e]
    by_cases hs : liftOf A z + liftOf B w = liftOf A z' + liftOf B w'
    · exact hfg' _ a1 _ a2 _ b1 _ b2 hs
    · rcases huniq _ (add_mem_add a1 b1) _ (add_mem_add a2 b2) hs hc with ⟨e1, e2⟩ | ⟨e1, e2⟩
      · rw [hfg' _ a1 _ hx1 _ b1 _ hy1 e1, hfg' _ a2 _ hx2 _ b2 _ hy2 e2]; exact h12
      · rw [hfg' _ a1 _ hx2 _ b1 _ hy2 e1, hfg' _ a2 _ hx1 _ b2 _ hy1 e2]; exact h12.symm
  have h' : Extremal Z X Y := h.swap23.swap12
  have hr' : 1 ≤ trioR Z X Y := by unfold trioR at hr ⊢; linarith
  obtain ⟨hFc, hGc⟩ := rigid_rational_proof hV hI hN h' hr' F G hFG
  refine ⟨κ, f' x1, g' y1, fun x hx => ?_, fun y hy => ?_⟩
  · have hxX : (x : ZMod p) ∈ X := by rw [← hA.1]; exact mem_image_of_mem _ hx
    have hx1X : (x1 : ZMod p) ∈ X := by rw [← hA.1]; exact mem_image_of_mem _ hx1
    have := hFc _ hxX _ hx1X
    simp only [hF] at this
    rw [liftOf_cast hA hx, liftOf_cast hA hx1] at this
    simp only [hf'] at this
    linarith
  · have hyY : (y : ZMod p) ∈ Y := by rw [← hB.1]; exact mem_image_of_mem _ hy
    have hy1Y : (y1 : ZMod p) ∈ Y := by rw [← hB.1]; exact mem_image_of_mem _ hy1
    have := hGc _ hyY _ hy1Y
    simp only [hG] at this
    rw [liftOf_cast hB hy, liftOf_cast hB hy1] at this
    simp only [hg'] at this
    linarith

end BridgePlan.Finite
