import P.Bridge.Finite.SpUneq

/-!
# 2.3b `loss_ge_two` (w4.tex `thm:split`)

A lift of loss at most one is normalized (`normLift_exists`), moved with the trio by a common affine
map (`Extremal.affine`); loss zero is excluded (`loss_pos`), and at loss one the lift is rigid
(`rigid_loss_one`): equal diameters are excluded via Prop Q (`SD.eq_false`), unequal ones via the
WRAP core and the missing class (`SD.lt_false`).
-/

open Finset
open scoped Pointwise

namespace BridgePlan.Finite

open LowDensity

set_option linter.unusedSectionVars false

variable {p : ℕ} [Fact p.Prime]

theorem card_add_aff (X Y : Finset (ZMod p)) {u : ZMod p} (hu : u ≠ 0) (t t' : ZMod p) :
    (X.image (aff u t) + Y.image (aff u t')).card = (X + Y).card := by
  have : X.image (aff u t) + Y.image (aff u t') = (X + Y).image (aff u (t + t')) := by
    ext z; simp only [mem_add, mem_image]
    constructor
    · rintro ⟨_, ⟨x, hx, rfl⟩, _, ⟨y, hy, rfl⟩, rfl⟩
      exact ⟨x + y, ⟨x, hx, y, hy, rfl⟩, by unfold aff; ring⟩
    · rintro ⟨_, ⟨x, hx, y, hy, rfl⟩, rfl⟩
      exact ⟨_, ⟨x, hx, rfl⟩, _, ⟨y, hy, rfl⟩, by unfold aff; ring⟩
  rw [this, card_image_aff _ hu]

namespace SD

variable {X Y Z : Finset (ZMod p)} {A B : Finset ℤ} {m : ℤ}

theorem swap_eq (h : SD X Y Z A B m m) : SD Y X Z B A m m :=
  ⟨h.ext.swap12, by have := h.hr; unfold trioR at this ⊢; linarith, h.hZY, h.hZX, h.hB, h.hA,
    h.bB, h.bA, h.h0B, h.hmB, h.h0A, h.hlA, le_rfl, by rw [union_comm]; exact h.hgcd,
    by rw [add_comm B, add_comm Y]; exact h.hloss⟩

/-- **Equal diameters are impossible.** -/
theorem eq_false (hK : KneserRes) (hKem : KempermanHyp) (h : SD X Y Z A B m m)
    (hRig : Rigid A B) : False := by
  rcases le_total X.card Y.card with hle | hle
  · exact h.eq_false_le hK hKem hle hRig
  · exact h.swap_eq.eq_false_le hK hKem hle (rigid_swap hRig)

end SD

/-- **2.3b, `loss_ge_two`.** -/
theorem loss_ge_two_proof (hV : VosperHyp p) (hI : IntDiamHyp) (hN : NoIntIsoHyp p)
    (hDP : DiamPairHyp p) (hF : FourRunsHyp p) (hK : KneserRes) (hKem : KempermanHyp)
    {A B C : Finset (ZMod p)} (h : Extremal A B C) (hab : A.card ≤ B.card)
    (hbc : B.card ≤ C.card) (hr : 10 ≤ trioR A B C) (U' V' : Finset ℤ) (hU : IsLift U' A)
    (hV' : IsLift V' B) : 2 ≤ loss U' V' A B := by
  by_contra hlt
  push Not at hlt
  obtain ⟨⟨-, -, -, -, hcA, hcB, -⟩, -⟩ := h.bad
  have hdA : 0 ≤ delta (trioR A B C) A B C := by unfold delta; split_ifs <;> norm_num
  have hdB : 0 ≤ delta (trioR A B C) B A C := by unfold delta; split_ifs <;> norm_num
  have hA2 : 2 ≤ A.card := by omega
  obtain ⟨A0, B0, l, m, u, t, t', hNL⟩ := normLift_exists hA2 hU hV' (by omega)
  -- the core, for either orientation
  have core : ∀ (S1 S2 : Finset (ZMod p)), Extremal S1 S2 C → S1.card ≤ C.card →
      S2.card ≤ C.card → trioR S1 S2 C = trioR A B C → (S1 + S2).card = (A + B).card →
      IsNormLift S1 S2 (loss U' V' A B) A0 B0 l m u t t' → False := by
    intro S1 S2 hS h1 h2 hRe hsum hN'
    obtain ⟨hu, bA, bB, h0A, hlA, h0B, hmB, hlm, hgcd, hLA, hLB, hl⟩ := hN'
    set X := S1.image (aff u t)
    set Y := S2.image (aff u t')
    set Z := C.image (aff u (-t - t'))
    have hext : Extremal X Y Z := hS.affine hu t t' (-t - t') (by ring)
    have hR : trioR X Y Z = trioR A B C := by rw [trioR_aff S1 S2 C hu, hRe]
    have hXY : (X + Y).card = (A + B).card := by rw [card_add_aff S1 S2 hu, hsum]
    have hpos := loss_pos hN hext (by omega) hLA hLB
    have hloss : (A0 + B0).card = (X + Y).card + 1 := by
      unfold loss at hlt hl
      rw [hXY] at hpos ⊢
      omega
    have hsd : SD X Y Z A0 B0 l m := ⟨hext, by omega, by rw [card_image_aff _ hu, card_image_aff _ hu]; exact h1,
      by rw [card_image_aff _ hu, card_image_aff _ hu]; exact h2, hLA, hLB, bA, bB, h0A, hlA, h0B, hmB,
      hlm, hgcd, hloss⟩
    have hRig := rigid_loss_one hV hI hN hext (by omega) hLA hLB hloss
    rcases lt_or_eq_of_le hlm with hlt' | heq
    · exact hsd.lt_false hK hKem hN hI hF hDP hlt' hRig
    · subst heq; exact hsd.eq_false hK hKem hRig
  rcases hNL with hN1 | hN2
  · exact core A B h (by omega) hbc rfl rfl hN1
  · exact core B A h.swap12 hbc (by omega) (by unfold trioR; ring) (by rw [add_comm]) hN2

end BridgePlan.Finite
