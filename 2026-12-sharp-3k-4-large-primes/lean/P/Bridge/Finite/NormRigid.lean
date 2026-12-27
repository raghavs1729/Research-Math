import P.Bridge.Finite.MinRig3
import P.Bridge.Finite.LossFinal

/-!
# Inputs (I2), (I3) of w4b at loss two

`normRigid`: a lift of loss two of the two smaller sides gives a normalized lift of loss two (either
orientation) that is rigid: by `loss_ge_two` every lift of the transformed pair has loss at least
two, so the normalized lift is minimizing, and `rigid_min` applies. `EqSizeHyp` is the remaining
clause of `NormLiftHyp` (w4b input (I4) for `l = m`; Finding 3), and `normLift_of` assembles
`NormLiftHyp` from it.
-/

open Finset
open scoped Pointwise

namespace BridgePlan.Finite

open LowDensity

set_option linter.unusedSectionVars false

variable {p : ℕ} [Fact p.Prime]

variable (p) in
/-- w4b input (I4) for equal diameters at loss two (no written proof in w4.tex; Finding 3). -/
def EqSizeHyp : Prop :=
  ∀ X Y Z : Finset (ZMod p), Extremal X Y Z → X.card ≤ Y.card → Y.card ≤ Z.card →
    10 ≤ trioR X Y Z → ∀ (A B : Finset ℤ) (l m : ℤ) (u t t' : ZMod p),
      (IsNormLift X Y 2 A B l m u t t' ∨ IsNormLift Y X 2 A B l m u t t') → Rigid A B → l = m →
        (A.card : ℤ) ≤ trioR X Y Z + 4 ∧ (B.card : ℤ) ≤ trioR X Y Z + 4

/-- `loss_ge_two` for two sides each at most the third. -/
theorem loss_ge_two_sym (hV : VosperHyp p) (hI : IntDiamHyp) (hN : NoIntIsoHyp p)
    (hDP : DiamPairHyp p) (hF : FourRunsHyp p) (hK : KneserRes) (hKem : KempermanHyp)
    {X Y Z : Finset (ZMod p)} (h : Extremal X Y Z) (hX : X.card ≤ Z.card) (hY : Y.card ≤ Z.card)
    (hr : 10 ≤ trioR X Y Z) (U V : Finset ℤ) (hU : IsLift U X) (hV' : IsLift V Y) :
    2 ≤ loss U V X Y := by
  rcases le_total X.card Y.card with hle | hle
  · exact loss_ge_two_proof hV hI hN hDP hF hK hKem h hle hY hr U V hU hV'
  · have := loss_ge_two_proof hV hI hN hDP hF hK hKem h.swap12 hle hX
      (by unfold trioR at hr ⊢; linarith) V U hV' hU
    unfold loss at this ⊢; rw [add_comm V, add_comm Y] at this; exact this

/-- **(I2) and (I3) at loss two.** -/
theorem normRigid (hV : VosperHyp p) (hI : IntDiamHyp) (hN : NoIntIsoHyp p)
    (hDP : DiamPairHyp p) (hF : FourRunsHyp p) (hK : KneserRes) (hKem : KempermanHyp)
    {X Y Z : Finset (ZMod p)} (h : Extremal X Y Z) (hab : X.card ≤ Y.card) (hbc : Y.card ≤ Z.card)
    (hr : 10 ≤ trioR X Y Z) {U' V' : Finset ℤ} (hU : IsLift U' X) (hV' : IsLift V' Y)
    (hl : loss U' V' X Y = 2) :
    ∃ (A B : Finset ℤ) (l m : ℤ) (u t t' : ZMod p),
      (IsNormLift X Y 2 A B l m u t t' ∨ IsNormLift Y X 2 A B l m u t t') ∧ Rigid A B := by
  obtain ⟨⟨-, -, -, -, hcX, hcY, -⟩, -⟩ := h.bad
  have hdX : 0 ≤ delta (trioR X Y Z) X Y Z := by unfold delta; split_ifs <;> norm_num
  have hdY : 0 ≤ delta (trioR X Y Z) Y X Z := by unfold delta; split_ifs <;> norm_num
  obtain ⟨A, B, l, m, u, t, t', hNL⟩ := normLift_exists (by omega) hU hV' (by omega)
  rw [hl] at hNL
  refine ⟨A, B, l, m, u, t, t', hNL, ?_⟩
  have core : ∀ (S1 S2 : Finset (ZMod p)), Extremal S1 S2 Z → S1.card ≤ Z.card →
      S2.card ≤ Z.card → trioR S1 S2 Z = trioR X Y Z → 2 ≤ S1.card →
      IsNormLift S1 S2 2 A B l m u t t' → Rigid A B := by
    intro S1 S2 hS h1 h2 hRe hS2 hN'
    obtain ⟨hu, -, -, -, -, h0B, -, -, -, hLA, hLB, hloss⟩ := hN'
    have hext := hS.affine hu t t' (-t - t') (by ring)
    have hR : trioR (S1.image (aff u t)) (S2.image (aff u t')) (Z.image (aff u (-t - t'))) =
        trioR X Y Z := by rw [trioR_aff S1 S2 Z hu, hRe]
    have hmin : ∀ U V : Finset ℤ, IsLift U (S1.image (aff u t)) → IsLift V (S2.image (aff u t')) →
        loss A B (S1.image (aff u t)) (S2.image (aff u t')) ≤
          loss U V (S1.image (aff u t)) (S2.image (aff u t')) := by
      intro U V hU1 hV1
      have h2 := loss_ge_two_sym hV hI hN hDP hF hK hKem hext
        (by rw [card_image_aff _ hu, card_image_aff _ hu]; exact h1)
        (by rw [card_image_aff _ hu, card_image_aff _ hu]; exact h2) (by rw [hR]; exact hr) U V hU1 hV1
      have : loss A B (S1.image (aff u t)) (S2.image (aff u t')) = 2 := by
        unfold loss; rw [card_add_aff S1 S2 hu]; exact hloss
      omega
    have hB1 : 1 ≤ (S2.image (aff u t')).card := by
      rw [← hLB.2]; exact card_pos.2 ⟨0, h0B⟩
    exact rigid_min hV hI hext (by rw [hR]; omega) hLA hLB hmin (by rw [card_image_aff _ hu]; exact hS2)
      hB1
  rcases hNL with hN1 | hN2
  · exact core X Y h (by omega) hbc rfl (by omega) hN1
  · exact core Y X h.swap12 hbc (by omega) (by unfold trioR; ring) (by omega) hN2

/-- **`NormLiftHyp`** from `EqSizeHyp`. -/
theorem normLift_of (hV : VosperHyp p) (hI : IntDiamHyp) (hN : NoIntIsoHyp p)
    (hDP : DiamPairHyp p) (hF : FourRunsHyp p) (hK : KneserRes) (hKem : KempermanHyp)
    (hES : EqSizeHyp p) : NormLiftHyp p := by
  intro X Y Z h hab hbc hr ⟨U', V', hU, hV', hl⟩
  obtain ⟨A, B, l, m, u, t, t', hNL, hRig⟩ := normRigid hV hI hN hDP hF hK hKem h hab hbc hr hU hV' hl
  exact ⟨A, B, l, m, u, t, t', hNL, hRig, fun hlm => hES X Y Z h hab hbc hr A B l m u t t' hNL hRig hlm⟩

end BridgePlan.Finite
