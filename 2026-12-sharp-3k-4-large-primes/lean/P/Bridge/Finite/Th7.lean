import P.Bridge.Finite.Th6
import P.Bridge.Finite.MinRig3
import P.Bridge.Finite.SpFinal

/-!
# THRESHOLD (2.3d, `loss_ge_threshold`) from `thm:minimum` and the identical-lift case

`threshold_of`: from a lift of loss `< a − r − 1` pass to a minimizing lift (loss `e ≥ 2`,
`loss_ge_two`), normalize it (`normLift_exists`), transfer minimality (`min_transfer`), so the
normalized lift is rigid (`rigid_min`). With `l < m`, `thm:minimum`(a) (`SE.lt_false`) excludes
`a ≥ r + e + 2`; with `l = m`, `thm:minimum` with `d = 1` (`SE.eq_main`) leaves only identical
lifts `A = B` of size `r + e + 2` (w4.tex `lem:identical`), which the named input `IdentHyp`
excludes (w4.tex `lem:thconf` and the threshold lemmas).
-/

open Finset
open scoped Pointwise

namespace BridgePlan.Finite

open LowDensity

set_option linter.unusedSectionVars false

variable {p : ℕ} [Fact p.Prime]

variable (p) in
/-- The identical-lift case of THRESHOLD (w4.tex `lem:thconf` with Lemmas `thperiodic`, `thshort`,
`thcrit`, `th2u`, `th2uend`, `thlast`): a rigid normalized lift `A = B ⊆ [0, m]` of loss `e ≥ 2`
of two sets of size `r + e + 2` is impossible. -/
def IdentHyp : Prop :=
  ∀ X Y Z : Finset (ZMod p), Extremal X Y Z → 10 ≤ trioR X Y Z →
    ∀ (A : Finset ℤ) (m e : ℤ), SE X Y Z A A m m e → Rigid A A → 2 ≤ e →
      (X.card : ℤ) = trioR X Y Z + e + 2 → False

namespace SE

variable {X Y Z : Finset (ZMod p)} {A B : Finset ℤ} {m e : ℤ}

theorem swap_eq (h : SE X Y Z A B m m e) : SE Y X Z B A m m e :=
  ⟨h.ext.swap12, by have := h.hr; unfold trioR at this ⊢; linarith, h.hZY, h.hZX, h.hB, h.hA,
    h.bB, h.bA, h.h0B, h.hmB, h.h0A, h.hlA, le_rfl, by rw [union_comm]; exact h.hgcd,
    by rw [add_comm B, add_comm Y]; exact h.hloss⟩

end SE

set_option maxHeartbeats 1600000 in
/-- **2.3d, `loss_ge_threshold`**, from the identical-lift case. -/
theorem threshold_of (hV : VosperHyp p) (hI : IntDiamHyp) (hK : KneserRes) (hKem : KempermanHyp)
    (hDP : DiamPairHyp p) (hL2 : LossGeTwoHyp p) (hId : IdentHyp p) : ThresholdHyp p := by
  intro A B C h hab hbc hr U' V' hU hV'
  by_contra hlt
  push Not at hlt
  obtain ⟨⟨-, -, -, -, hcA, hcB, -⟩, -⟩ := h.bad
  have hdA : 0 ≤ delta (trioR A B C) A B C := by unfold delta; split_ifs <;> norm_num
  have hdB : 0 ≤ delta (trioR A B C) B A C := by unfold delta; split_ifs <;> norm_num
  obtain ⟨U0, V0, hU0, hV0, hle, hmin⟩ := exists_min_lift hU hV'
  set e := loss U0 V0 A B with he
  have he2 : 2 ≤ e := hL2 A B C h hab hbc hr U0 V0 hU0 hV0
  have hmin' : ∀ U V : Finset ℤ, IsLift U A → IsLift V B → e ≤ loss U V A B := hmin
  obtain ⟨A0, B0, l, m, u, t, t', hNL⟩ := normLift_exists (by omega) hU0 hV0 (by omega)
  have core : ∀ (S1 S2 : Finset (ZMod p)), Extremal S1 S2 C → S1.card ≤ C.card →
      S2.card ≤ C.card → trioR S1 S2 C = trioR A B C → (S1 + S2).card = (A + B).card →
      A.card ≤ S1.card → A.card ≤ S2.card →
      (∀ U V : Finset ℤ, IsLift U S1 → IsLift V S2 → e ≤ loss U V S1 S2) →
      IsNormLift S1 S2 e A0 B0 l m u t t' → False := by
    intro S1 S2 hS h1 h2 hRe hsum hA1 hA2 hminS hN'
    obtain ⟨hu, bA, bB, h0A, hlA, h0B, hmB, hlm, hgcd, hLA, hLB, hl⟩ := hN'
    set X := S1.image (aff u t)
    set Y := S2.image (aff u t')
    set Z := C.image (aff u (-t - t'))
    have hext : Extremal X Y Z := hS.affine hu t t' (-t - t') (by ring)
    have hR : trioR X Y Z = trioR A B C := by rw [trioR_aff S1 S2 C hu, hRe]
    have hXY : (X + Y).card = (A + B).card := by rw [card_add_aff S1 S2 hu, hsum]
    have hcX : X.card = S1.card := card_image_aff _ hu t
    have hcY : Y.card = S2.card := card_image_aff _ hu t'
    have hcZ : Z.card = C.card := card_image_aff _ hu (-t - t')
    have hloss : ((A0 + B0).card : ℤ) = (X + Y).card + e := by
      rw [hXY]; rw [← hsum]; omega
    have se : SE X Y Z A0 B0 l m e := ⟨hext, by omega, by omega, by omega, hLA, hLB, bA, bB,
      h0A, hlA, h0B, hmB, hlm, hgcd, hloss⟩
    have hminX := min_transfer hminS hu t t'
    have hRig : Rigid A0 B0 := by
      refine rigid_min hV hI hext (by omega) hLA hLB (fun U V hU1 hV1 => ?_) (by omega) (by omega)
      have h3 : e ≤ loss U V X Y := hminX U V hU1 hV1
      have e1 : loss A0 B0 X Y = e := by unfold loss; omega
      rw [e1]; exact h3
    have hRY : trioR Y X Z = trioR A B C := by rw [trioR_swap12, hR]
    have hlt2 : e + trioR A B C + 2 ≤ (A.card : ℤ) := by omega
    rcases lt_or_eq_of_le hlm with hlt' | heq
    · exact se.lt_false hK hKem hDP hlt' he2 (by omega) hRig
    · subst heq
      rcases le_total X.card Y.card with hXYc | hXYc
      · obtain ⟨hAB, hXc⟩ := se.eq_main hK hKem hL2 hXYc he2 (by omega) (by omega) hRig
        subst hAB
        exact hId X Y Z hext (by omega) A0 l e se hRig he2 hXc
      · obtain ⟨hAB, hYc⟩ := se.swap_eq.eq_main hK hKem hL2 hXYc he2
          (by rw [hRY]; omega) (by rw [hRY]; omega) (rigid_swap hRig)
        subst hAB
        exact hId Y X Z hext.swap12 (by rw [hRY]; omega) B0 l e se.swap_eq
          (rigid_swap hRig) he2 hYc
  rcases hNL with hN1 | hN2
  · exact core A B h (by omega) hbc rfl rfl le_rfl hab hmin' hN1
  · refine core B A h.swap12 hbc (by omega) (by unfold trioR; ring) (by rw [add_comm]) hab le_rfl
      (fun U V hU1 hV1 => ?_) hN2
    have := hmin' V U hV1 hU1
    unfold loss at this ⊢; rw [add_comm U, add_comm B]; exact this

end BridgePlan.Finite
