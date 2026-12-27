import P.Bridge.Finite2.Runs3.FourRuns

/-!
# Two sides with three runs (`pair3`), for `10 ≤ r`

`pair3R10_of_data`: `Pair3R10` from `TorusR10`, `RigidH`, `DiamPairH` and the certificate data
`AllVerdictsB 3 4`, `AllVerdictsB 3 5` (run counts `(3, 3, c)`, `c = 4, 5`) and the named input
`Triple3R10` (run counts `(3, 3, 3)`). The certificate route does not reach `(3, 3, 3)`: `eA_le` needs
`c ≥ 4` (the smaller trio has excess `r + 3 - c`), and 4 of the 34 canonical `(3, 3)` leaves get no verdict.
-/

open Finset

namespace BridgePlan.Finite2

open LowDensity SysB

variable {p : ℕ} [Fact p.Prime]

/-- Named input: no three sides with three runs each (the run counts `(3, 3, 3)`), for `10 ≤ r`. -/
def Triple3R10 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (A B C : Finset (ZMod p)), Extremal A B C → 10 ≤ trioR A B C →
    ∀ d : ZMod p, d ≠ 0 →
      ¬ (BridgePlan.runs A d = 3 ∧ BridgePlan.runs B d = 3 ∧ BridgePlan.runs C d = 3)

theorem no_pair3 (hR : RigidH) (hD : DiamPairH) (hT : TorusR10) (h3 : Triple3R10)
    (h34 : AllVerdictsB 3 4) (h35 : AllVerdictsB 3 5)
    {A B C : Finset (ZMod p)} (h : Extremal A B C) (hr : 10 ≤ trioR A B C)
    (hA : BridgePlan.runs A 1 = 3) (hB : BridgePlan.runs B 1 = 3) : False := by
  have hC3 : 3 ≤ BridgePlan.runs C 1 :=
    hT p C A B h.swap23.swap12 (by rw [Finite.trioR_swap12, Finite.trioR_swap23]; exact hr) 1 one_ne_zero
  have hC4 : 4 ≤ BridgePlan.runs C 1 := by
    have := h3 p A B C h hr 1 one_ne_zero
    by_contra hlt; exact this ⟨hA, hB, by omega⟩
  have heA := eA_le hD h (by omega) hA hC4
  obtain ⟨⟨hAne, hBne, hCne, -, cA, -, -⟩, -⟩ := h.bad
  have hδA := Finite.delta_nonneg' (trioR A B C) A B C
  obtain ⟨hAp, hBp, hCp⟩ := card_lt_p h (by omega)
  have hWne : (A.image (fun x => -x)).Nonempty := hAne.image _
  obtain ⟨cW, hcW⟩ := exists_not_mem (X := A.image (fun x => -x))
    (by rw [card_image_of_injective _ neg_injective]; exact hAp)
  obtain ⟨cB, hcB⟩ := exists_not_mem hBp
  obtain ⟨cC, hcC⟩ := exists_not_mem hCp
  obtain ⟨-, ⟨RW⟩⟩ := exists_runLift _ hWne cW hcW
  obtain ⟨hb0, ⟨RB⟩⟩ := exists_runLift _ hBne cB hcB
  obtain ⟨hc0, ⟨RC⟩⟩ := exists_runLift _ hCne cC hcC
  rw [runs_neg, hA] at RW
  rw [hB] at RB
  rcases (show BridgePlan.runs C 1 = 4 ∨ BridgePlan.runs C 1 = 5 by omega)
    with e | e
  · rw [e] at RC heA
    exact certsB_sound hR hD h34 h hr (by norm_num) (by norm_num) RW RB RC (by push_cast at heA ⊢; exact heA)
  · rw [e] at RC heA
    exact certsB_sound hR hD h35 h hr (by norm_num) (by norm_num) RW RB RC (by push_cast at heA ⊢; exact heA)

/-- **`pair3` for `10 ≤ r`**, from the certificate data `(3, 3, c)`, `c = 3, 4, 5`. -/
theorem pair3R10_of_data (hR : RigidH) (hD : DiamPairH) (hT : TorusR10) (h3 : Triple3R10)
    (h34 : AllVerdictsB 3 4) (h35 : AllVerdictsB 3 5) : Pair3R10 := by
  intro p _ A B C h hr d hd ⟨hA, hB⟩
  have hu : d⁻¹ ≠ 0 := inv_ne_zero hd
  have h' := extremal_dil hu h
  have hr' : 10 ≤ trioR (dil d⁻¹ A) (dil d⁻¹ B) (dil d⁻¹ C) := by rw [trioR_dil hu]; exact hr
  have hA' := runs_dil hu A d
  have hB' := runs_dil hu B d
  rw [inv_mul_cancel₀ hd] at hA' hB'
  exact no_pair3 hR hD hT h3 h34 h35 h' hr' (by omega) (by omega)

end BridgePlan.Finite2
