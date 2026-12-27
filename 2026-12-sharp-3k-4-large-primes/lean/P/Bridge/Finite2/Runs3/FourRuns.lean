import P.Bridge.Finite2.Runs3.CertsB
import P.Bridge.Finite2.Runs3.Counts

/-!
# Four runs (Prop. `fourruns`), reduced to the certificates and named inputs

`four_runs_r10`: every side of an extremal failure with `10 ≤ r` has at least four runs in every
direction `d ≠ 0`, from
* `TorusR10` (`torus` for `10 ≤ r`), `Pair3R10` (`pair3` for `10 ≤ r`),
* `RigidH` (`rigid_rational`), `DiamPairH` (`diam_pair`),
* `AllVerdictsB 4 4`, `AllVerdictsB 4 5`, `AllVerdictsB 5 5` (the certificate data, kernel-checked).
The use of `FourRunsHyp` in the chain (`Finite/W4bUnequal.lean`) is under `10 ≤ r` (Finding 1).
-/

open Finset

namespace BridgePlan.Finite2

open LowDensity SysB

/-- `torus` (2.2) for `10 ≤ r`. -/
def TorusR10 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (A B C : Finset (ZMod p)), Extremal A B C → 10 ≤ trioR A B C →
    ∀ d : ZMod p, d ≠ 0 → 3 ≤ BridgePlan.runs A d

/-- `pair3` (2.2) for `10 ≤ r`. -/
def Pair3R10 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (A B C : Finset (ZMod p)), Extremal A B C → 10 ≤ trioR A B C →
    ∀ d : ZMod p, d ≠ 0 → ¬ (BridgePlan.runs A d = 3 ∧ BridgePlan.runs B d = 3)

variable {p : ℕ} [Fact p.Prime]

theorem runs_neg (A : Finset (ZMod p)) : BridgePlan.runs (A.image (fun x => -x)) 1 = BridgePlan.runs A 1 := by
  classical
  unfold BridgePlan.runs
  have e1 : ((A.image (fun x => -x)).filter fun x => x - 1 ∉ A.image (fun x => -x)) =
      (A.filter fun y => y + 1 ∉ A).image (fun x => -x) := by
    ext x; simp only [mem_filter, mem_image]
    constructor
    · rintro ⟨⟨y, hy, rfl⟩, h⟩
      exact ⟨y, ⟨hy, fun h' => h ⟨y + 1, h', by ring⟩⟩, rfl⟩
    · rintro ⟨y, ⟨hy, h⟩, rfl⟩
      exact ⟨⟨y, hy, rfl⟩, fun ⟨z, hz, e⟩ => h (by rw [show y + 1 = z by linear_combination e]; exact hz)⟩
  rw [e1, card_image_of_injective _ neg_injective]
  have h1 := card_filter_add_card_filter_not (s := A) (fun y => y + 1 ∈ A)
  have h2 := card_filter_add_card_filter_not (s := A) (fun y => y - 1 ∈ A)
  have h3 : (A.filter fun y => y + 1 ∈ A).card = (A.filter fun y => y - 1 ∈ A).card := by
    refine card_bij (fun y _ => y + 1) ?_ ?_ ?_
    · intro y hy; simp only [mem_filter] at hy ⊢; exact ⟨hy.2, by simpa using hy.1⟩
    · intro y _ z _ e; simpa using e
    · intro z hz; simp only [mem_filter] at hz
      exact ⟨z - 1, mem_filter.2 ⟨hz.2, by simpa using hz.1⟩, by ring⟩
  omega

theorem card_lt_p {A B C : Finset (ZMod p)} (h : Extremal A B C) (hr : 1 ≤ trioR A B C) :
    A.card < p ∧ B.card < p ∧ C.card < p := by
  obtain ⟨⟨-, -, -, -, cA, cB, cC⟩, -⟩ := h.bad
  have := Finite.delta_nonneg' (trioR A B C) A B C
  have := Finite.delta_nonneg' (trioR A B C) B A C
  have := Finite.delta_nonneg' (trioR A B C) C A B
  have hp : (p : ℤ) = trioR A B C + A.card + B.card + C.card := by unfold trioR; ring
  omega

theorem exists_not_mem {X : Finset (ZMod p)} (h : X.card < p) : ∃ c, c ∉ X := by
  by_contra hc; push Not at hc
  have : X = univ := eq_univ_of_forall hc
  rw [this, card_univ, ZMod.card] at h; omega

/-- The main step: run counts `(3, b, c)` in direction `1` are impossible. -/
theorem no_three_runs (hR : RigidH) (hD : DiamPairH) (hT : TorusR10) (hP3 : Pair3R10)
    (h44 : AllVerdictsB 4 4) (h45 : AllVerdictsB 4 5) (h55 : AllVerdictsB 5 5)
    {A B C : Finset (ZMod p)} (h : Extremal A B C) (hr : 10 ≤ trioR A B C)
    (hA : BridgePlan.runs A 1 = 3) : False := by
  have hB : 4 ≤ BridgePlan.runs B 1 := by
    have := hT p B A C h.swap12 (by rw [Finite.trioR_swap12]; exact hr) 1 one_ne_zero
    have := hP3 p A B C h hr 1 one_ne_zero
    omega
  have hC : 4 ≤ BridgePlan.runs C 1 := by
    have := hT p C A B h.swap23.swap12 (by rw [Finite.trioR_swap12, Finite.trioR_swap23]; exact hr)
      1 one_ne_zero
    have := hP3 p A C B h.swap23 (by rw [Finite.trioR_swap23]; exact hr) 1 one_ne_zero
    omega
  -- order `B`, `C` by their run counts
  wlog hbc : BridgePlan.runs B 1 ≤ BridgePlan.runs C 1 generalizing B C
  · exact this h.swap23 (by rw [Finite.trioR_swap23]; exact hr) hC hB (by omega)
  have heA := eA_le hD h (by omega) hA hC
  obtain ⟨⟨hAne, hBne, hCne, -, cA, -, -⟩, -⟩ := h.bad
  have hδA := Finite.delta_nonneg' (trioR A B C) A B C
  obtain ⟨hAp, hBp, hCp⟩ := card_lt_p h (by omega)
  -- lifts
  have hWne : (A.image (fun x => -x)).Nonempty := hAne.image _
  obtain ⟨cW, hcW⟩ := exists_not_mem (X := A.image (fun x => -x))
    (by rw [card_image_of_injective _ neg_injective]; exact hAp)
  obtain ⟨cB, hcB⟩ := exists_not_mem hBp
  obtain ⟨cC, hcC⟩ := exists_not_mem hCp
  obtain ⟨-, ⟨RW⟩⟩ := exists_runLift _ hWne cW hcW
  obtain ⟨hb0, ⟨RB⟩⟩ := exists_runLift _ hBne cB hcB
  obtain ⟨hc0, ⟨RC⟩⟩ := exists_runLift _ hCne cC hcC
  rw [runs_neg, hA] at RW
  have hc5 : BridgePlan.runs C 1 ≤ 5 := by omega
  rcases (show (BridgePlan.runs B 1 = 4 ∧ BridgePlan.runs C 1 = 4) ∨
      (BridgePlan.runs B 1 = 4 ∧ BridgePlan.runs C 1 = 5) ∨
      (BridgePlan.runs B 1 = 5 ∧ BridgePlan.runs C 1 = 5) by omega) with ⟨e1, e2⟩ | ⟨e1, e2⟩ | ⟨e1, e2⟩
  · rw [e1] at RB; rw [e2] at RC heA
    exact certsB_sound hR hD h44 h hr (by norm_num) (by norm_num) RW RB RC (by push_cast at heA ⊢; exact heA)
  · rw [e1] at RB; rw [e2] at RC heA
    exact certsB_sound hR hD h45 h hr (by norm_num) (by norm_num) RW RB RC (by push_cast at heA ⊢; exact heA)
  · rw [e1] at RB; rw [e2] at RC heA
    exact certsB_sound hR hD h55 h hr (by norm_num) (by norm_num) RW RB RC (by push_cast at heA ⊢; exact heA)

/-- **Four runs**, in the range of use `10 ≤ r` (corrected form of `four_runs`). -/
theorem four_runs_r10 (hR : RigidH) (hD : DiamPairH) (hT : TorusR10) (hP3 : Pair3R10)
    (h44 : AllVerdictsB 4 4) (h45 : AllVerdictsB 4 5) (h55 : AllVerdictsB 5 5)
    {A B C : Finset (ZMod p)} (h : Extremal A B C) (hr : 10 ≤ trioR A B C) (d : ZMod p) (hd : d ≠ 0) :
    4 ≤ BridgePlan.runs A d := by
  by_contra hlt
  push Not at hlt
  have h3 := hT p A B C h hr d hd
  have hu : d⁻¹ ≠ 0 := inv_ne_zero hd
  have h' := extremal_dil hu h
  have hr' : 10 ≤ trioR (dil d⁻¹ A) (dil d⁻¹ B) (dil d⁻¹ C) := by rw [trioR_dil hu]; exact hr
  have hruns := runs_dil hu A d
  rw [inv_mul_cancel₀ hd] at hruns
  exact no_three_runs hR hD hT hP3 h44 h45 h55 h' hr' (by omega)

end BridgePlan.Finite2
