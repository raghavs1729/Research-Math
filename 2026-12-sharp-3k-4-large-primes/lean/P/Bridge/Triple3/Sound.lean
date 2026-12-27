import P.Bridge.Triple3.EMin
import P.Bridge.Triple3.Translate
import P.Bridge.Finite2.Runs3.Pair3

/-!
# Run counts `(3, 3, 3)`: soundness of the certificates (named input `Triple3R10`)

`check33 F v`: a verdict for a `3 × 3` table, as `checkVerdict 3 3 F v` except that a tree is checked
against the disjunctions `disjB 3 3 F ++ disjAT` (the translate exclusions for all three pairs).
`All33`: every canonical leaf of `leavesB 3 3` passing the column test has an accepted verdict.
`triple3R10_of : RigidH → DiamPairH → All33 → Triple3R10`: dilate to the direction `1`, name the sets so
that `A` has least size (`e_A ≤ 2` by `eA_le_two`, the row `e_A ≤ 5 - c` of `sysB 3 3 F`), pass to a
canonical gap table (`canonB`) and apply its verdict (`no_tree` with the extra disjunctions `disjAT`,
or a rank witness).
-/

open Finset

namespace BridgePlan.Triple3

open LowDensity BridgePlan.Finite2 BridgePlan.Finite2.SysB BridgePlan.Finite2.Cert

variable {p : ℕ} [Fact p.Prime]

/-- The check of a verdict for run counts `(3, 3, 3)`. -/
def check33 (F : Table) : Verdict → Bool
  | .tree t => check (disjB 3 3 F ++ disjAT) (fun _ => false) (sysB 3 3 F) t
  | v => checkVerdict 3 3 F v

/-- Every canonical leaf passing the column test has an accepted verdict. -/
def All33 : Prop :=
  ∀ F ∈ leavesB 3 3, colsOK 3 F = true → canonical 3 3 F = true → ∃ v, check33 F v = true

/-- `All33` from a list of tables with verdicts that is the list of canonical leaves. -/
theorem all33_of (L : List (Table × Verdict))
    (hL : ((leavesB 3 3).filter fun F => colsOK 3 F && canonical 3 3 F) = L.map Prod.fst)
    (hok : ∀ Fv ∈ L, check33 Fv.1 Fv.2 = true) : All33 := by
  intro F hF h1 h2
  have hmem : F ∈ L.map Prod.fst := by
    rw [← hL]; exact List.mem_filter.2 ⟨hF, by simp [h1, h2]⟩
  obtain ⟨Fv, hFv, rfl⟩ := List.mem_map.1 hmem
  exact ⟨Fv.2, hok Fv hFv⟩

/-- **Soundness of the certificates for run counts `(3, 3, 3)`.** -/
theorem certs33_sound (hR : RigidH) (hD : DiamPairH) (hall : All33)
    {A B C : Finset (ZMod p)} (h : Extremal A B C) (hr10 : 10 ≤ trioR A B C)
    (RW : RunLift (A.image (fun x => -x)) 3) (RB : RunLift B 3) (RC : RunLift C 3)
    (heA : (A.card : ℤ) - trioR A B C - 3 ≤ 2) : False := by
  have hb : 0 < 3 := by norm_num
  obtain ⟨A', B', C', RW', RB', RC', F, h', hr', hA', hF, hFtab, hleaf, hcols, hcan⟩ :=
    canonB hD h hb hb RW RB RC
  have hr1 : 1 ≤ trioR A' B' C' := by omega
  obtain ⟨v, hv⟩ := hall F hleaf hcols hcan
  cases v with
  | rankF d =>
    simp only [check33, checkVerdict, Bool.and_eq_true, decide_eq_true_eq] at hv
    exact witnessF_contra hR h' hr1 hb hb RW' RB' RC' F hF d hv.1.1 (nonzeroOK_sound hv.1.2) hv.2
  | rankInv T d =>
    simp only [check33, checkVerdict, Bool.and_eq_true] at hv
    exact witnessInv_contra hR h' hr1 hb hb RW' RB' RC' F hF T d hv.1.1 hv.1.2 (nonzeroOK_sound hv.2)
  | rankInv2 T d =>
    simp only [check33, checkVerdict, Bool.and_eq_true] at hv
    have hG : PerTab 3 3 (gtab RW' RB' RC' (by norm_num)) :=
      ⟨gtab_add_left RW' RB' RC' (by norm_num), gtab_add_right RW' RB' RC' (by norm_num)⟩
    have hFT : ∀ j l : ℤ, tget 3 3 (transTab 3 3 F) j l = gtab RW' RC' RB' (by norm_num) j l := by
      intro j l
      rw [hFtab, transTab_tab, tget_tab hb hb hG.transF, gtab_swap]; rfl
    exact witnessInv_contra hR h'.swap23 (by rw [Finite.trioR_swap23]; exact hr1) hb hb RW' RC' RB'
      (transTab 3 3 F) hFT T d hv.1.1 hv.1.2 (nonzeroOK_sound hv.2)
  | tree t =>
    simp only [check33] at hv
    exact no_tree hD h' hr1 (by omega) hb hb RW' RB' RC' F hF (by rw [hA', hr']; push_cast; linarith)
      disjAT (goodAT h'.bad.1 (by omega) RW' RB' RC' _ _) t hv

/-- No extremal failure with `10 ≤ r`, three runs in each set (direction `1`) and `A` of least size. -/
theorem no_triple3_min (hR : RigidH) (hD : DiamPairH) (hall : All33)
    {A B C : Finset (ZMod p)} (h : Extremal A B C) (hr : 10 ≤ trioR A B C)
    (hA : BridgePlan.runs A 1 = 3) (hB : BridgePlan.runs B 1 = 3) (hC : BridgePlan.runs C 1 = 3)
    (hAB : A.card ≤ B.card) (hAC : A.card ≤ C.card) : False := by
  have heA := eA_le_two hD h (by omega) hA hC hAB hAC
  obtain ⟨⟨hAne, hBne, hCne, -, -, -, -⟩, -⟩ := h.bad
  obtain ⟨hAp, hBp, hCp⟩ := card_lt_p h (by omega)
  have hWne : (A.image (fun x => -x)).Nonempty := hAne.image _
  obtain ⟨cW, hcW⟩ := exists_not_mem (X := A.image (fun x => -x))
    (by rw [card_image_of_injective _ neg_injective]; exact hAp)
  obtain ⟨cB, hcB⟩ := exists_not_mem hBp
  obtain ⟨cC, hcC⟩ := exists_not_mem hCp
  obtain ⟨-, ⟨RW⟩⟩ := exists_runLift _ hWne cW hcW
  obtain ⟨-, ⟨RB⟩⟩ := exists_runLift _ hBne cB hcB
  obtain ⟨-, ⟨RC⟩⟩ := exists_runLift _ hCne cC hcC
  rw [runs_neg, hA] at RW
  rw [hB] at RB
  rw [hC] at RC
  exact certs33_sound hR hD hall h hr RW RB RC heA

/-- No extremal failure with `10 ≤ r` and three runs in each set (direction `1`). -/
theorem no_triple3 (hR : RigidH) (hD : DiamPairH) (hall : All33)
    {A B C : Finset (ZMod p)} (h : Extremal A B C) (hr : 10 ≤ trioR A B C)
    (hA : BridgePlan.runs A 1 = 3) (hB : BridgePlan.runs B 1 = 3) (hC : BridgePlan.runs C 1 = 3) :
    False := by
  have hrC : 10 ≤ trioR C A B := by rw [Finite.trioR_swap12, Finite.trioR_swap23]; exact hr
  rcases le_total A.card B.card with hAB | hBA
  · rcases le_total A.card C.card with hAC | hCA
    · exact no_triple3_min hR hD hall h hr hA hB hC hAB hAC
    · exact no_triple3_min hR hD hall h.swap23.swap12 hrC hC hA hB hCA (hCA.trans hAB)
  · rcases le_total B.card C.card with hBC | hCB
    · exact no_triple3_min hR hD hall h.swap12 (by rw [Finite.trioR_swap12]; exact hr) hB hA hC hBA hBC
    · exact no_triple3_min hR hD hall h.swap23.swap12 hrC hC hA hB (hCB.trans hBA) hCB

/-- **`Triple3R10`** from the input statements `rigid_rational`, `diam_pair` and the data `All33`. -/
theorem triple3R10_of (hR : RigidH) (hD : DiamPairH) (hall : All33) : Triple3R10 := by
  intro p _ A B C h hr d hd ⟨hA, hB, hC⟩
  have hu : d⁻¹ ≠ 0 := inv_ne_zero hd
  have h' := extremal_dil hu h
  have hr' : 10 ≤ trioR (dil d⁻¹ A) (dil d⁻¹ B) (dil d⁻¹ C) := by rw [trioR_dil hu]; exact hr
  have hA' := runs_dil hu A d
  have hB' := runs_dil hu B d
  have hC' := runs_dil hu C d
  rw [inv_mul_cancel₀ hd] at hA' hB' hC'
  exact no_triple3 hR hD hall h' hr' (by omega) (by omega) (by omega)

end BridgePlan.Triple3
