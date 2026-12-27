import P.Bridge.Finite2.Data.D44_0
import P.Bridge.Finite2.Data.D44_1
import P.Bridge.Finite2.Data.D44_2
import P.Bridge.Finite2.Data.D44_3
import P.Bridge.Finite2.Data.D44_4
import P.Bridge.Finite2.Data.D44_5
import P.Bridge.Finite2.Data.D44_6
import P.Bridge.Finite2.Data.D44_7
import P.Bridge.Finite2.Data.D44_8
import P.Bridge.Finite2.Data.D44_9
import P.Bridge.Finite2.Data.D44_10
import P.Bridge.Finite2.Data.D44_11
import P.Bridge.Finite2.Data.D44_12

/-! `AllVerdictsB 4 4` from the data files. -/

namespace BridgePlan.Finite2.Data44

open SysB

theorem head0 : ∀ s ∈ seconds 4 [0,0,0,1], ∀ F ∈ leaves2 4 4 [0,0,0,1] s, colsOK 4 F = true →
    canonical 4 4 F = true → ∃ v, checkVerdict 4 4 F v = true := by
  rw [show seconds 4 [0,0,0,1] = [[0,0,0,1], [0,0,0,2], [0,0,1,1], [0,0,1,2], [0,0,1,3], [0,0,2,2], [0,0,2,3], [0,1,1,1], [0,1,1,2], [0,1,1,3], [0,1,2,2], [0,1,2,3], [0,1,3,3], [0,2,2,2], [0,2,2,3], [0,2,3,3], [1,1,1,2], [1,1,1,3], [1,1,2,2], [1,1,2,3], [1,1,2,4], [1,1,3,3], [1,1,3,4], [1,2,2,2], [1,2,2,3], [1,2,2,4], [1,2,3,3], [1,2,3,4], [1,3,3,3], [1,3,3,4], [2,2,2,3], [2,2,2,4], [2,2,3,3], [2,2,3,4], [2,3,3,3], [2,3,3,4], [3,3,3,4]] by decide +kernel]
  exact List.forall_mem_cons.2 ⟨pair0, List.forall_mem_cons.2 ⟨pair1, List.forall_mem_cons.2 ⟨pair2, List.forall_mem_cons.2 ⟨pair3, List.forall_mem_cons.2 ⟨pair4, List.forall_mem_cons.2 ⟨pair5, List.forall_mem_cons.2 ⟨pair6, List.forall_mem_cons.2 ⟨pair7, List.forall_mem_cons.2 ⟨pair8, List.forall_mem_cons.2 ⟨pair9, List.forall_mem_cons.2 ⟨pair10, List.forall_mem_cons.2 ⟨pair11, List.forall_mem_cons.2 ⟨pair12, List.forall_mem_cons.2 ⟨pair13, List.forall_mem_cons.2 ⟨pair14, List.forall_mem_cons.2 ⟨pair15, List.forall_mem_cons.2 ⟨pair16, List.forall_mem_cons.2 ⟨pair17, List.forall_mem_cons.2 ⟨pair18, List.forall_mem_cons.2 ⟨pair19, List.forall_mem_cons.2 ⟨pair20, List.forall_mem_cons.2 ⟨pair21, List.forall_mem_cons.2 ⟨pair22, List.forall_mem_cons.2 ⟨pair23, List.forall_mem_cons.2 ⟨pair24, List.forall_mem_cons.2 ⟨pair25, List.forall_mem_cons.2 ⟨pair26, List.forall_mem_cons.2 ⟨pair27, List.forall_mem_cons.2 ⟨pair28, List.forall_mem_cons.2 ⟨pair29, List.forall_mem_cons.2 ⟨pair30, List.forall_mem_cons.2 ⟨pair31, List.forall_mem_cons.2 ⟨pair32, List.forall_mem_cons.2 ⟨pair33, List.forall_mem_cons.2 ⟨pair34, List.forall_mem_cons.2 ⟨pair35, List.forall_mem_cons.2 ⟨pair36, fun _ h => absurd h List.not_mem_nil⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

theorem head1 : ∀ s ∈ seconds 4 [0,0,0,2], ∀ F ∈ leaves2 4 4 [0,0,0,2] s, colsOK 4 F = true →
    canonical 4 4 F = true → ∃ v, checkVerdict 4 4 F v = true := by
  rw [show seconds 4 [0,0,0,2] = [[0,0,0,2], [0,0,1,2], [0,0,2,2], [0,0,2,3], [0,1,1,2], [0,1,1,3], [0,1,2,2], [0,1,2,3], [0,2,2,3], [0,2,3,3], [1,1,1,3], [1,1,2,2], [1,1,2,3], [1,1,3,3], [1,1,3,4], [1,2,2,2], [1,2,2,3], [1,2,2,4], [1,2,3,3], [1,2,3,4], [1,3,3,4], [2,2,2,4], [2,2,3,3], [2,2,3,4], [2,3,3,3], [2,3,3,4], [2,3,3,5], [3,3,3,5]] by decide +kernel]
  exact List.forall_mem_cons.2 ⟨pair37, List.forall_mem_cons.2 ⟨pair38, List.forall_mem_cons.2 ⟨pair39, List.forall_mem_cons.2 ⟨pair40, List.forall_mem_cons.2 ⟨pair41, List.forall_mem_cons.2 ⟨pair42, List.forall_mem_cons.2 ⟨pair43, List.forall_mem_cons.2 ⟨pair44, List.forall_mem_cons.2 ⟨pair45, List.forall_mem_cons.2 ⟨pair46, List.forall_mem_cons.2 ⟨pair47, List.forall_mem_cons.2 ⟨pair48, List.forall_mem_cons.2 ⟨pair49, List.forall_mem_cons.2 ⟨pair50, List.forall_mem_cons.2 ⟨pair51, List.forall_mem_cons.2 ⟨pair52, List.forall_mem_cons.2 ⟨pair53, List.forall_mem_cons.2 ⟨pair54, List.forall_mem_cons.2 ⟨pair55, List.forall_mem_cons.2 ⟨pair56, List.forall_mem_cons.2 ⟨pair57, List.forall_mem_cons.2 ⟨pair58, List.forall_mem_cons.2 ⟨pair59, List.forall_mem_cons.2 ⟨pair60, List.forall_mem_cons.2 ⟨pair61, List.forall_mem_cons.2 ⟨pair62, List.forall_mem_cons.2 ⟨pair63, List.forall_mem_cons.2 ⟨pair64, fun _ h => absurd h List.not_mem_nil⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

theorem head2 : ∀ s ∈ seconds 4 [0,0,1,1], ∀ F ∈ leaves2 4 4 [0,0,1,1] s, colsOK 4 F = true →
    canonical 4 4 F = true → ∃ v, checkVerdict 4 4 F v = true := by
  rw [show seconds 4 [0,0,1,1] = [[0,0,1,1], [0,0,1,2], [0,0,2,2], [0,1,1,2], [0,1,1,3], [0,1,2,2], [0,1,2,3], [0,2,2,3], [1,1,2,2], [1,1,2,3], [1,1,3,3], [1,2,2,3], [1,2,2,4], [1,2,3,3], [1,2,3,4], [1,3,3,4], [2,2,3,3], [2,2,3,4], [2,2,4,4], [2,3,3,4], [2,3,4,4], [3,3,4,4]] by decide +kernel]
  exact List.forall_mem_cons.2 ⟨pair65, List.forall_mem_cons.2 ⟨pair66, List.forall_mem_cons.2 ⟨pair67, List.forall_mem_cons.2 ⟨pair68, List.forall_mem_cons.2 ⟨pair69, List.forall_mem_cons.2 ⟨pair70, List.forall_mem_cons.2 ⟨pair71, List.forall_mem_cons.2 ⟨pair72, List.forall_mem_cons.2 ⟨pair73, List.forall_mem_cons.2 ⟨pair74, List.forall_mem_cons.2 ⟨pair75, List.forall_mem_cons.2 ⟨pair76, List.forall_mem_cons.2 ⟨pair77, List.forall_mem_cons.2 ⟨pair78, List.forall_mem_cons.2 ⟨pair79, List.forall_mem_cons.2 ⟨pair80, List.forall_mem_cons.2 ⟨pair81, List.forall_mem_cons.2 ⟨pair82, List.forall_mem_cons.2 ⟨pair83, List.forall_mem_cons.2 ⟨pair84, List.forall_mem_cons.2 ⟨pair85, List.forall_mem_cons.2 ⟨pair86, fun _ h => absurd h List.not_mem_nil⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

theorem head3 : ∀ s ∈ seconds 4 [0,0,1,2], ∀ F ∈ leaves2 4 4 [0,0,1,2] s, colsOK 4 F = true →
    canonical 4 4 F = true → ∃ v, checkVerdict 4 4 F v = true := by
  rw [show seconds 4 [0,0,1,2] = [[0,0,1,2], [0,1,1,2], [0,1,2,2], [0,1,2,3], [1,1,2,3], [1,2,2,3], [1,2,3,3], [1,2,3,4], [2,2,3,4], [2,3,3,4], [2,3,4,4], [2,3,4,5], [3,3,4,5]] by decide +kernel]
  exact List.forall_mem_cons.2 ⟨pair87, List.forall_mem_cons.2 ⟨pair88, List.forall_mem_cons.2 ⟨pair89, List.forall_mem_cons.2 ⟨pair90, List.forall_mem_cons.2 ⟨pair91, List.forall_mem_cons.2 ⟨pair92, List.forall_mem_cons.2 ⟨pair93, List.forall_mem_cons.2 ⟨pair94, List.forall_mem_cons.2 ⟨pair95, List.forall_mem_cons.2 ⟨pair96, List.forall_mem_cons.2 ⟨pair97, List.forall_mem_cons.2 ⟨pair98, List.forall_mem_cons.2 ⟨pair99, fun _ h => absurd h List.not_mem_nil⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

theorem allVerdicts : AllVerdictsB 4 4 := by
  refine allVerdicts_of_pairs (by norm_num) ?_
  rw [show (firsts 4).filter minShift = [[0,0,0,1], [0,0,0,2], [0,0,1,1], [0,0,1,2]] by decide +kernel]
  exact List.forall_mem_cons.2 ⟨head0, List.forall_mem_cons.2 ⟨head1, List.forall_mem_cons.2 ⟨head2, List.forall_mem_cons.2 ⟨head3, fun _ h => absurd h List.not_mem_nil⟩⟩⟩⟩

end BridgePlan.Finite2.Data44
