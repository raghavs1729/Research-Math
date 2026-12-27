import P.Bridge.Finite2.Data.D45_0
import P.Bridge.Finite2.Data.D45_1
import P.Bridge.Finite2.Data.D45_2
import P.Bridge.Finite2.Data.D45_3
import P.Bridge.Finite2.Data.D45_4
import P.Bridge.Finite2.Data.D45_5
import P.Bridge.Finite2.Data.D45_6
import P.Bridge.Finite2.Data.D45_7
import P.Bridge.Finite2.Data.D45_8
import P.Bridge.Finite2.Data.D45_9
import P.Bridge.Finite2.Data.D45_10
import P.Bridge.Finite2.Data.D45_11
import P.Bridge.Finite2.Data.D45_12
import P.Bridge.Finite2.Data.D45_13
import P.Bridge.Finite2.Data.D45_14
import P.Bridge.Finite2.Data.D45_15
import P.Bridge.Finite2.Data.D45_16
import P.Bridge.Finite2.Data.D45_17
import P.Bridge.Finite2.Data.D45_18
import P.Bridge.Finite2.Data.D45_19
import P.Bridge.Finite2.Data.D45_20
import P.Bridge.Finite2.Data.D45_21
import P.Bridge.Finite2.Data.D45_22
import P.Bridge.Finite2.Data.D45_23
import P.Bridge.Finite2.Data.D45_24
import P.Bridge.Finite2.Data.D45_25
import P.Bridge.Finite2.Data.D45_26
import P.Bridge.Finite2.Data.D45_27
import P.Bridge.Finite2.Data.D45_28
import P.Bridge.Finite2.Data.D45_29
import P.Bridge.Finite2.Data.D45_30

/-! `AllVerdictsB 4 5` from the data files. -/

namespace BridgePlan.Finite2.Data45

open SysB

theorem head0 : ∀ s ∈ seconds 5 [0,0,0,0,1], ∀ F ∈ leaves2 4 5 [0,0,0,0,1] s, colsOK 5 F = true →
    canonical 4 5 F = true → ∃ v, checkVerdict 4 5 F v = true := by
  rw [show seconds 5 [0,0,0,0,1] = [[0,0,0,0,1], [0,0,0,0,2], [0,0,0,1,1], [0,0,0,1,2], [0,0,0,1,3], [0,0,0,2,2], [0,0,0,2,3], [0,0,1,1,1], [0,0,1,1,2], [0,0,1,1,3], [0,0,1,2,2], [0,0,1,2,3], [0,0,1,3,3], [0,0,2,2,2], [0,0,2,2,3], [0,0,2,3,3], [0,1,1,1,1], [0,1,1,1,2], [0,1,1,1,3], [0,1,1,2,2], [0,1,1,2,3], [0,1,1,3,3], [0,1,2,2,2], [0,1,2,2,3], [0,1,2,3,3], [0,1,3,3,3], [0,2,2,2,2], [0,2,2,2,3], [0,2,2,3,3], [0,2,3,3,3], [1,1,1,1,2], [1,1,1,1,3], [1,1,1,2,2], [1,1,1,2,3], [1,1,1,2,4], [1,1,1,3,3], [1,1,1,3,4], [1,1,2,2,2], [1,1,2,2,3], [1,1,2,2,4], [1,1,2,3,3], [1,1,2,3,4], [1,1,3,3,3], [1,1,3,3,4], [1,2,2,2,2], [1,2,2,2,3], [1,2,2,2,4], [1,2,2,3,3], [1,2,2,3,4], [1,2,3,3,3], [1,2,3,3,4], [1,3,3,3,3], [1,3,3,3,4], [2,2,2,2,3], [2,2,2,2,4], [2,2,2,3,3], [2,2,2,3,4], [2,2,3,3,3], [2,2,3,3,4], [2,3,3,3,3], [2,3,3,3,4], [3,3,3,3,4]] by decide +kernel]
  exact List.forall_mem_cons.2 ⟨pair0, List.forall_mem_cons.2 ⟨pair1, List.forall_mem_cons.2 ⟨pair2, List.forall_mem_cons.2 ⟨pair3, List.forall_mem_cons.2 ⟨pair4, List.forall_mem_cons.2 ⟨pair5, List.forall_mem_cons.2 ⟨pair6, List.forall_mem_cons.2 ⟨pair7, List.forall_mem_cons.2 ⟨pair8, List.forall_mem_cons.2 ⟨pair9, List.forall_mem_cons.2 ⟨pair10, List.forall_mem_cons.2 ⟨pair11, List.forall_mem_cons.2 ⟨pair12, List.forall_mem_cons.2 ⟨pair13, List.forall_mem_cons.2 ⟨pair14, List.forall_mem_cons.2 ⟨pair15, List.forall_mem_cons.2 ⟨pair16, List.forall_mem_cons.2 ⟨pair17, List.forall_mem_cons.2 ⟨pair18, List.forall_mem_cons.2 ⟨pair19, List.forall_mem_cons.2 ⟨pair20, List.forall_mem_cons.2 ⟨pair21, List.forall_mem_cons.2 ⟨pair22, List.forall_mem_cons.2 ⟨pair23, List.forall_mem_cons.2 ⟨pair24, List.forall_mem_cons.2 ⟨pair25, List.forall_mem_cons.2 ⟨pair26, List.forall_mem_cons.2 ⟨pair27, List.forall_mem_cons.2 ⟨pair28, List.forall_mem_cons.2 ⟨pair29, List.forall_mem_cons.2 ⟨pair30, List.forall_mem_cons.2 ⟨pair31, List.forall_mem_cons.2 ⟨pair32, List.forall_mem_cons.2 ⟨pair33, List.forall_mem_cons.2 ⟨pair34, List.forall_mem_cons.2 ⟨pair35, List.forall_mem_cons.2 ⟨pair36, List.forall_mem_cons.2 ⟨pair37, List.forall_mem_cons.2 ⟨pair38, List.forall_mem_cons.2 ⟨pair39, List.forall_mem_cons.2 ⟨pair40, List.forall_mem_cons.2 ⟨pair41, List.forall_mem_cons.2 ⟨pair42, List.forall_mem_cons.2 ⟨pair43, List.forall_mem_cons.2 ⟨pair44, List.forall_mem_cons.2 ⟨pair45, List.forall_mem_cons.2 ⟨pair46, List.forall_mem_cons.2 ⟨pair47, List.forall_mem_cons.2 ⟨pair48, List.forall_mem_cons.2 ⟨pair49, List.forall_mem_cons.2 ⟨pair50, List.forall_mem_cons.2 ⟨pair51, List.forall_mem_cons.2 ⟨pair52, List.forall_mem_cons.2 ⟨pair53, List.forall_mem_cons.2 ⟨pair54, List.forall_mem_cons.2 ⟨pair55, List.forall_mem_cons.2 ⟨pair56, List.forall_mem_cons.2 ⟨pair57, List.forall_mem_cons.2 ⟨pair58, List.forall_mem_cons.2 ⟨pair59, List.forall_mem_cons.2 ⟨pair60, List.forall_mem_cons.2 ⟨pair61, fun _ h => absurd h List.not_mem_nil⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

theorem head1 : ∀ s ∈ seconds 5 [0,0,0,0,2], ∀ F ∈ leaves2 4 5 [0,0,0,0,2] s, colsOK 5 F = true →
    canonical 4 5 F = true → ∃ v, checkVerdict 4 5 F v = true := by
  rw [show seconds 5 [0,0,0,0,2] = [[0,0,0,0,2], [0,0,0,1,2], [0,0,0,2,2], [0,0,0,2,3], [0,0,1,1,2], [0,0,1,1,3], [0,0,1,2,2], [0,0,1,2,3], [0,0,2,2,2], [0,0,2,2,3], [0,0,2,3,3], [0,1,1,1,2], [0,1,1,1,3], [0,1,1,2,2], [0,1,1,2,3], [0,1,1,3,3], [0,1,2,2,2], [0,1,2,2,3], [0,1,2,3,3], [0,2,2,2,3], [0,2,2,3,3], [0,2,3,3,3], [1,1,1,1,3], [1,1,1,2,2], [1,1,1,2,3], [1,1,1,3,3], [1,1,1,3,4], [1,1,2,2,2], [1,1,2,2,3], [1,1,2,2,4], [1,1,2,3,3], [1,1,2,3,4], [1,1,3,3,3], [1,1,3,3,4], [1,2,2,2,2], [1,2,2,2,3], [1,2,2,2,4], [1,2,2,3,3], [1,2,2,3,4], [1,2,3,3,3], [1,2,3,3,4], [1,3,3,3,4], [2,2,2,2,4], [2,2,2,3,3], [2,2,2,3,4], [2,2,3,3,3], [2,2,3,3,4], [2,2,3,3,5], [2,3,3,3,3], [2,3,3,3,4], [2,3,3,3,5], [3,3,3,3,5]] by decide +kernel]
  exact List.forall_mem_cons.2 ⟨pair62, List.forall_mem_cons.2 ⟨pair63, List.forall_mem_cons.2 ⟨pair64, List.forall_mem_cons.2 ⟨pair65, List.forall_mem_cons.2 ⟨pair66, List.forall_mem_cons.2 ⟨pair67, List.forall_mem_cons.2 ⟨pair68, List.forall_mem_cons.2 ⟨pair69, List.forall_mem_cons.2 ⟨pair70, List.forall_mem_cons.2 ⟨pair71, List.forall_mem_cons.2 ⟨pair72, List.forall_mem_cons.2 ⟨pair73, List.forall_mem_cons.2 ⟨pair74, List.forall_mem_cons.2 ⟨pair75, List.forall_mem_cons.2 ⟨pair76, List.forall_mem_cons.2 ⟨pair77, List.forall_mem_cons.2 ⟨pair78, List.forall_mem_cons.2 ⟨pair79, List.forall_mem_cons.2 ⟨pair80, List.forall_mem_cons.2 ⟨pair81, List.forall_mem_cons.2 ⟨pair82, List.forall_mem_cons.2 ⟨pair83, List.forall_mem_cons.2 ⟨pair84, List.forall_mem_cons.2 ⟨pair85, List.forall_mem_cons.2 ⟨pair86, List.forall_mem_cons.2 ⟨pair87, List.forall_mem_cons.2 ⟨pair88, List.forall_mem_cons.2 ⟨pair89, List.forall_mem_cons.2 ⟨pair90, List.forall_mem_cons.2 ⟨pair91, List.forall_mem_cons.2 ⟨pair92, List.forall_mem_cons.2 ⟨pair93, List.forall_mem_cons.2 ⟨pair94, List.forall_mem_cons.2 ⟨pair95, List.forall_mem_cons.2 ⟨pair96, List.forall_mem_cons.2 ⟨pair97, List.forall_mem_cons.2 ⟨pair98, List.forall_mem_cons.2 ⟨pair99, List.forall_mem_cons.2 ⟨pair100, List.forall_mem_cons.2 ⟨pair101, List.forall_mem_cons.2 ⟨pair102, List.forall_mem_cons.2 ⟨pair103, List.forall_mem_cons.2 ⟨pair104, List.forall_mem_cons.2 ⟨pair105, List.forall_mem_cons.2 ⟨pair106, List.forall_mem_cons.2 ⟨pair107, List.forall_mem_cons.2 ⟨pair108, List.forall_mem_cons.2 ⟨pair109, List.forall_mem_cons.2 ⟨pair110, List.forall_mem_cons.2 ⟨pair111, List.forall_mem_cons.2 ⟨pair112, List.forall_mem_cons.2 ⟨pair113, fun _ h => absurd h List.not_mem_nil⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

theorem head2 : ∀ s ∈ seconds 5 [0,0,0,1,1], ∀ F ∈ leaves2 4 5 [0,0,0,1,1] s, colsOK 5 F = true →
    canonical 4 5 F = true → ∃ v, checkVerdict 4 5 F v = true := by
  rw [show seconds 5 [0,0,0,1,1] = [[0,0,0,1,1], [0,0,0,1,2], [0,0,0,2,2], [0,0,1,1,1], [0,0,1,1,2], [0,0,1,1,3], [0,0,1,2,2], [0,0,1,2,3], [0,0,2,2,2], [0,0,2,2,3], [0,1,1,1,2], [0,1,1,1,3], [0,1,1,2,2], [0,1,1,2,3], [0,1,1,3,3], [0,1,2,2,2], [0,1,2,2,3], [0,1,2,3,3], [0,2,2,2,3], [0,2,2,3,3], [1,1,1,2,2], [1,1,1,2,3], [1,1,1,3,3], [1,1,2,2,2], [1,1,2,2,3], [1,1,2,2,4], [1,1,2,3,3], [1,1,2,3,4], [1,1,3,3,3], [1,1,3,3,4], [1,2,2,2,3], [1,2,2,2,4], [1,2,2,3,3], [1,2,2,3,4], [1,2,2,4,4], [1,2,3,3,3], [1,2,3,3,4], [1,2,3,4,4], [1,3,3,3,4], [1,3,3,4,4], [2,2,2,3,3], [2,2,2,3,4], [2,2,2,4,4], [2,2,3,3,3], [2,2,3,3,4], [2,2,3,4,4], [2,3,3,3,4], [2,3,3,4,4], [3,3,3,4,4]] by decide +kernel]
  exact List.forall_mem_cons.2 ⟨pair114, List.forall_mem_cons.2 ⟨pair115, List.forall_mem_cons.2 ⟨pair116, List.forall_mem_cons.2 ⟨pair117, List.forall_mem_cons.2 ⟨pair118, List.forall_mem_cons.2 ⟨pair119, List.forall_mem_cons.2 ⟨pair120, List.forall_mem_cons.2 ⟨pair121, List.forall_mem_cons.2 ⟨pair122, List.forall_mem_cons.2 ⟨pair123, List.forall_mem_cons.2 ⟨pair124, List.forall_mem_cons.2 ⟨pair125, List.forall_mem_cons.2 ⟨pair126, List.forall_mem_cons.2 ⟨pair127, List.forall_mem_cons.2 ⟨pair128, List.forall_mem_cons.2 ⟨pair129, List.forall_mem_cons.2 ⟨pair130, List.forall_mem_cons.2 ⟨pair131, List.forall_mem_cons.2 ⟨pair132, List.forall_mem_cons.2 ⟨pair133, List.forall_mem_cons.2 ⟨pair134, List.forall_mem_cons.2 ⟨pair135, List.forall_mem_cons.2 ⟨pair136, List.forall_mem_cons.2 ⟨pair137, List.forall_mem_cons.2 ⟨pair138, List.forall_mem_cons.2 ⟨pair139, List.forall_mem_cons.2 ⟨pair140, List.forall_mem_cons.2 ⟨pair141, List.forall_mem_cons.2 ⟨pair142, List.forall_mem_cons.2 ⟨pair143, List.forall_mem_cons.2 ⟨pair144, List.forall_mem_cons.2 ⟨pair145, List.forall_mem_cons.2 ⟨pair146, List.forall_mem_cons.2 ⟨pair147, List.forall_mem_cons.2 ⟨pair148, List.forall_mem_cons.2 ⟨pair149, List.forall_mem_cons.2 ⟨pair150, List.forall_mem_cons.2 ⟨pair151, List.forall_mem_cons.2 ⟨pair152, List.forall_mem_cons.2 ⟨pair153, List.forall_mem_cons.2 ⟨pair154, List.forall_mem_cons.2 ⟨pair155, List.forall_mem_cons.2 ⟨pair156, List.forall_mem_cons.2 ⟨pair157, List.forall_mem_cons.2 ⟨pair158, List.forall_mem_cons.2 ⟨pair159, List.forall_mem_cons.2 ⟨pair160, List.forall_mem_cons.2 ⟨pair161, List.forall_mem_cons.2 ⟨pair162, fun _ h => absurd h List.not_mem_nil⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

theorem head3 : ∀ s ∈ seconds 5 [0,0,0,1,2], ∀ F ∈ leaves2 4 5 [0,0,0,1,2] s, colsOK 5 F = true →
    canonical 4 5 F = true → ∃ v, checkVerdict 4 5 F v = true := by
  rw [show seconds 5 [0,0,0,1,2] = [[0,0,0,1,2], [0,0,0,2,2], [0,0,1,1,2], [0,0,1,2,2], [0,0,1,2,3], [0,0,2,2,3], [0,1,1,1,2], [0,1,1,1,3], [0,1,1,2,2], [0,1,1,2,3], [0,1,2,2,2], [0,1,2,2,3], [0,1,2,3,3], [0,2,2,3,3], [1,1,1,2,3], [1,1,1,3,3], [1,1,2,2,2], [1,1,2,2,3], [1,1,2,3,3], [1,1,2,3,4], [1,1,3,3,4], [1,2,2,2,3], [1,2,2,2,4], [1,2,2,3,3], [1,2,2,3,4], [1,2,3,3,3], [1,2,3,3,4], [1,2,3,4,4], [1,3,3,4,4], [2,2,2,3,4], [2,2,2,4,4], [2,2,3,3,3], [2,2,3,3,4], [2,2,3,4,4], [2,2,3,4,5], [2,3,3,3,4], [2,3,3,3,5], [2,3,3,4,4], [2,3,3,4,5], [3,3,3,4,5]] by decide +kernel]
  exact List.forall_mem_cons.2 ⟨pair163, List.forall_mem_cons.2 ⟨pair164, List.forall_mem_cons.2 ⟨pair165, List.forall_mem_cons.2 ⟨pair166, List.forall_mem_cons.2 ⟨pair167, List.forall_mem_cons.2 ⟨pair168, List.forall_mem_cons.2 ⟨pair169, List.forall_mem_cons.2 ⟨pair170, List.forall_mem_cons.2 ⟨pair171, List.forall_mem_cons.2 ⟨pair172, List.forall_mem_cons.2 ⟨pair173, List.forall_mem_cons.2 ⟨pair174, List.forall_mem_cons.2 ⟨pair175, List.forall_mem_cons.2 ⟨pair176, List.forall_mem_cons.2 ⟨pair177, List.forall_mem_cons.2 ⟨pair178, List.forall_mem_cons.2 ⟨pair179, List.forall_mem_cons.2 ⟨pair180, List.forall_mem_cons.2 ⟨pair181, List.forall_mem_cons.2 ⟨pair182, List.forall_mem_cons.2 ⟨pair183, List.forall_mem_cons.2 ⟨pair184, List.forall_mem_cons.2 ⟨pair185, List.forall_mem_cons.2 ⟨pair186, List.forall_mem_cons.2 ⟨pair187, List.forall_mem_cons.2 ⟨pair188, List.forall_mem_cons.2 ⟨pair189, List.forall_mem_cons.2 ⟨pair190, List.forall_mem_cons.2 ⟨pair191, List.forall_mem_cons.2 ⟨pair192, List.forall_mem_cons.2 ⟨pair193, List.forall_mem_cons.2 ⟨pair194, List.forall_mem_cons.2 ⟨pair195, List.forall_mem_cons.2 ⟨pair196, List.forall_mem_cons.2 ⟨pair197, List.forall_mem_cons.2 ⟨pair198, List.forall_mem_cons.2 ⟨pair199, List.forall_mem_cons.2 ⟨pair200, List.forall_mem_cons.2 ⟨pair201, List.forall_mem_cons.2 ⟨pair202, fun _ h => absurd h List.not_mem_nil⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

theorem head4 : ∀ s ∈ seconds 5 [0,0,0,2,2], ∀ F ∈ leaves2 4 5 [0,0,0,2,2] s, colsOK 5 F = true →
    canonical 4 5 F = true → ∃ v, checkVerdict 4 5 F v = true := by
  rw [show seconds 5 [0,0,0,2,2] = [[0,0,0,2,2], [0,0,1,2,2], [0,0,2,2,3], [0,1,1,2,2], [0,1,1,2,3], [0,1,2,2,3], [0,2,2,3,3], [1,1,1,3,3], [1,1,2,2,2], [1,1,2,2,3], [1,1,2,3,3], [1,1,3,3,4], [1,2,2,2,4], [1,2,2,3,3], [1,2,2,3,4], [1,2,3,3,4], [1,3,3,4,4], [2,2,2,4,4], [2,2,3,3,3], [2,2,3,3,4], [2,2,3,4,4], [2,3,3,3,5], [2,3,3,4,4], [2,3,3,4,5], [3,3,3,5,5]] by decide +kernel]
  exact List.forall_mem_cons.2 ⟨pair203, List.forall_mem_cons.2 ⟨pair204, List.forall_mem_cons.2 ⟨pair205, List.forall_mem_cons.2 ⟨pair206, List.forall_mem_cons.2 ⟨pair207, List.forall_mem_cons.2 ⟨pair208, List.forall_mem_cons.2 ⟨pair209, List.forall_mem_cons.2 ⟨pair210, List.forall_mem_cons.2 ⟨pair211, List.forall_mem_cons.2 ⟨pair212, List.forall_mem_cons.2 ⟨pair213, List.forall_mem_cons.2 ⟨pair214, List.forall_mem_cons.2 ⟨pair215, List.forall_mem_cons.2 ⟨pair216, List.forall_mem_cons.2 ⟨pair217, List.forall_mem_cons.2 ⟨pair218, List.forall_mem_cons.2 ⟨pair219, List.forall_mem_cons.2 ⟨pair220, List.forall_mem_cons.2 ⟨pair221, List.forall_mem_cons.2 ⟨pair222, List.forall_mem_cons.2 ⟨pair223, List.forall_mem_cons.2 ⟨pair224, List.forall_mem_cons.2 ⟨pair225, List.forall_mem_cons.2 ⟨pair226, List.forall_mem_cons.2 ⟨pair227, fun _ h => absurd h List.not_mem_nil⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

theorem head5 : ∀ s ∈ seconds 5 [0,0,1,1,2], ∀ F ∈ leaves2 4 5 [0,0,1,1,2] s, colsOK 5 F = true →
    canonical 4 5 F = true → ∃ v, checkVerdict 4 5 F v = true := by
  rw [show seconds 5 [0,0,1,1,2] = [[0,0,1,1,2], [0,0,1,2,2], [0,1,1,2,2], [0,1,1,2,3], [0,1,2,2,3], [1,1,2,2,3], [1,1,2,3,3], [1,2,2,3,3], [1,2,2,3,4], [1,2,3,3,4], [2,2,3,3,4], [2,2,3,4,4], [2,3,3,4,4], [2,3,3,4,5], [2,3,4,4,5], [3,3,4,4,5]] by decide +kernel]
  exact List.forall_mem_cons.2 ⟨pair228, List.forall_mem_cons.2 ⟨pair229, List.forall_mem_cons.2 ⟨pair230, List.forall_mem_cons.2 ⟨pair231, List.forall_mem_cons.2 ⟨pair232, List.forall_mem_cons.2 ⟨pair233, List.forall_mem_cons.2 ⟨pair234, List.forall_mem_cons.2 ⟨pair235, List.forall_mem_cons.2 ⟨pair236, List.forall_mem_cons.2 ⟨pair237, List.forall_mem_cons.2 ⟨pair238, List.forall_mem_cons.2 ⟨pair239, List.forall_mem_cons.2 ⟨pair240, List.forall_mem_cons.2 ⟨pair241, List.forall_mem_cons.2 ⟨pair242, List.forall_mem_cons.2 ⟨pair243, fun _ h => absurd h List.not_mem_nil⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

theorem allVerdicts : AllVerdictsB 4 5 := by
  refine allVerdicts_of_pairs (by norm_num) ?_
  rw [show (firsts 5).filter minShift = [[0,0,0,0,1], [0,0,0,0,2], [0,0,0,1,1], [0,0,0,1,2], [0,0,0,2,2], [0,0,1,1,2]] by decide +kernel]
  exact List.forall_mem_cons.2 ⟨head0, List.forall_mem_cons.2 ⟨head1, List.forall_mem_cons.2 ⟨head2, List.forall_mem_cons.2 ⟨head3, List.forall_mem_cons.2 ⟨head4, List.forall_mem_cons.2 ⟨head5, fun _ h => absurd h List.not_mem_nil⟩⟩⟩⟩⟩⟩

end BridgePlan.Finite2.Data45
