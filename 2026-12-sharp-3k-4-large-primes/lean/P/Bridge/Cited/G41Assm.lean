import P.Bridge.Cited.G41Final
import P.Bridge.Cited.G41L414
import P.Bridge.Cited.G41Case3s
import P.Bridge.Cited.G41L411
import P.Bridge.Cited.G41L410
import P.Bridge.Cited.G41Red
import P.Bridge.Cited.G41Small3

/-!
# Grynkiewicz's Theorem 4.1: `G41Core3` and `Gry41Body` from the remaining blocks

`g41core3_of_blocks`: `G41Core3` from the block statements other than Lemma 4.10 (proved here:
`l410`, `l410c`). `gry41Body_of_blocks`: the body of `Finite.Gry41Hyp` from the same statements.
Remaining inputs: `L411Stmt`, `L412Stmt`, `L413Stmt`, `L414Stmt`, `Small3Stmt`, `Case1Stmt`,
`Case3Stmt` (`G41Blocks.lean`); `FinalStmt` is proved (`final_case`).
-/

open Finset
open scoped Pointwise

namespace BridgePlan.Cited.G41

open Trio

theorem g41core3_of_blocks (h411 : L411Stmt) (h412 : L412Stmt) (h413 : L413Stmt) (h414 : L414Stmt)
    (hS3 : Small3Stmt) (hC1 : Case1Stmt) (hC3 : Case3Stmt) : G41Core3 := by
  have hFin : FinalStmt := final_case (lstar h411 h412 h414) l410 hS3
  intro N hN A B hA4 hB4 hc hap hnA hnB hgA hgB hqA hqB hdp
  have hG : 2 ≤ Fintype.card (ZMod N) := le_trans (by omega) (card_le_univ A)
  have hC3' := card_compl_of_dp3 hdp hG
  exact core_thm l410 l410c h411 h412 h413 h414 hS3 hC1 hC3 hFin (ZMod N) A B
    ⟨hc, hap, hnA, hnB, hgA, hqA, hdp⟩ ⟨by omega, by omega, hC3', by omega, by omega, by omega⟩

end BridgePlan.Cited.G41

namespace BridgePlan.Cited

/-- **`Finite.Gry41Hyp` (verbatim body)** from the remaining block statements. -/
theorem gry41Body_of_blocks (h411 : G41.L411Stmt) (h412 : G41.L412Stmt) (h413 : G41.L413Stmt)
    (h414 : G41.L414Stmt) (hS3 : G41.Small3Stmt) (hC1 : G41.Case1Stmt) (hC3 : G41.Case3Stmt) :
    Gry41Body :=
  gry41Body_of_core3 (G41.g41core3_of_blocks h411 h412 h413 h414 hS3 hC1 hC3)

/-- **`Finite.Gry41Hyp` (verbatim body)** from the three block statements used here: `L411Stmt`,
`Small3Stmt`, `Case1Stmt` (the AP block by `l412`, `l413`, `l414`; Case 3 by `case3`
via `case3s`). -/
theorem gry41Body_of_three (h411 : G41.L411Stmt) (hS3 : G41.Small3Stmt) (hC1 : G41.Case1Stmt) :
    Gry41Body :=
  gry41Body_of_blocks h411 G41.l412 (G41.l413 G41.l410) (G41.l414 G41.l410) hS3 hC1 G41.case3s

/-- **`Finite.Gry41Hyp` (verbatim body)** from the two block statements used here: `Small3Stmt`,
`Case1Stmt` (Lemma 4.11: `l411`). -/
theorem gry41Body_of_two (hS3 : G41.Small3Stmt) (hC1 : G41.Case1Stmt) : Gry41Body :=
  gry41Body_of_three G41.l411 hS3 hC1

/-- **`Finite.Gry41Hyp` (verbatim body)** from the one block statement used here: `Case1Stmt`
(the case `|A| = 3`: `small3`). -/
theorem gry41Body_of_one (hC1 : G41.Case1Stmt) : Gry41Body :=
  gry41Body_of_two G41.small3 hC1

end BridgePlan.Cited
