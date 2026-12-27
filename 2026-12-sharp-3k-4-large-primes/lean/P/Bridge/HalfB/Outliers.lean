import P.Bridge.HalfB.TwoK
import P.Bridge.HalfB.SepPop
import P.Bridge.HalfB.QTReduce

/-!
# Block `HalfB`: Lemma w8b-outliers, and the half turn without it

* `outliers_proved`: `OutliersStmt` (Lemma w8b-outliers, sequence form) from `HighSparseStmt`, with
  Lemmas w8b-clusters (`gap_of_sep`, `scale_of_gap`), w8b-boundedW and w8b-populated/groups
  (`sep_of`), w8b-oneside (`oneside`) and w8b-twosides (`Two.twoSidesFin`).
* `quarterTransfer_proved`: QUARTERTRANSFER from `HighSparseStmt`.
* `no_halfTurn_reduced5`: 2.0 from `LimitFormsStmt`, `HighSparseStmt`, `IntegerLemma`.
-/

namespace BridgePlan.HalfB

open HalfAI

/-- **Lemma w8b-outliers** (sequence form). -/
theorem outliers_proved [PlanHyps] (hHS : HighSparseStmt) : OutliersStmt :=
  Out.outliers_of hHS (fun F c hQ => sep_of F c hQ) Two.twoSidesFin

/-- **QUARTERTRANSFER** from `HighSparseStmt`. -/
theorem quarterTransfer_proved [PlanHyps] (hHS : HighSparseStmt) : QuarterTransferStmt :=
  quarterTransfer_of (outliers_proved hHS) hHS

/-- **2.0** from the first half's `LimitFormsStmt` and `HighSparseStmt` and the cited Lemma integer. -/
theorem no_halfTurn_reduced5 [PlanHyps] (hA : LimitFormsStmt) (hHS : HighSparseStmt)
    (hI : IntegerLemma) (F : FailSeq) : ¬ HalfTurn F :=
  no_halfTurn_reduced4 hA hHS (outliers_proved hHS) hI F

end BridgePlan.HalfB
