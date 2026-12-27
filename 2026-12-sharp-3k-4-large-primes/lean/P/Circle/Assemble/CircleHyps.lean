import P.Circle.Assemble.Claim4
import P.Circle.ActiveStatements
import P.S45.Statements
import P.S5.S5eMain
import P.S5.TwoGal
import P.S3.TanMain
import P.S45.SepA
import P.S3.Charts3Max
import P.S3.Charts3Active
import P.S3.Charts3Van
import P.S3.Orbit15Main
import P.S3.Mult17Orbit
import P.S3.Mult17Simple
import P.S3.Mult17Ext
import P.S3.Mult17Point
import P.S3.Mult17SpecField
import P.S45.NormGridMain
import P.S3.ProjKernel
import P.S3.Mult17Generic

/-!
# Circle/Assemble/CircleHyps — the statements still open on the path to Theorem A

`CircleOpenHyps`: every field is a statement about definitions of the tree; `circle_of` (`CircleMain.lean`) proves
`CirclePlan.CircleTheorem` from them. `CircleCheck.lean` derives the fields `tangency`, `specialization`, `orbit`,
`charts` from own statements, so they ask for nothing more than the plan does. See `HYPS.md`.
-/

noncomputable section

namespace CirclePlan.Assemble

open Circle

/-- **the open statements of Theorem A**: none left. The last field, `sepPre` (`SepCoverPre`, `SepExtraIn` at an
active orbit), is discharged at its only use by `sepPre_at` (`CircleFinal.lean`, `lower_width_A`) -/
structure CircleOpenHyps : Prop

end CirclePlan.Assemble
