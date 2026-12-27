import P.QA.NVGen
import P.QA.Q16
import P.QB.QCover
import P.QB.S3Trio
import P.QB.QuarterFinal11
import P.QC.Chart
import P.QC.QC2Orbit
import P.QD.QD2Final
import P.QD.QGMaxRank
import P.QD.QGTangentE
import P.S3.Mult17Quarter
import P.QE.Q37L
import P.QD.QGScalarPre
import P.QE.Q36MonoMain
import P.QE.PhaseTwo3
import P.Mono.QGalSwapQ
import P.LibBundle.LTensorS5
import P.QF.Q36Simple
import P.QF.Q35Span
import P.Circle.Assemble.Prune
import P.Circle.QActiveStatements
import P.QE2.QuarterFinalQE3

/-!
# Circle/Assemble/QuarterHyps — the statements still open on the path to Theorem B' (small form)

`QuarterOpenHyps`: the open inputs of the `QuarterInputs11` (round 5), with Q16 removed
(proved by the first-half argument, `QA.quarter_bD_eq_bE_final`), Q17-Q20 removed (proved by the
quarter section 3 argument, `P/QC/Chart`) and the cover input split into the active orbit (`orbit`,
`quarter_orbit`) and the cover data from the orbit (`cover`). See `HYPS.md`.
-/

noncomputable section

namespace CirclePlan.Assemble

open Circle Fuchs

/-- **the open statements of Theorem B' (small form)**: none left. `qSepPre` and `qCoverAbs` are discharged at their
uses, at the polar orbit of `QC2.quarter_orbit_explicit` (`QuarterFinal.lean`) -/
structure QuarterOpenHyps : Prop

end CirclePlan.Assemble
