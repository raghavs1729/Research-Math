import P.S3.Orbit15DegreeAll
import P.S45.AlgBranchDeg1
import P.S45.AlgBranchDeg3
import P.S45.AlgBranchDeg4
import P.S45.AlgBranchDeg5
import P.S3.DegreeC5Glue
import P.S3.DegreeC4Roots
import P.S3.Polar7Chart

/-!
# S3/Orbit15DegreeProved — `DegreeInput` proved (the join)

`degreeInput_of_inputs` with: step 1 `AlgB.coeffPolyInput`, steps 3, 4One, 4B `AlgB.step3_of`, `AlgB.step4One_of`,
`AlgB.step4B_of`, step 5 `C5.ordBound_of`, the chart
identification `S3.F7.chartIdent`, the roots of `det G` `S3.O15.dgRoots_of`. Their files are copied unchanged. `DegreeInput` quantifies over eigen-data with all `d ≥ 1`.
-/

namespace S3.O15

/-- **`DegreeInput`** (w2-a6 l.939–955, the degree argument of Proposition `w2-orbit`) -/
theorem degreeInput_proved : DegreeInput :=
  degreeInput_of_inputs AlgB.coeffPolyInput
    (fun MM S3 ED hd => ⟨AlgB.step3_of MM S3 ED hd, AlgB.step4One_of MM S3 ED hd, AlgB.step4B_of MM S3 ED hd,
      C5.ordBound_of MM S3 ED hd⟩)
    (fun MM S3 => ⟨_root_.S3.F7.chartIdent MM S3, dgRoots_of MM S3⟩)

end S3.O15

#print axioms S3.O15.degreeInput_proved
