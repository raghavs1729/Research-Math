import P.QC.DegKernel
import P.QC.SatBasisProof

/-- **`SatBasisHyp` proved** (`SatBasisProof.satBasis`, Mathlib only) -/
theorem Circle.QC.satBasisHyp : Circle.QC.SatBasisHyp := fun K _ ι _ _ W => SatBasisProof.satBasis K ι W

#print axioms Circle.QC.satBasisHyp
