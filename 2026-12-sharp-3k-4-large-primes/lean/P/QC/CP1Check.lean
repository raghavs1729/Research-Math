import P.QC.CP1Main
import P.QC.CP1Scale

namespace Circle.QC2.CP1

/-- **step 1 of `lem:w3-cp`** (`w3-orbit.tex` l.228–232; `CPStep1` of `QC2CPChain.lean`, verbatim) -/
theorem cpStep1 : CP.CPStep1 :=
  cpStep1_of fun T ED hd J hJ hJ0 c hc => scale_exists T ED hd J hJ hJ0 c hc

end Circle.QC2.CP1

#print axioms Circle.QC.pfPluckerHyp
#print axioms Circle.QC2.CP1.exists_tuple_det_ne
#print axioms Circle.QC2.CP1.gal_perm
#print axioms Circle.QC2.CP1.tuple_exists
#print axioms Circle.QC2.CP1.norm_exists
#print axioms Circle.QC2.CP1.scale_exists
#print axioms Circle.QC2.CP1.cpStep1_of
#print axioms Circle.QC2.CP1.cpStep1
