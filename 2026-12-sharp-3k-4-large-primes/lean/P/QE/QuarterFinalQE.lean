import P.QB.QuarterFinal12
import P.QE.Q37L
import P.QE.Q36MonoMain
import P.QE.Q38Main
import P.QE.PhaseTwo3

/-!
# QE/QuarterFinalQE — the quarter theorem (small counts) with this results

Compared with `QuarterInputs12`:
* `q38det : Q38Det3` is gone (proved: `q38Det3_proof`);
* `q36mon : Q36Monodromy` is replaced by `q36gal : Q36Galois` (the per-phase Galois inputs; `q36Monodromy_of`);
* `q37inc : Q37Incidence` (false as stated, see `QE/Q37L.lean`) is replaced by the corrected `q37incL : Q37IncidenceL`
  (`q37Strong_of'`).
-/

namespace Circle.QE

open Circle Circle.QB

/-- the named inputs of the quarter theorem after this argument -/
structure QuarterInputsQE : Prop where
  /-- Q14–Q16 -/
  q16P : QuarterPInput13
  /-- Q17–Q18 -/
  line : LineResponseTrio
  /-- Q20 -/
  projEq : ProjEqTrio
  /-- Q21–Q33 -/
  cover : QuarterCoverInput
  /-- Q35 (`lem:w3-inj`) -/
  q35 : Q35Generic
  /-- Q36 (`lem:w3-phases`): simple nonzero roots -/
  q36simple : Q36RootSimple
  /-- Q36 (`lem:w3-phases`): double transitivity and a transposition in each phase (Galois form) -/
  q36gal : Q36Galois
  /-- Q37 (`lem:w3-incidence`), corrected: genericity of the coefficients of list `l` -/
  q37incL : Q37IncidenceL

theorem QuarterInputsQE.toInputs (h : QuarterInputsQE) : QuarterInputs where
  q11 := q11Claim_proved
  q16 := q16Claim_of (quarterPInput_of13 h.q16P)
  chart := focalChartTrio_of h.line
  projEq := h.projEq
  cover := h.cover
  q37 := q37Strong_of' (fun hQU _ _ _ QM S3 => quarter_cover' h.cover hQU QM S3)
    (q37Generic_of2 (q37Generic2_of h.q35
      (q36Phases_of (q36PhaseSimple_of h.q36simple) (q36PhaseDisjoint_of h.q36simple))
      (q36Monodromy_of h.q36simple h.q36gal))) h.q37incL
  q38 := q38DegreeZero_of (q38Section_of_det (q38Det_of2 (q38Det2_of3 q38Det3_proof)))

/-- **The quarter theorem (small counts)** from `QuarterInputsQE` -/
theorem quarterTheoremSmall_of_inputsQE (hI : QuarterInputsQE) : CirclePlan.QuarterTheoremSmall :=
  quarterTheoremSmall_of_inputs hI.toInputs quarterUnitaryRankBound_proved

/-- the inputs with the Galois input split: the library fact `LTensor`, the irreducibility of the phases and a
transposition per phase (double transitivity proved, `q36Galois_of`) -/
structure QuarterInputsQE2 : Prop where
  q16P : QuarterPInput13
  line : LineResponseTrio
  projEq : ProjEqTrio
  cover : QuarterCoverInput
  q35 : Q35Generic
  q36simple : Q36RootSimple
  /-- library fact (tensor product of domains over `ℂ`; `LTensor`, the assembler's field `tensor`) -/
  tensor : Circle.S5c.LTensor
  /-- the phases `F(ζ_j z^{Q/d}, x)` are irreducible (absolute irreducibility of `F`, `eq:w3-sep`) -/
  q36irr : Q36PhaseIrr
  /-- a transposition inside each phase (Theorem A's (G2), per phase) -/
  q36swap : Q36Swap
  /-- Q37, corrected -/
  q37incL : Q37IncidenceL

/-- **The quarter theorem (small counts)** from `QuarterInputsQE2` -/
theorem quarterTheoremSmall_of_inputsQE2 (hI : QuarterInputsQE2) : CirclePlan.QuarterTheoremSmall :=
  quarterTheoremSmall_of_inputsQE
    ⟨hI.q16P, hI.line, hI.projEq, hI.cover, hI.q35, hI.q36simple,
      q36Galois_of hI.tensor hI.q36irr hI.q36swap, hI.q37incL⟩

end Circle.QE
