import P.QE2.AbsChain
import P.QE.QuarterFinalQE

/-!
# QE2/QuarterFinalQE3 — the quarter theorem (small counts) with the chain over the cover's own `F`

Compared with `QuarterInputsQE`: `q36gal : QE.Q36Galois` (universal form) is replaced by the simple point's
`Q36GaloisAbs` (for absolutely irreducible `F`) and the cover's absolute irreducibility `coverAbs : CoverItemAbs`
(`QD2.CoverFieldAbs`); `q37incL : QE.Q37IncidenceL` is replaced by its proof `q37IncidenceLA_proof` from
`Fi1All` (every list), `ChartsHypT`, `TangencyT`.
-/

namespace Circle.QE2

open Circle Circle.QB Circle.QE

/-- the named inputs of the quarter theorem after the quarter width -/
structure QuarterInputsQE3 : Prop where
  q16P : QuarterPInput13
  line : LineResponseTrio
  projEq : ProjEqTrio
  cover : QuarterCoverInput
  /-- the cover factors are absolutely irreducible (eq:w3-sep; `QD2.CoverFieldAbs`) -/
  coverAbs : CoverItemAbs
  q35 : Q35Generic
  q36simple : Q36RootSimple
  /-- the corrected Galois input (proved there: `Mono.QGal.q36GaloisAbs_proof`) -/
  q36galAbs : Q36GaloisAbs
  /-- eq:fi1 for every list (`prop:w3-orbit`(iv)) -/
  fi1 : QuarterUnitaryRankBound → ∀ {m₁ m₂ m₃ : ℕ} (QM : QuarterModel m₁ m₂ m₃) (S3 : S3Data QM.T),
    Fi1All S3
  /-- Theorem A's field `charts`, quarter trio -/
  charts : QuarterUnitaryRankBound → ∀ {m₁ m₂ m₃ : ℕ} (QM : QuarterModel m₁ m₂ m₃) (S3 : S3Data QM.T),
    ChartsHypT QM.T S3
  /-- Theorem A's field `tangency`, quarter trio -/
  tangency : QuarterUnitaryRankBound → ∀ {m₁ m₂ m₃ : ℕ} (QM : QuarterModel m₁ m₂ m₃) (S3 : S3Data QM.T),
    TangencyT QM.T S3

theorem QuarterInputsQE3.toInputs (h : QuarterInputsQE3) : QuarterInputs where
  q11 := q11Claim_proved
  q16 := q16Claim_of (quarterPInput_of13 h.q16P)
  chart := focalChartTrio_of h.line
  projEq := h.projEq
  cover := h.cover
  q37 :=
    have hgen : Q37GenericA := q37GenericA_of2 (q37Generic2A_of h.q35
      (q36Phases_of (q36PhaseSimple_of h.q36simple) (q36PhaseDisjoint_of h.q36simple))
      (q36MonodromyA_of h.q36simple h.q36galAbs))
    q37StrongA_of' h.coverAbs hgen (q37IncidenceLA_proof h.fi1 h.charts h.tangency hgen)
  q38 := q38DegreeZero_of (q38Section_of_det (q38Det_of2 (q38Det2_of3 q38Det3_proof)))

/-- **The quarter theorem (small counts)** from `QuarterInputsQE3` -/
theorem quarterTheoremSmall_of_inputsQE3 (hI : QuarterInputsQE3) : CirclePlan.QuarterTheoremSmall :=
  quarterTheoremSmall_of_inputs hI.toInputs quarterUnitaryRankBound_proved

end Circle.QE2
