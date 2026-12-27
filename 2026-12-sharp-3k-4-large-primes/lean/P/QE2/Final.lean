import P.QE2.Unmarked
import P.QE2.RankDrop
import P.QE2.Counts2
import P.QE2.Assemble

/-!
# QE2/Final — **`QE.Q37IncidenceL`** from the named inputs

All four blocks are proved (`blockStart`, `blockRankDrop`, `blockUnmarked`, `blockCounts`). Named inputs:
* `Fi1All` (eq:fi1 for every list; paper `prop:w3-orbit`(iv), w3-orbit.tex l.297);
* `ChartsHypT` (Theorem A's field `charts`, quarter trio);
* `TangencyT` (Theorem A's field `tangency`, quarter trio);
* `QE.Q36PhaseIrr` (irreducibility of the phases) and `QB.Q37Generic` (generic rows; used only for the root count),
  both in their current forms.
-/

noncomputable section

namespace Circle.QE2

open Circle Circle.QB Circle.QE

/-- **`Q37IncidenceL` from the named inputs** -/
theorem q37IncidenceL_proof
    (hfi : QuarterUnitaryRankBound → ∀ {m₁ m₂ m₃ : ℕ} (QM : QuarterModel m₁ m₂ m₃) (S3 : S3Data QM.T),
      Fi1All S3)
    (hch : QuarterUnitaryRankBound → ∀ {m₁ m₂ m₃ : ℕ} (QM : QuarterModel m₁ m₂ m₃) (S3 : S3Data QM.T),
      ChartsHypT QM.T S3)
    (htang : QuarterUnitaryRankBound → ∀ {m₁ m₂ m₃ : ℕ} (QM : QuarterModel m₁ m₂ m₃) (S3 : S3Data QM.T),
      TangencyT QM.T S3)
    (hirr : Q36PhaseIrr) (hgen : Q37Generic) : Q37IncidenceL :=
  q37IncidenceL_of_blocks blockStart blockRankDrop blockUnmarked blockCounts hfi hch htang hirr hgen

end Circle.QE2
