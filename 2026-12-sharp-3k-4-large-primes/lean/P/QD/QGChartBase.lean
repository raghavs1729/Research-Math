import P.S3.Chart1Final
import P.QD.QGTanGraph2

/-!
# QD/QGChartBase — `QChartBase` proved, plugged in

`S3.CZ.chartBase_quarter QM S3 : ChartBaseT QM.T S3` (its `P/S3` closure copied
unchanged; `ChartBaseT` = `ChartBase` with `MM.T ↦ T`), which is `S45.TG.QChartBase QM S3` by definition.
So `QuarterChartGInput` rests on `QGraphEigenAll` alone.
-/

noncomputable section

namespace Circle.QD

/-- **`QChartBase`, proved** -/
theorem quarterChartBase {m₁ m₂ m₃ : ℕ} (QM : QuarterModel m₁ m₂ m₃) (S3 : S3Data QM.T) :
    S45.TG.QChartBase QM S3 :=
  _root_.S3.CZ.chartBase_quarter QM S3

/-- **`QuarterChartGInput` from `QGraphEigenAll` alone** -/
theorem quarterChartG_of'
    (hE : ∀ {m₁ m₂ m₃ : ℕ} (QM : QuarterModel m₁ m₂ m₃) (S3 : S3Data QM.T) (ED : EigenData QM.T)
      (Δ : Finset (Fin ED.n)), IsQuarterActive QM S3 ED Δ → S45.TG.QGraphEigenAll QM S3 ED Δ) :
    QuarterChartGInput :=
  quarterChartG_of quarterChartBase hE

end Circle.QD
