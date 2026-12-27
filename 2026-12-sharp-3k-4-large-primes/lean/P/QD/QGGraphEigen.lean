import P.S3.Chart4QGraph
import P.QD.QGChartBase
import P.QA.Claim1

/-!
# QD/QGGraphEigen — `QGraphEigenAll` from the quarter port, plugged in

`S45.TG.qGraphEigenAll_all` (`P/S3/Chart4QGraph.lean` with its closure copied
unchanged; `QGraphEigenAllC` = `QGraphEigenAll`, same body) from `QGraphPtAt` (B3.16 at points, quarter), claim (1)
at `QM.T` (proved: `QA.quarter_claim1_proof`) and `ChartSepC S3.G`. So `QuarterChartGInput`, hence
`QuarterTangentGraphInput`, rests on `QGraphPtAt` and `ChartSepC` alone.
-/

noncomputable section

namespace Circle.QD

/-- **`QuarterChartGInput`** from `QGraphPtAt` and `ChartSepC` -/
theorem quarterChartG_of_pt
    (hP : ∀ {m₁ m₂ m₃ : ℕ} (QM : QuarterModel m₁ m₂ m₃) (S3 : S3Data QM.T) (ED : EigenData QM.T)
      (Δ : Finset (Fin ED.n)), IsQuarterActive QM S3 ED Δ → S45.TG.QGraphPtAt QM S3 ED ↑Δ)
    (hsep : ∀ {m₁ m₂ m₃ : ℕ} (QM : QuarterModel m₁ m₂ m₃) (S3 : S3Data QM.T), S45.TG.ChartSepC S3.G) :
    QuarterChartGInput :=
  quarterChartG_of' (S45.TG.qGraphEigenAll_all hP
    (fun QM => (QA.quarter_claim1_proof QA.quarterUnitaryRankBound QM).1) hsep)

end Circle.QD
