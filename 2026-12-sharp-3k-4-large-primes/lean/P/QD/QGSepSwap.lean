import P.S3.Chart2Sep
import P.QD.QGGraphPt
import P.QD.QGTangency

/-!
# QD/QGSepSwap — `ChartSepC` discharged at the quarter by swapping in a separated chart

`S3.CZ.exists_sepChart` (`P/S3/Chart2Sep.lean`, copied unchanged) uses the matched minimum only through
`focalProduct_proof`; `exists_sepChart_q` is the same proof at `QM.T` with `focalProduct_proof_trio` (QGTangency) and
the quarter's unitary bound and Q16. A separated chart `G'` with the same graph points gives section 3 data `S3'`
(same response and projected equations); `QTangentGraph` and `IsQuarterActive` see `S3` only through `S3.G.graphPoints`
and `S3.f`, so `QuarterTangentGraphInput` follows from the inputs of `quarterChartG_of_seed` without `ChartSepC`.
-/

open MvPolynomial

noncomputable section

namespace Circle.QD

variable {m₁ m₂ m₃ : ℕ}

/-- `exists_sepChart` at a quarter model -/
theorem exists_sepChart_q (QM : QuarterModel m₁ m₂ m₃) {Rsp : SeparatedResponse m₁ m₂ m₃}
    (G : FocalChart m₁ m₂ m₃) (hG : IsFocalChart QM.T Rsp G) :
    ∃ G' : FocalChart m₁ m₂ m₃, IsFocalChart QM.T Rsp G' ∧ _root_.S3.G16.ChartSep G' ∧
      G'.graphPoints QM.T = G.graphPoints QM.T := by
  have hprod := _root_.S3.focalProduct_proof_trio QM.T (QA.quarterUnitaryRankBound QM) (quarter_nonempty3 QM)
    Rsp (QA.quarter_bD_eq_bE_proved QA.quarterUnitaryRankBound QM).le G hG
  have hv₀ := hG.1
  refine ⟨_root_.S3.CZ.sepChart G, _root_.S3.CZ.isFocalChart_sepChart hG hprod,
    _root_.S3.CZ.chartSep_sepChart G, ?_⟩
  ext pt
  constructor
  · rintro ⟨t, v, h1, h2, hv, hvρ, rfl⟩
    exact ⟨t, v, h1, h2, hv, hvρ, by rw [_root_.S3.CZ.sepChart_y hprod hv₀ h2 hv hvρ]⟩
  · rintro ⟨t, v, h1, h2, hv, hvρ, rfl⟩
    exact ⟨t, v, h1, h2, hv, hvρ, by rw [_root_.S3.CZ.sepChart_y hprod hv₀ h2 hv hvρ]⟩

/-- the section 3 data with the chart replaced by one with the same graph points -/
def S3Data.swap {T : Trio m₁ m₂ m₃} (S3 : S3Data T) (G' : FocalChart m₁ m₂ m₃) (hG' : IsFocalChart T S3.Rsp G')
    (hgr : G'.graphPoints T = S3.G.graphPoints T) : S3Data T where
  Rsp := S3.Rsp
  hR := S3.hR
  G := G'
  hG := hG'
  f := S3.f
  hf := by rw [hgr]; exact S3.hf

/-- `QTangentGraph` at one orbit from `QChartGData` at that orbit (the body of `quarterTangentGraph_of`) -/
theorem q_tangentGraph_at {QM : QuarterModel m₁ m₂ m₃} {S3 : S3Data QM.T} {ED : EigenData QM.T}
    {Δ : Finset (Fin ED.n)} (hΔ : IsQuarterActive QM S3 ED Δ) (hCD : S45.TG.QChartGData QM S3 ED Δ) :
    QTangentGraph QM S3 ED Δ := by
  intro D hD _hDp hDx htan
  by_contra hcon
  push Not at hcon
  obtain ⟨S, E, hDE, hSc, hGS, hbound⟩ :=
    S45.TG.tangent_bridge (S45.galClosed_active (quarterU_le_Hgen ED Δ) hΔ.2.2.2.1) hD hDx htan
  obtain ⟨p, B, r, X, W, F, hBo, hBne, hr, hXc, hWc, hXg, hopen, hF0, hFG⟩ := hCD
  refine S45.TG.chart_core S45.TG.zeroSetDense hD hDE hSc hGS hbound hBo hBne hr hXc hWc hopen hF0 hFG
    fun b hb => ?_
  obtain ⟨pt, hpt, hX⟩ := hXg b hb
  rw [hX, ← S45.TG.evalZX_eq]
  exact hcon pt hpt

/-- **`QuarterTangentGraphInput` without `ChartSepC`**: the graph eigenform with `QGraphPt` and the polar pair at
`𝒰` at every active quarter orbit -/
theorem quarterTangentGraph_of_seed
    (hseed : ∀ {m₁ m₂ m₃ : ℕ} (QM : QuarterModel m₁ m₂ m₃) (S3 : S3Data QM.T) (ED : EigenData QM.T)
      (Δ : Finset (Fin ED.n)), IsQuarterActive QM S3 ED Δ →
      ∃ sℓ, _root_.S3.O15.GraphPolar QM.T S3.Rsp ED sℓ ∧ QGraphPt QM S3 ED sℓ)
    (hpol : ∀ {m₁ m₂ m₃ : ℕ} (QM : QuarterModel m₁ m₂ m₃) (S3 : S3Data QM.T) (ED : EigenData QM.T)
      (Δ : Finset (Fin ED.n)), IsQuarterActive QM S3 ED Δ → _root_.S3.PolarAt QM.T S3.Rsp (quarterU ED Δ)) :
    QuarterTangentGraphInput := by
  intro m₁ m₂ m₃ QM S3 ED Δ hΔ
  obtain ⟨G', hG', hsep, hgr⟩ := exists_sepChart_q QM S3.G S3.hG
  let S3' := S3Data.swap S3 G' hG' hgr
  have hΔ' : IsQuarterActive QM S3' ED Δ := hΔ
  obtain ⟨sℓ, hGp, hGP⟩ := hseed QM S3' ED Δ hΔ'
  have hPt := qGraphPtAt_of hΔ' hGp (hpol QM S3' ED Δ hΔ') hGP
  have hE := S45.TG.qGraphEigenAll_of hPt (QA.quarter_claim1_proof QA.quarterUnitaryRankBound QM).1 hsep
    (fun s hs => (hΔ.2.1 s hs).ge)
  have hT := q_tangentGraph_at hΔ' (S45.TG.q_chartGData_of (quarterChartBase QM S3') hE hΔ')
  intro D hD hDp hDx htan
  obtain ⟨pt, hpt, hne⟩ := hT D hD hDp hDx htan
  exact ⟨pt, by rw [← hgr]; exact hpt, hne⟩

end Circle.QD
