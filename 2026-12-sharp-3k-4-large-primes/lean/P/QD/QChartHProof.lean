import P.S45.CITrio
import P.QD.QChartH
import P.QD.QGChartSpec
import P.QD.QGActiveVanish
import P.QD.QGraphPoint
import P.QA.Q16Final

/-!
# QD/QChartHProof — the quarter chart inputs at one active orbit (`qgap_chartH`), modulo `PlanePtTrio`

`quarterChartInputAt_of`: `QuarterChartInputAt QM S3 ED Δ` for an active orbit with `PolarAt` at `quarterU ED Δ` (the
skeleton's `hP`), all `d ≥ 1`, and the trio form of (A4) `PlanePtTrio` (the one open input, shared with the
circle). Route: `chartInputs_trio` (CITrio) at `T = QM.T` (`quarter_chartTrio`, `q16_A`), (A5) from `IsQuarterActive`
(`orbitFields_of_qActive`), `hsubΔ` from `q_active_eq_orbit`, one `Dx` (`exists_pdExt`, unique: `pdExt_unique`).
-/

noncomputable section

namespace Circle.QD

open S45

variable {m₁ m₂ m₃ : ℕ}

/-- **(A5) at the quarter**: the orbit fields at points from `IsQuarterActive` -/
theorem orbitFields_of_qActive {QM : QuarterModel m₁ m₂ m₃} {S3 : S3Data QM.T} {ED : EigenData QM.T}
    (hd : ∀ s, 1 ≤ ED.d s) {Δ : Finset (Fin ED.n)} (hΔ : IsQuarterActive QM S3 ED Δ) :
    ∀ s ∈ Δ, Iso3.OrbitFieldsPt ED s := fun s hs => by
  obtain ⟨J, hJ, hdet⟩ := Iso3.exists_J QM.T
  exact Iso3.orbitFieldsPt_of_plane ED hd s _ (quarterU_le_Hgen ED Δ)
    (orbitSet_eq_of_active hΔ.1 (quarterU_le_Hgen ED Δ) hΔ.2.2.2.1 hs) J hJ hdet

/-- **`qgap_chartH`**: the quarter chart inputs at one active polar orbit, from `PlanePtTrio` -/
theorem quarterChartInputAt_of (QM : QuarterModel m₁ m₂ m₃) (S3 : S3Data QM.T) (ED : EigenData QM.T)
    (hd : ∀ s, 1 ≤ ED.d s) {Δ : Finset (Fin ED.n)} (hΔ : IsQuarterActive QM S3 ED Δ)
    (hpol : _root_.S3.PolarAt QM.T S3.Rsp (quarterU ED Δ)) (h4 : PlanePtTrio) :
    QuarterChartInputAt QM S3 ED Δ := by
  obtain ⟨s₀, hs₀⟩ := hΔ.1.1
  obtain ⟨Dx₀, hDx₀⟩ := Circle.S45.exists_pdExt (m₁ := m₁) (m₂ := m₂) (m₃ := m₃)
  have hsubΔ : ∀ s', _root_.S3.O15.GraphPolar QM.T S3.Rsp ED s' → _root_.S3.O15.orbitSet ED s' ⊆ ↑Δ :=
    fun s' hG => by rw [q_active_eq_orbit hΔ hpol hG, _root_.S3.O15.coe_orbitFinset]
  obtain ⟨N, hC, hL, hS⟩ := chartInputs_trio (quarter_chartTrio QM) S3 (QA.quarter_bD_eq_bE_final QM) ED hd Dx₀ hDx₀
    (orbitFields_of_qActive hd hΔ) hΔ.2.1 h4 hΔ.1 hsubΔ hs₀
  refine ⟨s₀, hs₀, N, fun Dx hDx => ?_⟩
  obtain rfl := pdExt_unique hDx₀ hDx
  exact ⟨hC, hL, hS⟩

end Circle.QD
