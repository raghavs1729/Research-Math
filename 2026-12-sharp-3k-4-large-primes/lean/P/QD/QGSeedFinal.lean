import P.QD.QGRootSeed
import P.S3.Chart0Main
import P.QD.QGPolarOrbit

/-!
# QD/QGSeedFinal — the seed of `quarterTangentEP_of` at every quarter model with all `d ≥ 1`

`GraphPolar` from `S3.G16.graphPolar_exists` (any trio; at the quarter with its unitary bound), `QGraphPt`
from `QRootSeedB` (`q_rootSeedB_proved`, QGRootSeed; `ChartNearZero` by `chartNearZero_of`, `HolFDeriv` by
the algebraic branch). Remaining hypotheses: the library statement `BranchValExists` (any trio, as in Theorem A), `twoK < rank ω`
at `QM.T` (as in Theorem A), and `∀ s, 1 ≤ ED.d s`.
-/

noncomputable section

namespace Circle.QD

/-- **the seed** at a quarter model with all `d ≥ 1` -/
theorem quarterSeed_proved (hbr : _root_.S3.GPt.BranchValExists) {m₁ m₂ m₃ : ℕ} (QM : QuarterModel m₁ m₂ m₃)
    (hlt : twoK QM.T < (omegaGen QM.T).rank) (S3 : S3Data QM.T) (ED : EigenData QM.T) (hd : ∀ s, 1 ≤ ED.d s) :
    ∃ sℓ, _root_.S3.O15.GraphPolar QM.T S3.Rsp ED sℓ ∧ QGraphPt QM S3 ED sℓ := by
  obtain ⟨sℓ, hG⟩ := _root_.S3.G16.graphPolar_exists QM.T (quarter_nonempty3 QM) (QA.quarterUnitaryRankBound QM)
    S3.Rsp S3.hR ED
  exact ⟨sℓ, quarterSeed_of hd hG (_root_.S3.GPt.q_rootSeedB_proved S45.AlgBranch.holFDeriv hbr QM S3 ED hd hlt sℓ
    hG fun _ hG' _ => _root_.S3.CZ.chartNearZero_of (quarter_nonempty3 QM) hG')⟩

end Circle.QD

namespace Circle.QD

/-- **`QuarterTangentEInputP` with all `d ≥ 1`** (the form of the quarter assembly: `QuarterOrbitP` carries
`∀ s, 1 ≤ ED.d s`) -/
def QuarterTangentEInputPD : Prop :=
  ∀ {m₁ m₂ m₃ : ℕ} (QM : QuarterModel m₁ m₂ m₃) (S3 : S3Data QM.T) (ED : EigenData QM.T)
    (Δ : Finset (Fin ED.n)), (∀ s, 1 ≤ ED.d s) → IsQuarterActive QM S3 ED Δ →
    _root_.S3.PolarAt QM.T S3.Rsp (quarterU ED Δ) →
    ∀ D : MvPolynomial (ZX m₁ m₂ m₃) ℂ, Irreducible D → LaurentPrimitive D → (∃ a, some a ∈ D.vars) →
      S45.Tangent ED Δ D → MvPolynomial.aeval genE (atOne D) ≠ 0

/-- **`QuarterTangentEInputPD`** from `BranchValExists`, `twoK < rank ω` and `QuarterActiveGraphVanish` -/
theorem quarterTangentEPD_of (hbr : _root_.S3.GPt.BranchValExists)
    (hlt : ∀ {m₁ m₂ m₃ : ℕ} (QM : QuarterModel m₁ m₂ m₃), twoK QM.T < (omegaGen QM.T).rank)
    (hV : QuarterActiveGraphVanish) : QuarterTangentEInputPD := by
  intro m₁ m₂ m₃ QM S3 ED Δ hd hΔ hpol
  have hT := q_tangentGraph_polar hΔ hpol fun S3' _ _ => quarterSeed_proved hbr QM (hlt QM) S3' ED hd
  exact quarter_tangentE_at QM S3 ED Δ hΔ hT (_root_.S3.q_activeGraphInput_proof QM S3 ED Δ (hV QM S3 ED Δ hΔ))
    (quarterPolarE_at hpol)

end Circle.QD
