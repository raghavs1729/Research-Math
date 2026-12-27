import P.QD.QGSepSwap
import P.QD.QGAdapters

/-!
# QD/QGPolarOrbit — the item-1 chain at the polar orbit (the polar pair at `𝒰` as a hypothesis on `Δ`)

**Statement finding** (the admission finding, `P/QPol/OrbitP.lean`, applied here):
`QuarterPolarII`, `QuarterPolarEInput` and the hypothesis `hpol` of `quarterTangentGraph_of_seed` ask for the polar
pair at `𝒰 = quarterU ED Δ` for EVERY `Δ` with `IsQuarterActive`; the source gives it only for `Δ` the Galois orbit
of the polar eigenform `ℓ` (`w3-orbit.tex` l.149–151: `Δ` is DEFINED as that orbit), so those inputs are unsupported
for other active orbits (possibly false). The quarter assembly now uses `Δ := galOrbit ED i₀` with `i₀` polar,
`d_{i₀} = 1`, throughout, where the quarter chart supplies `S3.PolarAt QM.T SD.Rsp (quarterU ED Δ)` (`QC2Fi1.lean` l.302).

Corrected form here: `QuarterTangentEInputP` = `QuarterTangentEInput` with the extra hypothesis
`S3.PolarAt QM.T S3.Rsp (quarterU ED Δ)` on `Δ` (exact difference: one added premise). It holds at the assembly's
`Δ = galOrbit ED i₀` with `PolarAt`. `quarterTangentEP_of` proves it from the seed (graph eigenform with
`QGraphPt`) and `QuarterActiveGraphVanish` only: the polar pair now comes from the premise, so `QuarterPolarII` is no
longer needed (`QPolarE` from the premise's (ii), `quarterPolarE_at`).
-/

open MvPolynomial

noncomputable section

namespace Circle.QD

variable {m₁ m₂ m₃ : ℕ}

/-- **corrected `QuarterTangentEInput`**: with the polar pair at `𝒰` as a premise on `Δ` -/
def QuarterTangentEInputP : Prop :=
  ∀ {m₁ m₂ m₃ : ℕ} (QM : QuarterModel m₁ m₂ m₃) (S3 : S3Data QM.T) (ED : EigenData QM.T)
    (Δ : Finset (Fin ED.n)), IsQuarterActive QM S3 ED Δ → _root_.S3.PolarAt QM.T S3.Rsp (quarterU ED Δ) →
    ∀ D : MvPolynomial (ZX m₁ m₂ m₃) ℂ, Irreducible D → LaurentPrimitive D → (∃ a, some a ∈ D.vars) →
      S45.Tangent ED Δ D → aeval genE (atOne D) ≠ 0

/-- `QPolarE` at `Δ` from the polar pair at `𝒰` (its (ii), the adapter) -/
theorem quarterPolarE_at {QM : QuarterModel m₁ m₂ m₃} {S3 : S3Data QM.T} {ED : EigenData QM.T}
    {Δ : Finset (Fin ED.n)} (hpol : _root_.S3.PolarAt QM.T S3.Rsp (quarterU ED Δ)) : QPolarE ED Δ := by
  obtain ⟨-, Y', hY, g, hg, hs, -⟩ := hpol
  exact S45.Sep.polarEBody_of_II QM.T S3.Rsp (quarterU ED Δ) ⟨Y', hY, g, hg, hs⟩

/-- `QTangentGraph` at one polar orbit from the seed (the per-orbit body of `quarterTangentGraph_of_seed`) -/
theorem q_tangentGraph_polar {QM : QuarterModel m₁ m₂ m₃} {S3 : S3Data QM.T} {ED : EigenData QM.T}
    {Δ : Finset (Fin ED.n)} (hΔ : IsQuarterActive QM S3 ED Δ)
    (hpol : _root_.S3.PolarAt QM.T S3.Rsp (quarterU ED Δ))
    (hseed : ∀ S3' : S3Data QM.T, S3'.Rsp = S3.Rsp → S3'.f = S3.f →
      ∃ sℓ, _root_.S3.O15.GraphPolar QM.T S3'.Rsp ED sℓ ∧ QGraphPt QM S3' ED sℓ) :
    QTangentGraph QM S3 ED Δ := by
  obtain ⟨G', hG', hsep, hgr⟩ := exists_sepChart_q QM S3.G S3.hG
  let S3' := S3Data.swap S3 G' hG' hgr
  have hΔ' : IsQuarterActive QM S3' ED Δ := hΔ
  obtain ⟨sℓ, hGp, hGP⟩ := hseed S3' rfl rfl
  have hPt := qGraphPtAt_of hΔ' hGp hpol hGP
  have hE := S45.TG.qGraphEigenAll_of hPt (QA.quarter_claim1_proof QA.quarterUnitaryRankBound QM).1 hsep
    (fun s hs => (hΔ.2.1 s hs).ge)
  have hT := q_tangentGraph_at hΔ' (S45.TG.q_chartGData_of (quarterChartBase QM S3') hE hΔ')
  intro D hD hDp hDx htan
  obtain ⟨pt, hpt, hne⟩ := hT D hD hDp hDx htan
  exact ⟨pt, by rw [← hgr]; exact hpt, hne⟩

/-- **`QuarterTangentEInputP`** from the seed and `QuarterActiveGraphVanish` -/
theorem quarterTangentEP_of
    (hseed : ∀ {m₁ m₂ m₃ : ℕ} (QM : QuarterModel m₁ m₂ m₃) (S3 : S3Data QM.T) (ED : EigenData QM.T)
      (Δ : Finset (Fin ED.n)), IsQuarterActive QM S3 ED Δ →
      ∃ sℓ, _root_.S3.O15.GraphPolar QM.T S3.Rsp ED sℓ ∧ QGraphPt QM S3 ED sℓ)
    (hV : QuarterActiveGraphVanish) : QuarterTangentEInputP := by
  intro m₁ m₂ m₃ QM S3 ED Δ hΔ hpol
  have hT := q_tangentGraph_polar hΔ hpol fun S3' _ hf => hseed QM S3' ED Δ (by
    have : IsQuarterActive QM S3' ED Δ ↔ IsQuarterActive QM S3 ED Δ := by
      unfold IsQuarterActive; rw [hf]
    exact this.2 hΔ)
  exact quarter_tangentE_at QM S3 ED Δ hΔ hT (_root_.S3.q_activeGraphInput_proof QM S3 ED Δ (hV QM S3 ED Δ hΔ))
    (quarterPolarE_at hpol)

end Circle.QD
