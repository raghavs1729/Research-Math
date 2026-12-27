import P.S45.GenPointCTd
import P.S45.GenPointCircle
import P.QD.CPTransfer
import P.QD.QGActiveVanish
import P.QD.QGSepSwap
import P.QA.Q16Final
import P.S3.BQTrioRoot

/-!
# QD/QGraphPoint — the graph point (B6) and the root pin at the quarter

The B6 frame and the root pin restated over `ChartTrio` (`S45.exists_graphPoint_frame_ct`,
`S45.Sep.exists_rootAtChart_ct`, `P/S45/GenPointCT*.lean`), instantiated at a quarter model at an active orbit `Δ`
with all `d ≥ 1` and the polar pair at `quarterU ED Δ` (the polar-orbit form of the QuarterSkeleton).

Suppliers (all proved): `ChartTrio QM.T` from `QM.counts` and `QA.quarterUnitaryRankBound`; `twoR = twoK + 2`
(`QA.quarter_claim1_proof`); `b_D = b_E` (`QA.quarter_bD_eq_bE_proved`); a separated chart with the graph points of
`S3.G` (`QD.exists_sepChart_q`); the graph eigenform `sℓ` (`S3.G16.graphPolar_exists`); B3.16 at points
`S3.M17.GraphPtT S3 ED sℓ` from the proved seed (`q_rootSeedB_proved` → `q_rootAllB_of_rootSeedB` →
`q_rootAll_of_rootAllB`) and `orbitRoot_of_rootAllT`, `graphPt_of_orbitRootT`; `s₀ ∈ orbit(sℓ)` from
`q_active_eq_orbit` (`Δ` is the orbit of `sℓ`). Remaining hypotheses, at `s₀ ∈ Δ`: `N : DistNormal ED s₀`,
`DistConst ED Dx s₀` (`QuarterChartInput`), the active form with `S ≠ 0`, the logarithmic equations and
`Submersive` (fields of the distinguished form).

* `quarter_rootPin` — the skeleton's `qgap_pin`.
* `quarter_graphPoint` — `QGraphPointAt AF i y` and (Y1) `coverSubst d (S3.f i)(w, y) = 0` for every root `w` of `z`.
* `exists_qGraphPointAt` — `∃ y, QGraphPointAt pre.AF i y` for the separation data `pre`.

Source: w2-a7.tex l.692–760; at the quarter w3-norm.tex l.21–55 (`lem:w3-Zprops`).
-/

open MvPolynomial

noncomputable section

namespace Circle.QD

open S45 S45.Sep CP

variable {m₁ m₂ m₃ : ℕ}

local notation "𝕂" => Kbar m₁ m₂ m₃

/-- the chart facts of the trio at a quarter model -/
theorem quarter_chartTrio (QM : QuarterModel m₁ m₂ m₃) : ChartTrio QM.T :=
  ⟨⟨by have := QM.counts.1; omega, by have := QM.counts.2.1; omega, by have := QM.counts.2.2; omega⟩,
    QA.quarterUnitaryRankBound QM⟩

/-- B3.16 at points at the quarter, at the graph eigenform, and every member of the active orbit in its orbit -/
theorem quarter_graphPtT (QM : QuarterModel m₁ m₂ m₃) (S3d : S3Data QM.T) (ED : EigenData QM.T)
    (hd : ∀ s, 1 ≤ ED.d s) {Δ : Finset (Fin ED.n)} (hΔ : IsQuarterActive QM S3d ED Δ)
    (hpol : _root_.S3.PolarAt QM.T S3d.Rsp (quarterU ED Δ)) :
    ∃ sℓ : Fin ED.n, _root_.S3.M17.GraphPtT S3d ED sℓ ∧ ∀ s ∈ Δ, s ∈ _root_.S3.O15.orbitSet ED sℓ := by
  have hn := quarter_nonempty3 QM
  obtain ⟨sℓ, hG⟩ := _root_.S3.G16.graphPolar_exists QM.T hn (QA.quarterUnitaryRankBound QM) S3d.Rsp S3d.hR ED
  have hRS := _root_.S3.GPt.q_rootSeedB_proved S45.AlgBranch.holFDeriv gpt_branchValExists QM S3d ED hd
    (quarter_twoK_lt_rank QM) sℓ hG fun _ hG' _ => _root_.S3.CZ.chartNearZero_of hn hG'
  have hR := _root_.S3.M17.q_rootAll_of_rootAllB
    (_root_.S3.GPt.q_rootAllB_of_rootSeedB S45.AlgBranch.holFDeriv QM S3d ED sℓ hRS)
  refine ⟨sℓ, _root_.S3.GPt.graphPt_of_orbitRootT (_root_.S3.M17.orbitRoot_of_rootAllT hd hR), fun s hs => ?_⟩
  rw [q_active_eq_orbit hΔ hpol hG, ← Finset.mem_coe, _root_.S3.O15.coe_orbitFinset] at hs
  exact hs

/-- **the root pinned by a chart at the quarter** (QuarterSkeleton's `qgap_pin`) -/
theorem quarter_rootPin (QM : QuarterModel m₁ m₂ m₃) (S3d : S3Data QM.T) (ED : EigenData QM.T)
    (hd : ∀ s, 1 ≤ ED.d s) {Δ : Finset (Fin ED.n)} (hΔ : IsQuarterActive QM S3d ED Δ)
    (hpol : _root_.S3.PolarAt QM.T S3d.Rsp (quarterU ED Δ)) {s₀ : Fin ED.n} (hs₀ : s₀ ∈ Δ)
    (N : DistNormal ED s₀) {Dx : Idx m₁ m₂ m₃ → Derivation ℂ (Kbar m₁ m₂ m₃) (Kbar m₁ m₂ m₃)} (hDx : PdExt Dx)
    (hC : DistConst ED Dx s₀) (AF : ActiveForm ED Δ Dx s₀) {w₀ : 𝕂}
    (hw₀ : w₀ ^ Δ.card = polyBar (X none)) :
    ∃ (G : FocalChart m₁ m₂ m₃) (j : ℕ), RootAtChart G AF (algebraMap ℂ 𝕂 (zetaPow Δ.card j) * w₀) := by
  obtain ⟨sℓ, hGP, horbit⟩ := quarter_graphPtT QM S3d ED hd hΔ hpol
  obtain ⟨G, hG, hsep, -⟩ := exists_sepChart_q QM S3d.G S3d.hG
  obtain ⟨j, hj⟩ := exists_rootAtChart_ct (quarter_chartTrio QM) S3d G hG hsep
    (QA.quarter_claim1_proof QA.quarterUnitaryRankBound QM).1 hGP (horbit s₀ hs₀) N hDx hΔ.1 hs₀ hC AF hw₀
  exact ⟨G, j, hj⟩

/-- **B6 at the quarter**: the graph point of list `i`, with (Y1) at every root of `z` -/
theorem quarter_graphPoint (QM : QuarterModel m₁ m₂ m₃) (S3d : S3Data QM.T) (ED : EigenData QM.T)
    (hd : ∀ s, 1 ≤ ED.d s) {Δ : Finset (Fin ED.n)} (hΔ : IsQuarterActive QM S3d ED Δ)
    (hpol : _root_.S3.PolarAt QM.T S3d.Rsp (quarterU ED Δ)) {s₀ : Fin ED.n} (hs₀ : s₀ ∈ Δ)
    (N : DistNormal ED s₀) {Dx : Idx m₁ m₂ m₃ → Derivation ℂ (Kbar m₁ m₂ m₃) (Kbar m₁ m₂ m₃)} (hDx : PdExt Dx)
    (hC : DistConst ED Dx s₀) (AF : ActiveForm ED Δ Dx s₀) (hS : Sval 𝕂 QM.T AF.ρ AF.nv ≠ 0)
    (hlog : ∀ i a, listOf a = i →
      alphaLog 𝕂 QM.T AF.nv i a * Sval 𝕂 QM.T AF.ρ AF.nv = Dx a (Sval 𝕂 QM.T AF.ρ AF.nv))
    (hsub : Submersive AF) (i : Fin 3) :
    ∃ y : Idx m₁ m₂ m₃ → 𝕂, QGraphPointAt AF i y ∧
      ∀ (w : 𝕂) (d : ℕ), w ^ d = polyBar (X none) →
        MvPolynomial.aeval (ptY w i y) (Circle.coverSubst d (S3d.f i)) = 0 := by
  obtain ⟨sℓ, hGP, horbit⟩ := quarter_graphPtT QM S3d ED hd hΔ hpol
  obtain ⟨G, hG, hsep, hgp⟩ := exists_sepChart_q QM S3d.G S3d.hG
  obtain ⟨y, h1, h2, h3, h4, h5⟩ := exists_graphPoint_frame_ct (quarter_chartTrio QM)
    (QA.quarter_bD_eq_bE_proved QA.quarterUnitaryRankBound QM) (s3WithChart S3d G hG hgp) hsep
    (QA.quarter_claim1_proof QA.quarterUnitaryRankBound QM).1 hGP (horbit s₀ hs₀) N hDx hΔ.1 hs₀ hC AF hS hlog
    hsub i
  exact ⟨y, ⟨h1, h2, h3, h4⟩, h5⟩

/-- **`∃ y, QGraphPointAt pre.AF i y`** for the separation data at a polar active orbit -/
theorem exists_qGraphPointAt (QM : QuarterModel m₁ m₂ m₃) (S3d : S3Data QM.T) (ED : EigenData QM.T)
    (hd : ∀ s, 1 ≤ ED.d s) {Δ : Finset (Fin ED.n)} (hΔ : IsQuarterActive QM S3d ED Δ)
    (hpol : _root_.S3.PolarAt QM.T S3d.Rsp (quarterU ED Δ))
    {Dx : Idx m₁ m₂ m₃ → Derivation ℂ (Kbar m₁ m₂ m₃) (Kbar m₁ m₂ m₃)} (hDx : PdExt Dx)
    (pre : QSepCoverPre QM S3d ED Δ Dx) (N : DistNormal ED pre.s₀) (hC : DistConst ED Dx pre.s₀) (i : Fin 3) :
    ∃ y : Idx m₁ m₂ m₃ → 𝕂, QGraphPointAt pre.AF i y := by
  obtain ⟨y, hy, -⟩ := quarter_graphPoint QM S3d ED hd hΔ hpol pre.hs₀ N hDx hC pre.AF pre.hS pre.hi pre.hsub i
  exact ⟨y, hy⟩

end Circle.QD
