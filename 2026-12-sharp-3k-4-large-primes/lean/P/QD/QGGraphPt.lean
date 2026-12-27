import P.S45.TanGraphPtWire
import P.QD.QGGraphEigen

/-!
# QD/QGGraphPt — `QGraphPtAt` at the quarter from `GraphPt` (port of the wiring)

the tangent graph (`P/S45/TanGraphPtWire.lean` with its closure copied unchanged) proves
`GraphPtAt ⇐ GraphPt` from `orbitSet ED sℓ ⊆ Δ`, obtained from `active 𝒰 = Δ` at one gap plane with a polar pair
(`orbit_subset_active`, any trio), which forces the frame bound `2 m₃ + 1 ≤ L` (`IsPositiveActiveL`).

**Statement finding (none against the quarter; no `L` bound needed).** At the quarter `𝒰 = quarterU ED Δ` is one
fixed plane with `active 𝒰 = Δ` (`IsQuarterActive`); no gap planes, no grid frame, so no lower bound on any `L`.
The inclusion needs only the polar pair at `𝒰` itself, `S3.PolarAt QM.T S3.Rsp (quarterU ED Δ)` (B3.14 at `𝒰`;
paper `w3-orbit.tex` l.120–131 `lem:w3-polar`, l.265–286 `lem:w3-response`), whose (ii) is `QuarterPolarII`.

* `QGraphPt QM S3 ED sℓ` — `GraphPt` with `MM.T ↦ QM.T`.
* `qGraphPtAt_of` — per orbit, from `GraphPolar QM.T S3.Rsp ED sℓ` (the quarter Form 1 gives such `sℓ`),
  `PolarAt` at `quarterU`, `QGraphPt`.
* `quarterChartG_of_seed` — `QuarterChartGInput` from these at every active quarter orbit and `ChartSepC`.
-/

open MvPolynomial Matrix Circle S3 S3.PV S3.O15

noncomputable section

namespace Circle.QD

variable {m₁ m₂ m₃ : ℕ}

/-- `GraphPt` at a quarter model -/
def QGraphPt (QM : QuarterModel m₁ m₂ m₃) (S3 : S3Data QM.T) (ED : EigenData QM.T) (sℓ : Fin ED.n) : Prop :=
  ∀ G : FocalChart m₁ m₂ m₃, IsFocalChart QM.T S3.Rsp G → _root_.S3.G16.ChartSep G →
  ∃ cZ : MvPolynomial (ZX m₁ m₂ m₃) ℂ, cZ ≠ 0 ∧
    ∀ (t : ℂ) (v w : Idx m₁ m₂ m₃ → ℂ), G.Pt t v → w ∈ G.Kker QM.T t v → (∀ i, G.nu t v w i ≠ 0) →
      (∀ h, QM.T.Lt t (G.y t v + w) *ᵥ h = 0 ↔ ∃ h₀ ∈ G.H0 QM.T t v, ∃ c : ℂ, h = h₀ + c • w) →
      MvPolynomial.eval (_root_.S3.GPt.ptOf QM.T t (G.y t v + w)) cZ ≠ 0 →
      ∀ Lam, _root_.S3.G16.BranchVal ED (_root_.S3.GPt.ptOf QM.T t (G.y t v + w)) Lam →
        ∃ s₀ ∈ O15.orbitSet ED sℓ, ∀ h₀ ∈ G.H0 QM.T t v, ∀ β : ℂ,
          ∑ a, Lam s₀ a * _root_.S3.G16.Zt QM.T t (h₀ + β • w) a = β
/-- the wiring at the quarter: `QGraphPtAt` at every set containing the orbit of `sℓ` -/
theorem qGraphPtAt_of_graphPt {QM : QuarterModel m₁ m₂ m₃} {S3 : S3Data QM.T} {ED : EigenData QM.T}
    {sℓ : Fin ED.n} {Δ : Set (Fin ED.n)} (h : QGraphPt QM S3 ED sℓ) (hsub : O15.orbitSet ED sℓ ⊆ Δ) :
    S45.TG.QGraphPtAt QM S3 ED Δ := by
  intro G hG hsep
  obtain ⟨cZ, hcZ, H⟩ := h G hG hsep
  refine ⟨cZ, hcZ, fun t v w hpt hw hν hker hc Lam hL => ?_⟩
  obtain ⟨s₀, hs₀, hval⟩ := H t v w hpt hw hν hker hc Lam hL
  exact ⟨s₀, hsub hs₀, hval⟩

/-- **`QGraphPtAt` at an active quarter orbit** (no `L` bound) -/
theorem qGraphPtAt_of {QM : QuarterModel m₁ m₂ m₃} {S3 : S3Data QM.T} {ED : EigenData QM.T}
    {Δ : Finset (Fin ED.n)} (hΔ : IsQuarterActive QM S3 ED Δ) {sℓ : Fin ED.n}
    (hG : GraphPolar QM.T S3.Rsp ED sℓ) (hpol : _root_.S3.PolarAt QM.T S3.Rsp (quarterU ED Δ))
    (hGP : QGraphPt QM S3 ED sℓ) : S45.TG.QGraphPtAt QM S3 ED ↑Δ := by
  refine qGraphPtAt_of_graphPt hGP ?_
  rw [← hΔ.2.2.2.1]
  exact S45.TG.orbit_subset_active ED hG (quarterU_le_Hgen ED Δ) hpol

/-- **`QuarterChartGInput`** from the graph eigenform with `QGraphPt`, the polar pair at `𝒰`, and `ChartSepC` -/
theorem quarterChartG_of_seed
    (hseed : ∀ {m₁ m₂ m₃ : ℕ} (QM : QuarterModel m₁ m₂ m₃) (S3 : S3Data QM.T) (ED : EigenData QM.T)
      (Δ : Finset (Fin ED.n)), IsQuarterActive QM S3 ED Δ →
      ∃ sℓ, GraphPolar QM.T S3.Rsp ED sℓ ∧ QGraphPt QM S3 ED sℓ)
    (hpol : ∀ {m₁ m₂ m₃ : ℕ} (QM : QuarterModel m₁ m₂ m₃) (S3 : S3Data QM.T) (ED : EigenData QM.T)
      (Δ : Finset (Fin ED.n)), IsQuarterActive QM S3 ED Δ → _root_.S3.PolarAt QM.T S3.Rsp (quarterU ED Δ))
    (hsep : ∀ {m₁ m₂ m₃ : ℕ} (QM : QuarterModel m₁ m₂ m₃) (S3 : S3Data QM.T), S45.TG.ChartSepC S3.G) :
    QuarterChartGInput :=
  quarterChartG_of_pt (fun QM S3 ED Δ hΔ => by
    obtain ⟨sℓ, hG, hGP⟩ := hseed QM S3 ED Δ hΔ
    exact qGraphPtAt_of hΔ hG (hpol QM S3 ED Δ hΔ) hGP) hsep

end Circle.QD
