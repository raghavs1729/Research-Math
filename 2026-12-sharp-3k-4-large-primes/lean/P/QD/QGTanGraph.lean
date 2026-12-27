import P.S45.TanGraphMain
import P.QD.QGTangentE

/-!
# QD/QGTanGraph — `QuarterTangentGraphInput` (B4.7 (a) at the quarter) from the quarter chart of `ℓ`

the tangent graph (files `TanGraphStmt`, `TanGraphBridge`, `TanGraphZero`, `TanGraphMain`
copied unchanged) proves `TangentGraphInput` from the named section 3 input `ChartGInput` (`ChartGData`: the chart
`x = y + Σ c_j h_j` of the distinguished eigenform through the focal graph, open, with `∂_{c_j}x` in `G` off a
proper algebraic subset) and the library fact `ZeroSetDense` (proved there, `zeroSetDense`). The proof uses the
positive active orbit only for the Galois-closedness of `Δ` (`tangent_bridge`); at the quarter it comes from
`IsQuarterActive` (`galClosed_active`).

* `QChartGData QM S3 ED Δ` — `ChartGData` with `MM.T ↦ QM.T`.
* `QuarterChartGInput` — named input (quarter): `QChartGData` at every active quarter orbit. Source: `w2-a7.tex`
  l.535–537 and `prop:w2-planes`, `lem:w2-leaves`, `ℓ ∈ Δ`, at the quarter by `w3-norm.tex` l.43–55 and
  `prop:w3-orbit` (iv) (`w3-orbit.tex` l.296–297).
* `quarterTangentGraph_of : QuarterChartGInput → QuarterTangentGraphInput` (the proof, the orbit fact
  replaced).
-/

open MvPolynomial Filter Topology

noncomputable section

namespace Circle

namespace S45

namespace TG

variable {m₁ m₂ m₃ : ℕ}

/-- **the chart of `ℓ` through the focal graph, with `∂_{c_j}x ∈ G`** (see the module docstring): parameters
`b ∈ B ⊆ ℂ^p` open, nonempty (graph variables), `c ∈ ball(0, r) ⊆ ℂ³`; `X b` is a point of the graph of
`S3.G`; the chart is open (a local coordinate change); off the zero set of a nonzero polynomial `F`, each
`W_j b = ∂_{c_j}Ψ` is the value at `Ψ(b, c)` of a rational section of `G`. -/
def QChartGData (QM : QuarterModel m₁ m₂ m₃) (S3 : S3Data QM.T) (ED : EigenData QM.T)
    (Δ : Finset (Fin ED.n)) : Prop :=
  ∃ (p : ℕ) (B : Set (Fin p → ℂ)) (r : ℝ) (X : (Fin p → ℂ) → ZX m₁ m₂ m₃ → ℂ)
    (W : Fin 3 → (Fin p → ℂ) → Idx m₁ m₂ m₃ → ℂ) (F : MvPolynomial (ZX m₁ m₂ m₃) ℂ),
    IsOpen B ∧ B.Nonempty ∧ 0 < r ∧ ContinuousOn X B ∧ (∀ j, ContinuousOn (W j) B) ∧
    (∀ b ∈ B, ∃ pt ∈ S3.G.graphPoints QM.T, X b = ptZX pt) ∧
    (∀ u ∈ B ×ˢ Metric.ball (0 : Fin 3 → ℂ) r, ∀ O ∈ 𝓝 u,
      chartMap X W '' O ∈ 𝓝 (chartMap X W u)) ∧
    F ≠ 0 ∧
    ∀ u ∈ B ×ˢ Metric.ball (0 : Fin 3 → ℂ) r, eval (chartMap X W u) F ≠ 0 →
      ∀ j, W j u.1 ∈ Gpt ED Δ (chartMap X W u)


end TG

end S45

namespace QD

variable {m₁ m₂ m₃ : ℕ}

/-- **named input (quarter)**: the chart of `ℓ` with `∂_c x ∈ G` at every active quarter orbit -/
def QuarterChartGInput : Prop :=
  ∀ {m₁ m₂ m₃ : ℕ} (QM : QuarterModel m₁ m₂ m₃) (S3 : S3Data QM.T) (ED : EigenData QM.T)
    (Δ : Finset (Fin ED.n)), IsQuarterActive QM S3 ED Δ → S45.TG.QChartGData QM S3 ED Δ

open S45.TG in
/-- **`QuarterTangentGraphInput`** from `QuarterChartGInput` (`tangentGraphInput_of` at the quarter) -/
theorem quarterTangentGraph_of (hChart : QuarterChartGInput) : QuarterTangentGraphInput := by
  intro m₁ m₂ m₃ QM S3 ED Δ hΔ D hD _hDp hDx htan
  by_contra hcon
  push Not at hcon
  obtain ⟨S, E, hDE, hSc, hGS, hbound⟩ :=
    S45.TG.tangent_bridge (S45.galClosed_active (quarterU_le_Hgen ED Δ) hΔ.2.2.2.1) hD hDx htan
  obtain ⟨p, B, r, X, W, F, hBo, hBne, hr, hXc, hWc, hXg, hopen, hF0, hFG⟩ := hChart QM S3 ED Δ hΔ
  refine S45.TG.chart_core S45.TG.zeroSetDense hD hDE hSc hGS hbound hBo hBne hr hXc hWc hopen hF0 hFG
    fun b hb => ?_
  obtain ⟨pt, hpt, hX⟩ := hXg b hb
  rw [hX, ← evalZX_eq]
  exact hcon pt hpt

end QD

end Circle
