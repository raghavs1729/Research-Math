import P.S45.Chart4One
import P.QD.QGOne
import P.QD.QGChart

/-!
# QD/QGOneBridge — the value at `z = 1` of `QuarterChartOneInput` from the split (chart + library)

the specialization argument (`P/S45/Chart4One.lean`, copied unchanged with `Chart4Spec`, `AlgBranch`,
`AlgBranchCore`, `DistBranch`) splits the chart-at-`t = 0` input of `DistOne` into the library statement
`ResidueBridge` (Puiseux at `z − 1` with branches) and the chart statement `ChartAtOne N` (along the chart of the
distinguished eigenform the branch of `S_{s₀}/U` tends to `1`); both are stated for any trio.

* `QuarterChartAtOneInput` — `QuarterChartOneInput` with the valuation condition replaced by `ChartAtOne N`
  (same `s₀`, `N`).
* `quarterChartOne_of_bridge : (∀ m, ResidueBridge m) → QuarterChartAtOneInput → QuarterChartOneInput`;
  with `quarterOne_of`: `QuarterOneInput` from `QuarterChartAtOneInput`, `PuiseuxAtOne`, `ResidueBridge`.
* `quarter_chart_at_zero` — `chart_at_zero` at the quarter (`ρ(0,v) = 1`, `ν(0,·)` = list sums), from
  `quarter_normalMaps_generic` (library fact `HolFDeriv` only).
-/

open MvPolynomial Filter Topology

noncomputable section

namespace Circle.QD

open S45

variable {m₁ m₂ m₃ : ℕ}

/-- **named input (quarter)**: the chart inputs (C), (L), (Sub) at `s₀ ∈ Δ` with normal data `N`, and the specialization argument's
chart statement at `t = 0`, `ChartAtOne N` -/
def QuarterChartAtOneInput : Prop :=
  ∀ {m₁ m₂ m₃ : ℕ} (QM : QuarterModel m₁ m₂ m₃) (S3 : S3Data QM.T) (ED : EigenData QM.T)
    (Δ : Finset (Fin ED.n)), IsQuarterActive QM S3 ED Δ →
    ∃ s₀ ∈ Δ, ∃ N : DistNormal ED s₀,
      (∀ (Dx : Idx m₁ m₂ m₃ → Derivation ℂ (Kbar m₁ m₂ m₃) (Kbar m₁ m₂ m₃)), PdExt Dx →
        DistConst ED Dx s₀ ∧ DistLog N Dx ∧ DistSub N Dx) ∧ ChartAtOne N

/-- the valuation of `DistOne.at_one` from `ResidueBridge` and `ChartAtOne` (`distOne_of_bridges`
without the derivations) -/
theorem at_one_of_bridge {T : Trio m₁ m₂ m₃} {ED : EigenData T} {s₀ : Fin ED.n} (N : DistNormal ED s₀)
    (hR : ResidueBridge m₁ m₂ m₃) (hC : ChartAtOne N) :
    ∃ v : Valuation (Kbar m₁ m₂ m₃) Γq, IsPadicExt (X none - 1) v ∧
      v (Sval (Kbar m₁ m₂ m₃) T N.ρ N.ν / uProd m₁ m₂ m₃ - 1) < 1 := by
  obtain ⟨k, f, hS, hB⟩ := hC
  set r : specAlg f := ⟨Sval (Kbar m₁ m₂ m₃) T N.ρ N.ν / uProd m₁ m₂ m₃, hS⟩ - 1
  obtain ⟨c, hc, hcR⟩ := hR f r
  obtain ⟨B, hBc, hlim⟩ := hB c hc
  have hr : Tendsto (fun s => B.hom s r) (𝓝[>] 0) (𝓝 0) := by
    have : Tendsto (fun s => B.hom s ⟨_, hS⟩ - 1) (𝓝[>] 0) (𝓝 (1 - 1)) := hlim.sub tendsto_const_nhds
    rw [sub_self] at this
    refine this.congr fun s => ?_
    simp only [r, map_sub, map_one]
  obtain ⟨v, hv, hvr⟩ := hcR B hBc hr
  exact ⟨v, hv, by simpa [r] using hvr⟩

/-- `QuarterChartOneInput` from the split -/
theorem quarterChartOne_of_bridge (hR : ∀ m₁ m₂ m₃ : ℕ, ResidueBridge m₁ m₂ m₃)
    (hC : QuarterChartAtOneInput) : QuarterChartOneInput := by
  intro m₁ m₂ m₃ QM S3 ED Δ hΔ
  obtain ⟨s₀, hs₀, N, hN, hA⟩ := hC QM S3 ED Δ hΔ
  exact ⟨s₀, hs₀, N, hN, at_one_of_bridge N (hR m₁ m₂ m₃) hA⟩

/-- **`QuarterOneInput`** from `QuarterChartAtOneInput` and the two library statements -/
theorem quarterOne_of_bridge (hC : QuarterChartAtOneInput) (hP : ∀ m₁ m₂ m₃ : ℕ, PuiseuxAtOne m₁ m₂ m₃)
    (hR : ∀ m₁ m₂ m₃ : ℕ, ResidueBridge m₁ m₂ m₃) : QuarterOneInput :=
  quarterOne_of (quarterChartOne_of_bridge hR hC) hP

/-- **`QuarterChartInput`** from `QuarterChartAtOneInput` -/
theorem quarterChart_of_bridge (hC : QuarterChartAtOneInput) : QuarterChartInput := by
  intro m₁ m₂ m₃ QM S3 ED Δ hΔ
  obtain ⟨s₀, hs₀, N, hN, -⟩ := hC QM S3 ED Δ hΔ
  exact ⟨s₀, hs₀, N, hN⟩

/-- **the chart values at `t = 0` at the quarter** (`chart_at_zero` with `MM.T ↦ QM.T`) -/
theorem quarter_chart_at_zero (hHol : S3.HolFDeriv) (QM : QuarterModel m₁ m₂ m₃)
    (Rsp : SeparatedResponse m₁ m₂ m₃) (G : FocalChart m₁ m₂ m₃) (hG : IsFocalChart QM.T Rsp G)
    (hsep : ∀ t v v' (l : Fin 3), v ∈ (zeroSum : Submodule ℂ (Idx m₁ m₂ m₃ → ℂ)) →
      v' ∈ (zeroSum : Submodule ℂ (Idx m₁ m₂ m₃ → ℂ)) →
      (∀ a, listOf a = l → v a = v' a) → G.p t v l = G.p t v' l) :
    (∀ v (z : Idx m₁ m₂ m₃ → ℂ) (i : Fin 3), G.nu 0 v z i = listSum i z) ∧
    ∃ c : MvPolynomial (Idx m₁ m₂ m₃) ℂ, c ≠ 0 ∧ ∀ x, MvPolynomial.eval x c ≠ 0 →
      ‖projE' x - G.v₀‖ < G.ρ → ∃ δ > 0, ∃ ρ : ℂ → (Idx m₁ m₂ m₃ → ℂ) → ℂ,
        DifferentiableOn ℂ (fun tv : ℂ × (Idx m₁ m₂ m₃ → ℂ) => ρ tv.1 tv.2)
          (Metric.ball 0 (G.sub (projE' x) δ).ε ×ˢ Metric.ball (G.sub (projE' x) δ).v₀ (G.sub (projE' x) δ).ρ) ∧
        ∀ v, ‖v - projE' x‖ < δ → ρ 0 v = 1 := by
  refine ⟨fun v z i => by simp [FocalChart.nu], ?_⟩
  obtain ⟨c, hc, H⟩ := quarter_normalMaps_generic hHol QM Rsp G hG hsep
  refine ⟨c, hc, fun x hx hxρ => ?_⟩
  obtain ⟨δ, hδ, -, ρ, hρd, hρ1, -⟩ := H x hx hxρ
  exact ⟨δ, hδ, ρ, hρd, fun v hv => hρ1 v hv⟩

end Circle.QD
