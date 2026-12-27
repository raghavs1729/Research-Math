import P.S3.Graph16FinalS
import P.S3.Chart0RightS
import P.S3.Chart3Hol

/-!
# S3/Graph16At — B3.16 at one chart, in the form used by the local chart (corrected), all chart inputs discharged

**Statement finding** on `Circle.S45.G16.GraphChartAtRS` (Pt3GraphR.lean:78; =
`GraphChartAt`, Pt2Graph.lean:55, + `RightInvAtS`), which copies the first, false `GraphChart` (Graph16Stmt.lean):
1. it asks `vc (baseQ vt) = projE' v` (and the radius condition on `projE' v`). For `q ∈ N`, `s ≠ 0`:
   `polarPt q = Z_t(y(t, vc q) + wc q)`; letting `q → baseQ vt` (`vc`, `wc` continuous, `t → 0`, `y(0, v) = v`)
   gives `vc (baseQ vt) = π v = wOf vt` (the `v`-part minus `u(v) e`), which differs from `projE' v` (the `v`-part
   minus the list means) unless `u(v) = 0`. Corrected: `wOf vt` in both places.
2. its kernel clause `ker L_t(y + w) = H₀ ⊕ ℂ w` is unconditional; proved here only on the dense open set
   `cZ(polarPt q) ≠ 0` (maximal rank of `ω`). The unconditional clause needs the claim of w2-a6.tex l.993 ("for small
   `s ≠ 0`, `x` has maximal rank"), not proved. Corrected: the kernel clause under `eval (polarPt q) cZ ≠ 0`.
3. `scl T t` is replaced by `Zt T t` (the same function).
`GraphChartAtRSC T G ED Δ` is the corrected statement. **`graphChartAtRSC_of`**: from `UnitaryRankBound` and
`CentralInput` (Lemma `w2-central`; from B3.5 (i),(ii) by `centralInput_of_normal`), for every `MM, S3, ED` with all
`d ≥ 1`, one `sℓ` with `GraphPolar` and `GraphChartAtRSC MM.T G ED (orbitSet ED sℓ)` for every separated focal chart.
`ChartNearZeroRS` (the spectral argument `chartNearZeroRS_of`) and `HolFDeriv` (the spectral argument `holFDeriv_proof`) are discharged.
-/

open MvPolynomial Matrix Circle Filter Topology

noncomputable section

namespace S3.G16

variable {m₁ m₂ m₃ : ℕ}

/-- **B3.16 at one chart, corrected** (see the Statement finding above) -/
def GraphChartAtRSC (T : Trio m₁ m₂ m₃) (G : FocalChart m₁ m₂ m₃) (ED : EigenData T) (Δ : Set (Fin ED.n)) : Prop :=
  ∃ cZ : MvPolynomial (ZX m₁ m₂ m₃) ℂ, cZ ≠ 0 ∧
  ∃ c : MvPolynomial (Idx m₁ m₂ m₃ ⊕ Fin 3) ℂ, c ≠ 0 ∧
    ∀ vt : Idx m₁ m₂ m₃ ⊕ Fin 3 → ℂ, MvPolynomial.eval vt c ≠ 0 → ‖wOf vt - G.v₀‖ < G.ρ →
      ∃ N ∈ 𝓝 (baseQ vt), ∃ vc wc : (SV m₁ m₂ m₃ → ℂ) → Idx m₁ m₂ m₃ → ℂ,
        DifferentiableOn ℂ vc N ∧ DifferentiableOn ℂ wc N ∧
        vc (baseQ vt) = wOf vt ∧ wc (baseQ vt) = 0 ∧ RightInvAtS N vc ∧
        ∀ q ∈ N, q none ≠ 0 →
          G.Pt (Complex.log (1 + q none)) (vc q) ∧
          wc q ∈ G.Kker T (Complex.log (1 + q none)) (vc q) ∧
          (∀ a, polarPt q (some a) =
            Zt T (Complex.log (1 + q none)) (G.y (Complex.log (1 + q none)) (vc q) + wc q) a) ∧
          (∀ i, G.nu (Complex.log (1 + q none)) (vc q) (wc q) i ≠ 0) ∧
          (MvPolynomial.eval (polarPt q) cZ ≠ 0 →
            (∀ h, T.Lt (Complex.log (1 + q none)) (G.y (Complex.log (1 + q none)) (vc q) + wc q) *ᵥ h = 0 ↔
              ∃ h₀ ∈ G.H0 T (Complex.log (1 + q none)) (vc q), ∃ c : ℂ, h = h₀ + c • wc q) ∧
            ∀ Lam, BranchVal ED (polarPt q) Lam →
              ∃ s₀ ∈ Δ, ∀ h₀ ∈ G.H0 T (Complex.log (1 + q none)) (vc q), ∀ c : ℂ,
                ∑ a, Lam s₀ a * Zt T (Complex.log (1 + q none)) (h₀ + c • wc q) a = c)

theorem chartNearZeroRS_g16 {T : Trio m₁ m₂ m₃} {Rsp : SeparatedResponse m₁ m₂ m₃} {G : FocalChart m₁ m₂ m₃}
    (h : S3.CZ.ChartNearZeroRS T Rsp G) : ChartNearZeroRS T Rsp G := h

/-- **B3.16, both forms, at every separated chart** (inputs: `UnitaryRankBound`, `CentralInput`) -/
theorem graphChartAtRSC_of (hU : UnitaryRankBound)
    (hCI : ∀ {m₁ m₂ m₃ : ℕ} (MM : MatchedMinimum m₁ m₂ m₃) (S3 : S3Data MM.T) (G : FocalChart m₁ m₂ m₃),
      IsFocalChart MM.T S3.Rsp G → ChartSep G → CentralInput G MM.T)
    (MM : MatchedMinimum m₁ m₂ m₃) (S3 : S3Data MM.T) (ED : EigenData MM.T) (hd : ∀ s, 1 ≤ ED.d s) :
    ∃ sℓ, O15.GraphPolar MM.T S3.Rsp ED sℓ ∧
      ∀ G, IsFocalChart MM.T S3.Rsp G → ChartSep G → GraphChartAtRSC MM.T G ED (O15.orbitSet ED sℓ) :=
  graphChartCRS_of hU _root_.S3.CZ.holFDeriv_proof MM S3 ED hd
    (fun G hG _ => chartNearZeroRS_g16 (_root_.S3.CZ.chartNearZeroRS_of (_root_.S3.nonempty3_of_MM MM) hG))
    (hCI MM S3)

/-- **`GraphInput2CRS` with the chart near `s = 0` and `HolFDeriv` discharged** -/
theorem graphInput2CRS_closed (hU : UnitaryRankBound)
    (hCI : ∀ {m₁ m₂ m₃ : ℕ} (MM : MatchedMinimum m₁ m₂ m₃) (S3 : S3Data MM.T) (G : FocalChart m₁ m₂ m₃),
      IsFocalChart MM.T S3.Rsp G → ChartSep G → CentralInput G MM.T) : GraphInput2CRS :=
  graphInput2CRS_proof hU _root_.S3.CZ.holFDeriv_proof
    (fun MM _ G hG _ => chartNearZeroRS_g16 (_root_.S3.CZ.chartNearZeroRS_of (_root_.S3.nonempty3_of_MM MM) hG)) hCI

end S3.G16
