import P.S45.TanGraphChartBase
import P.S45.TanGraphLifts
import P.S45.TanGraphLiftsNd
import P.S45.TanGraphMaxRank

/-!
# S45/TanGraphDone — the field `tangentGraph` (Theorem A): the final statement

**The final statement is `tangentGraphInput_field`** (end of the file): the consumers' `TangentGraphInput` from the
eigenform clause of B3.16 at points (`GraphPtAt`), claim (1) (`twoR = twoK + 2`) and `ChartSepC`. Everything is done
on one open set `O` of nondegenerate chart points (`chartLifts_nd`, TanGraphLiftsNd.lean): the chart
(`chartBaseAt_in`), the uniqueness clause (`S3.GPt.graphPtUniqueNd_proof`, P/S3/GraphPtUniqueNd.lean) and the kernel
at `x` (`maxRankGenNd_proof`, TanGraphMaxRank.lean).

Superseded, kept for reference: `tangentGraphInput_all_done` (hypotheses `GraphPtUnique`, `MaxRankGen` at ALL chart
points: these are not what the source proves, see the statement findings in TanGraphPtAdaptNd.lean and
TanGraphMaxRank.lean) and `chartBaseAt_univ_done`.
-/

open MvPolynomial Matrix Filter Topology

noncomputable section

namespace Circle

namespace S45

namespace TG

variable {m₁ m₂ m₃ : ℕ}

/-- **the consumers' `TangentGraphInput` (every eigen-data)** -/
theorem tangentGraphInput_all_done
    (hP : ∀ {m₁ m₂ m₃ : ℕ} (MM : MatchedMinimum m₁ m₂ m₃) (S3 : S3Data MM.T) (ED : EigenData MM.T)
      (Δ : Finset (Fin ED.n)), (∀ s, 1 ≤ ED.d s) → IsPositiveActive MM S3 ED Δ → GraphPtAt MM S3 ED ↑Δ)
    (hU : ∀ {m₁ m₂ m₃ : ℕ} (MM : MatchedMinimum m₁ m₂ m₃) (S3 : S3Data MM.T) (ED : EigenData MM.T),
      (∀ s, 1 ≤ ED.d s) → GraphPtUnique MM S3 ED)
    (hsep : ∀ {m₁ m₂ m₃ : ℕ} (MM : MatchedMinimum m₁ m₂ m₃) (S3 : S3Data MM.T), ChartSepC S3.G)
    (hR : ∀ {m₁ m₂ m₃ : ℕ} (MM : MatchedMinimum m₁ m₂ m₃) (S3 : S3Data MM.T), MaxRankGen MM S3) :
    ∀ {m₁ m₂ m₃ : ℕ} (MM : MatchedMinimum m₁ m₂ m₃) (S3 : S3Data MM.T) (ED : EigenData MM.T)
      (Δ : Finset (Fin ED.n)), IsPositiveActive MM S3 ED Δ → TangentGraphInput MM S3 ED Δ :=
  tangentGraphInput_all_lifts (fun n f U hU hf => AlgBranch.holFDeriv n f U hU hf) hP hU hsep hR
    (fun MM S3 => chartLifts_of MM S3 (hsep MM S3))

/-- **`ChartBase` at all of `(t, v)`, with no input** -/
theorem chartBaseAt_univ_done {m₁ m₂ m₃ : ℕ} (MM : MatchedMinimum m₁ m₂ m₃) (S3 : S3Data MM.T)
    (hsep : ChartSepC S3.G) : ChartBaseAt MM S3 Set.univ :=
  chartBaseAt_univ (fun n f U hU hf => AlgBranch.holFDeriv n f U hU hf) hsep (chartLifts_of MM S3 hsep)

/-! ## the final form of the field -/

/-- **the adapter on a set of nondegenerate chart points**: `GraphEigenAllAt` on `O` from `GraphPtAt`, the
uniqueness at nondegenerate chart points and the kernel at nondegenerate chart points -/
theorem graphEigenAllAt_nd {MM : MatchedMinimum m₁ m₂ m₃} {S3 : S3Data MM.T} {ED : EigenData MM.T}
    {Δ : Finset (Fin ED.n)} {O : Set (ℂ × (Idx m₁ m₂ m₃ → ℂ))}
    (hOnd : ∀ t v, (t, v) ∈ O → S3.G.Pt t v → _root_.S3.NondegPt MM.T S3.G t v)
    (hP : GraphPtAt MM S3 ED ↑Δ) (hU : _root_.S3.GPt.GraphPtUniqueNd MM S3 ED)
    (hsep : ChartSepC S3.G) (hR : MaxRankGenNd MM S3) (hΔd : ∀ s ∈ Δ, 1 ≤ ED.d s) :
    GraphEigenAllAt MM S3 ED Δ O := by
  classical
  obtain ⟨cZ, hcZ, HP⟩ := hP S3.G S3.hG hsep
  obtain ⟨cU, hcU, HU⟩ := hU S3.G S3.hG hsep
  obtain ⟨cR, hcR, HR⟩ := hR
  refine ⟨1, one_pos, cZ * cU * cR, mul_ne_zero (mul_ne_zero hcZ hcU) hcR, ?_⟩
  intro t v hOtv hPt w hw _ hν hc Lam hL
  rw [map_mul, map_mul] at hc
  have hcZ' := left_ne_zero_of_mul (left_ne_zero_of_mul hc)
  have hcU' := right_ne_zero_of_mul (left_ne_zero_of_mul hc)
  have hcR' := right_ne_zero_of_mul hc
  have hnd := hOnd t v hOtv hPt
  have hmax := HR t v w hPt hnd hw hν hcR'
  obtain ⟨s₀, hs₀, hval⟩ := HP t v w hPt hw hν hmax hcZ' Lam hL
  have h0 : (0 : Idx m₁ m₂ m₃ → ℂ) ∈ S3.G.H0 MM.T t v := by
    refine ⟨?_, ?_⟩
    · show MM.T.Lt t (S3.G.y t v) *ᵥ 0 = 0
      exact Matrix.mulVec_zero _
    · show S3.G.nu t v 0 = 0
      have := nu_smul S3.G t v 0 0
      simpa using this
  have hw1 := hval 0 h0 1
  rw [zero_add, one_smul] at hw1
  have hx1 := branchVal_at_x ED hL s₀
  have hy : ∑ a, Lam s₀ a * zt MM.T t (S3.G.y t v) a = 0 := by
    have e : ∀ a, (ptZX (Complex.exp t, zt MM.T t (S3.G.y t v + w))) (some a) =
        zt MM.T t (S3.G.y t v) a + zt MM.T t w a := fun a => by
      show zt MM.T t (S3.G.y t v + w) a = _
      rw [zt_add]; rfl
    simp only [e, mul_add, Finset.sum_add_distrib] at hx1
    linear_combination hx1 - hw1
  have hνne : S3.G.nu t v w ≠ 0 := fun h => hν 0 (by rw [h]; rfl)
  refine ⟨s₀, hs₀, hy, fun s hs hsy => ?_⟩
  exact HU t v w hPt hnd hw hνne hcU' Lam hL s s₀ hs (hΔd s₀ hs₀) hsy hy

/-- the field at one eigen-data with all `d ≥ 1` and one positive active `Δ` -/
theorem tangentGraph_of_graphPtAt {MM : MatchedMinimum m₁ m₂ m₃} {S3 : S3Data MM.T} {ED : EigenData MM.T}
    {Δ : Finset (Fin ED.n)} (hd : ∀ s, 1 ≤ ED.d s) (hΔ : IsPositiveActive MM S3 ED Δ)
    (hP : GraphPtAt MM S3 ED ↑Δ) (hc1 : twoR MM.T = twoK MM.T + 2) (hsep : ChartSepC S3.G) :
    TangentGraphInput MM S3 ED Δ := by
  obtain ⟨O, -, hOnd, hL⟩ := chartLifts_nd MM S3
  exact tangentGraph_of_data (chartGData_at
    (graphEigenAllAt_nd hOnd hP (_root_.S3.GPt.graphPtUniqueNd_proof MM S3 ED hc1)
      hsep (maxRankGenNd_proof MM S3 hc1 hsep) fun s _ => hd s)
    (chartBaseAt_in (fun n f U hU hf => AlgBranch.holFDeriv n f U hU hf) hsep hL) hΔ) hΔ

/-- **Theorem A, field `tangentGraph`: the final statement.** The consumers' `TangentGraphInput` (every eigen-data,
every positive active `Δ`) from: the eigenform clause of B3.16 at points (`GraphPtAt`, for eigen-data with all
`d ≥ 1`), claim (1) (`twoR = twoK + 2`) and the product structure of the chart (`ChartSepC`). The chart
(`ChartBaseAt`), the uniqueness clause (`S3.GPt.graphPtUniqueNd_proof`) and the kernel at `x`
(`maxRankGenNd_proof`) are proved, on one open set of nondegenerate chart points (`chartLifts_nd`). -/
theorem tangentGraphInput_field
    (hP : ∀ {m₁ m₂ m₃ : ℕ} (MM : MatchedMinimum m₁ m₂ m₃) (S3 : S3Data MM.T) (ED : EigenData MM.T)
      (Δ : Finset (Fin ED.n)), (∀ s, 1 ≤ ED.d s) → IsPositiveActive MM S3 ED Δ → GraphPtAt MM S3 ED ↑Δ)
    (hc1 : ∀ {m₁ m₂ m₃ : ℕ} (MM : MatchedMinimum m₁ m₂ m₃), twoR MM.T = twoK MM.T + 2)
    (hsep : ∀ {m₁ m₂ m₃ : ℕ} (MM : MatchedMinimum m₁ m₂ m₃) (S3 : S3Data MM.T), ChartSepC S3.G) :
    ∀ {m₁ m₂ m₃ : ℕ} (MM : MatchedMinimum m₁ m₂ m₃) (S3 : S3Data MM.T) (ED : EigenData MM.T)
      (Δ : Finset (Fin ED.n)), IsPositiveActive MM S3 ED Δ → TangentGraphInput MM S3 ED Δ := by
  intro m₁ m₂ m₃ MM S3 ED Δ hΔ
  exact tangentGraph_of_pos (fun ED' Δ' hd hΔ' =>
    tangentGraph_of_graphPtAt hd hΔ' (hP MM S3 ED' Δ' hd hΔ') (hc1 MM) (hsep MM S3)) ED Δ hΔ

end TG

end S45

end Circle
