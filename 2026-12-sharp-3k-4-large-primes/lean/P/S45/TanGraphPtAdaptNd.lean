import P.S45.TanGraphPtAdapt
import P.S3.GraphPtUniqueNd
import P.S3.NondegOpen

/-!
# S45/TanGraphPtAdaptNd — `GraphEigenAll` from `GraphPtAt` and the uniqueness at nondegenerate chart points

**Statement finding.** `TG.GraphPtUnique` (TanGraphPtAdapt.lean) asks for the uniqueness at every chart point; the
proved form is `S3.GPt.GraphPtUniqueNd` (P/S3/GraphPtUniqueNd.lean): at the chart points with `S3.NondegPt`
(B3.5, `ρ ≠ 0`), which form an open set of chart parameters containing chart points (`S3.exists_open_nondeg`).
`GraphEigenAll` asks for some open set only, so the adapter below takes that set in place of `Set.univ`.
New hypothesis: claim (1), `twoR = twoK + 2` (in `graphPtUniqueNd_proof`).
-/

open MvPolynomial Matrix Filter Topology

noncomputable section

namespace Circle

namespace S45

namespace TG

variable {m₁ m₂ m₃ : ℕ}

/-- **the adapter, corrected form** -/
theorem graphEigenAll_of_nd {MM : MatchedMinimum m₁ m₂ m₃} {S3 : S3Data MM.T} {ED : EigenData MM.T}
    {Δ : Finset (Fin ED.n)} (hP : GraphPtAt MM S3 ED ↑Δ) (hU : _root_.S3.GPt.GraphPtUniqueNd MM S3 ED)
    (hsep : ChartSepC S3.G) (hR : MaxRankGen MM S3) (hΔd : ∀ s ∈ Δ, 1 ≤ ED.d s) :
    GraphEigenAll MM S3 ED Δ := by
  classical
  obtain ⟨cZ, hcZ, HP⟩ := hP S3.G S3.hG hsep
  obtain ⟨cU, hcU, HU⟩ := hU S3.G S3.hG hsep
  obtain ⟨cR, hcR, HR⟩ := hR
  obtain ⟨O, hO, hOpt, hOnd⟩ := _root_.S3.exists_open_nondeg (T := MM.T) (_root_.S3.nonempty3_of_MM MM) S3.hG
  refine ⟨O, hO, hOpt, 1, one_pos, cZ * cU * cR, mul_ne_zero (mul_ne_zero hcZ hcU) hcR, ?_⟩
  intro t v hOtv hPt w hw _ hν hc Lam hL
  rw [map_mul, map_mul] at hc
  have hcZ' := left_ne_zero_of_mul (left_ne_zero_of_mul hc)
  have hcU' := right_ne_zero_of_mul (left_ne_zero_of_mul hc)
  have hcR' := right_ne_zero_of_mul hc
  have hmax := HR t v w hPt hw hν hcR'
  obtain ⟨s₀, hs₀, hval⟩ := HP t v w hPt hw hν hmax hcZ' Lam hL
  have h0 : (0 : Idx m₁ m₂ m₃ → ℂ) ∈ S3.G.H0 MM.T t v := by
    refine ⟨?_, ?_⟩
    · show MM.T.Lt t (S3.G.y t v) *ᵥ 0 = 0
      exact mulVec_zero _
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
  exact HU t v w hPt (hOnd t v hOtv hPt) hw hνne hcU' Lam hL s s₀ hs (hΔd s₀ hs₀) hsy hy

/-- the adapter with the uniqueness proved: no uniqueness hypothesis, claim (1) instead -/
theorem graphEigenAll_of_c1 {MM : MatchedMinimum m₁ m₂ m₃} {S3 : S3Data MM.T} {ED : EigenData MM.T}
    {Δ : Finset (Fin ED.n)} (hP : GraphPtAt MM S3 ED ↑Δ) (hc1 : twoR MM.T = twoK MM.T + 2)
    (hsep : ChartSepC S3.G) (hR : MaxRankGen MM S3) (hΔd : ∀ s ∈ Δ, 1 ≤ ED.d s) :
    GraphEigenAll MM S3 ED Δ :=
  graphEigenAll_of_nd hP (_root_.S3.GPt.graphPtUniqueNd_proof MM S3 ED hc1) hsep hR hΔd

/-- the input `GraphEigenInputD`, corrected form: claim (1) (`hc1`) in place of `TG.GraphPtUnique` -/
theorem graphEigenInputD_of_c1
    (hP : ∀ {m₁ m₂ m₃ : ℕ} (MM : MatchedMinimum m₁ m₂ m₃) (S3 : S3Data MM.T) (ED : EigenData MM.T)
      (Δ : Finset (Fin ED.n)), (∀ s, 1 ≤ ED.d s) → IsPositiveActive MM S3 ED Δ → GraphPtAt MM S3 ED ↑Δ)
    (hc1 : ∀ {m₁ m₂ m₃ : ℕ} (MM : MatchedMinimum m₁ m₂ m₃), twoR MM.T = twoK MM.T + 2)
    (hsep : ∀ {m₁ m₂ m₃ : ℕ} (MM : MatchedMinimum m₁ m₂ m₃) (S3 : S3Data MM.T), ChartSepC S3.G)
    (hR : ∀ {m₁ m₂ m₃ : ℕ} (MM : MatchedMinimum m₁ m₂ m₃) (S3 : S3Data MM.T), MaxRankGen MM S3) :
    GraphEigenInputD := by
  intro _ _ m₁ m₂ m₃ MM S3 ED Δ _ hd hΔ
  exact graphEigenAll_of_c1 (hP MM S3 ED Δ hd hΔ) (hc1 MM) (hsep MM S3) (hR MM S3) fun s _ => hd s

/-- **the consumers' `TangentGraphInput`**, corrected form: claim (1) in place of `TG.GraphPtUnique` -/
theorem tangentGraphInput_all_pt_c1 (hUR : UnitaryRankBound) (hstrip : StripTheorem) (hB : ChartBaseInput)
    (hP : ∀ {m₁ m₂ m₃ : ℕ} (MM : MatchedMinimum m₁ m₂ m₃) (S3 : S3Data MM.T) (ED : EigenData MM.T)
      (Δ : Finset (Fin ED.n)), (∀ s, 1 ≤ ED.d s) → IsPositiveActive MM S3 ED Δ → GraphPtAt MM S3 ED ↑Δ)
    (hc1 : ∀ {m₁ m₂ m₃ : ℕ} (MM : MatchedMinimum m₁ m₂ m₃), twoR MM.T = twoK MM.T + 2)
    (hsep : ∀ {m₁ m₂ m₃ : ℕ} (MM : MatchedMinimum m₁ m₂ m₃) (S3 : S3Data MM.T), ChartSepC S3.G)
    (hR : ∀ {m₁ m₂ m₃ : ℕ} (MM : MatchedMinimum m₁ m₂ m₃) (S3 : S3Data MM.T), MaxRankGen MM S3)
    (hb4 : ∀ {m₁ m₂ m₃ : ℕ} (MM : MatchedMinimum m₁ m₂ m₃), bDs MM.T = bEs MM.T) :
    ∀ {m₁ m₂ m₃ : ℕ} (MM : MatchedMinimum m₁ m₂ m₃) (S3 : S3Data MM.T) (ED : EigenData MM.T)
      (Δ : Finset (Fin ED.n)), IsPositiveActive MM S3 ED Δ → TangentGraphInput MM S3 ED Δ :=
  tangentGraphInput_all_D hUR hstrip hB (graphEigenInputD_of_c1 hP hc1 hsep hR) hb4

end TG

end S45

end Circle
