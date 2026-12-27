import P.S45.RootChartExists
import P.S45.RootChartOne

/-!
# S45/RootChartGlue — the power cover with the root pinned by the distinguished chart

* `exists_root_atChart`: `PowerRootIn ED Δ s₀` (`powerRootIn_of`) and the chart hypotheses give a root
  `w ∈ 𝕂(ℓ)`, `w^{|Δ|} = z`, with `RootAtChart G AF w` and `ChartAtOne AF w`.
* `powerCoverNorm_of_chart`: `PowerCoverNorm AF` (through `powerCoverNorm_of`).
-/

open MvPolynomial

noncomputable section

namespace Circle

namespace S45

namespace Sep

variable {m₁ m₂ m₃ : ℕ}

local notation "𝕂" => Kbar m₁ m₂ m₃

/-- **the root of the power cover, pinned by the distinguished chart** -/
theorem exists_root_atChart (hU : UnitaryRankBound) (hstrip : StripTheorem)
    (MM : MatchedMinimum m₁ m₂ m₃) (S3d : S3Data MM.T) (G : FocalChart m₁ m₂ m₃)
    (hG : IsFocalChart MM.T S3d.Rsp G) (hsep : S3.G16.ChartSep G) (hR2 : twoR MM.T = twoK MM.T + 2)
    {ED : EigenData MM.T} {sℓ s₀ : Fin ED.n}
    (hGP : S3.GPt.GraphPt MM S3d ED sℓ) (hs₀ : s₀ ∈ S3.O15.orbitSet ED sℓ)
    (N : DistNormal ED s₀) {Dx : Idx m₁ m₂ m₃ → Derivation ℂ (Kbar m₁ m₂ m₃) (Kbar m₁ m₂ m₃)} (hDx : PdExt Dx)
    {Δ : Finset (Fin ED.n)} (horb : ED.IsOrbit ↑Δ) (hs₀Δ : s₀ ∈ Δ) (hC : DistConst ED Dx s₀)
    (AF : ActiveForm ED Δ Dx s₀) (hR : PowerRootIn ED Δ s₀) :
    ∃ w : 𝕂, w ∈ eigenField ED s₀ ∧ w ^ Δ.card = polyBar (X none) ∧ RootAtChart G AF w ∧ ChartAtOne AF w := by
  obtain ⟨w₀, hwE, hw⟩ := hR
  obtain ⟨j, hj⟩ := exists_rootAtChart hU hstrip MM S3d G hG hsep hR2 hGP hs₀ N hDx horb hs₀Δ hC AF hw
  obtain ⟨h1, h2⟩ := powerRoot_rot hwE hw j
  exact ⟨_, h1, h2, hj,
    chartAtOne_of_rootAtChart ⟨MM.minimal.1, MM.minimal.2.1, MM.minimal.2.2.1⟩ hj⟩

/-- **`PowerCoverNorm AF`** from `PowerRootIn` and the chart -/
theorem powerCoverNorm_of_chart (hU : UnitaryRankBound) (hstrip : StripTheorem)
    (MM : MatchedMinimum m₁ m₂ m₃) (S3d : S3Data MM.T) (G : FocalChart m₁ m₂ m₃)
    (hG : IsFocalChart MM.T S3d.Rsp G) (hsep : S3.G16.ChartSep G) (hR2 : twoR MM.T = twoK MM.T + 2)
    {ED : EigenData MM.T} {sℓ s₀ : Fin ED.n}
    (hGP : S3.GPt.GraphPt MM S3d ED sℓ) (hs₀ : s₀ ∈ S3.O15.orbitSet ED sℓ)
    (N : DistNormal ED s₀) {Dx : Idx m₁ m₂ m₃ → Derivation ℂ (Kbar m₁ m₂ m₃) (Kbar m₁ m₂ m₃)} (hDx : PdExt Dx)
    {Δ : Finset (Fin ED.n)} (horb : ED.IsOrbit ↑Δ) (hs₀Δ : s₀ ∈ Δ) (hC : DistConst ED Dx s₀)
    (AF : ActiveForm ED Δ Dx s₀) (hR : PowerRootIn ED Δ s₀) : PowerCoverNorm AF :=
  powerCoverNorm_of AF hR fun _ _ hw =>
    let ⟨j, hj⟩ := exists_rootAtChart hU hstrip MM S3d G hG hsep hR2 hGP hs₀ N hDx horb hs₀Δ hC AF hw
    ⟨j, chartAtOne_of_rootAtChart ⟨MM.minimal.1, MM.minimal.2.1, MM.minimal.2.2.1⟩ hj⟩

end Sep

end S45

end Circle
