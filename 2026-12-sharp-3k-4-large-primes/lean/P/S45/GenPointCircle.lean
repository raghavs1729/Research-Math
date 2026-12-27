import P.S45.GenPointFinal
import P.S45.RootChartGlue

/-!
# S45/GenPointCircle — B6 and the pinned root for `sepPre_at` (the skeleton)

* `graphPointAt_of_sepChart`: `∀ i, ∃ y, GraphPointAt S3 AF w i y` (the skeleton's `gap_B6`) for a separated focal
  chart `G` with the graph points of `S3.G` (`S3.CZ.exists_sepChart` gives one): `exists_graphPointAt` at
  the section 3 datum with its chart replaced by `G` (same `Rsp` and `f`, so `GraphPt` and `GraphPointAt` are unchanged).
* `rootAtChart_of`: the skeleton's `gap_root`, `exists_root_atChart` without its last clause.
-/

open MvPolynomial

noncomputable section

namespace Circle

namespace S45

open S3 Sep

variable {m₁ m₂ m₃ : ℕ}

local notation "𝕂" => Kbar m₁ m₂ m₃

/-- the section 3 datum with its chart replaced by a chart with the same graph points -/
def s3WithChart {T : Trio m₁ m₂ m₃} (S3d : S3Data T) (G : FocalChart m₁ m₂ m₃) (hG : IsFocalChart T S3d.Rsp G)
    (hgp : G.graphPoints T = S3d.G.graphPoints T) : S3Data T :=
  ⟨S3d.Rsp, S3d.hR, G, hG, S3d.f, fun l => by rw [hgp]; exact S3d.hf l⟩

/-- **B6 at the skeleton's separated chart** (`gap_B6`) -/
theorem graphPointAt_of_sepChart (hU : UnitaryRankBound) (hstrip : StripTheorem)
    (MM : MatchedMinimum m₁ m₂ m₃) (hb4 : bDs MM.T = bEs MM.T) (S3d : S3Data MM.T)
    {G : FocalChart m₁ m₂ m₃} (hG : IsFocalChart MM.T S3d.Rsp G) (hsep : S3.G16.ChartSep G)
    (hgp : G.graphPoints MM.T = S3d.G.graphPoints MM.T) (hR2 : twoR MM.T = twoK MM.T + 2)
    {ED : EigenData MM.T} {sℓ s₀ : Fin ED.n}
    (hGP : S3.GPt.GraphPt MM S3d ED sℓ) (hs₀ : s₀ ∈ S3.O15.orbitSet ED sℓ)
    (N : DistNormal ED s₀)
    {Dx : Idx m₁ m₂ m₃ → Derivation ℂ (Kbar m₁ m₂ m₃) (Kbar m₁ m₂ m₃)} (hDx : PdExt Dx)
    {Δ : Finset (Fin ED.n)} (horb : ED.IsOrbit ↑Δ) (hsΔ : s₀ ∈ Δ) (hC : DistConst ED Dx s₀)
    (AF : ActiveForm ED Δ Dx s₀) (hS : Sval 𝕂 MM.T AF.ρ AF.nv ≠ 0)
    (hlog : ∀ i a, listOf a = i →
      alphaLog 𝕂 MM.T AF.nv i a * Sval 𝕂 MM.T AF.ρ AF.nv = Dx a (Sval 𝕂 MM.T AF.ρ AF.nv))
    (hsub : Submersive AF) {w : 𝕂} (hw : w ^ Δ.card = polyBar (X none)) :
    ∀ i, ∃ y, Circle.S45.Sep.GraphPointAt S3d AF w i y := fun i =>
  exists_graphPointAt hU hstrip MM hb4 (s3WithChart S3d G hG hgp) hsep hR2 hGP hs₀ N hDx horb hsΔ hC AF hS hlog
    hsub i hw

/-- **the root pinned by the chart** (`gap_root`) -/
theorem rootAtChart_of (hU : UnitaryRankBound) (hstrip : StripTheorem)
    (MM : MatchedMinimum m₁ m₂ m₃) (S3d : S3Data MM.T) (G : FocalChart m₁ m₂ m₃)
    (hG : IsFocalChart MM.T S3d.Rsp G) (hsep : S3.G16.ChartSep G) (hR2 : twoR MM.T = twoK MM.T + 2)
    {ED : EigenData MM.T} {sℓ s₀ : Fin ED.n}
    (hGP : S3.GPt.GraphPt MM S3d ED sℓ) (hs₀ : s₀ ∈ S3.O15.orbitSet ED sℓ)
    (N : DistNormal ED s₀) {Dx : Idx m₁ m₂ m₃ → Derivation ℂ (Kbar m₁ m₂ m₃) (Kbar m₁ m₂ m₃)} (hDx : PdExt Dx)
    {Δ : Finset (Fin ED.n)} (horb : ED.IsOrbit ↑Δ) (hs₀Δ : s₀ ∈ Δ) (hC : DistConst ED Dx s₀)
    (AF : ActiveForm ED Δ Dx s₀) (hR : PowerRootIn ED Δ s₀) :
    ∃ w : 𝕂, w ∈ eigenField ED s₀ ∧ w ^ Δ.card = polyBar (X none) ∧ RootAtChart G AF w := by
  obtain ⟨w, h1, h2, h3, -⟩ := exists_root_atChart hU hstrip MM S3d G hG hsep hR2 hGP hs₀ N hDx horb hs₀Δ hC AF hR
  exact ⟨w, h1, h2, h3⟩

end S45

end Circle
