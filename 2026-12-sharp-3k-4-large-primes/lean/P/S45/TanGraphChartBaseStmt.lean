import P.S45.TanGraphPtAdapt

/-!
# S45/TanGraphChartBaseStmt — `ChartBase` (the local biholomorphism), frozen sub-statements

`ChartBase MM S3` (TanGraphChartStmt.lean) is to be proved (TanGraphChartBase.lean) from:

* `ChartLifts MM S3` (**sub-statement 1**, holomorphic lifts): near some chart point there are holomorphic
  `h_j(t, v) ∈ K_{y(t,v)}` with `ν_{t,v}(h_j) = e_j`. Proof plan: Cramer kernel vectors of `L_t(y(t, v))` on a
  minor of size `twoK` nonzero at the point (constant rank `twoK` on chart points, `IsFocalChart`), holomorphic in
  `(t, v)`; `ν` maps `K` onto `ℂ³` at the point (B3.5 (i), `normalMaps`); invert the `3 × 3` matrix of `ν`-values,
  which is holomorphic (`dG` is the derivative of the holomorphic `p`). Paper: w2-a7.tex l.398–399 (lifts
  `h_i ∈ K_y`), w2-a6.tex `lem:w2-normal`.
* `NuTangent MM S3` (**sub-statement 2**, `ν` kills the tangent of the graph): at chart points,
  `ν(∂_v y(t, v) u) = 0` for `u ∈ E`. Proof: `listSum_i (∂_v y u) = t ∂p_i u`,
  `projL_i (∂_v y u) = u|_i`, `dG_i = −∂p_i`, and `∂p_i u = ∂p_i u|_i` by the product structure (`ChartSepC`).
  Paper: w2-a6.tex `lem:w2-normal` (`T = ker ν`).
* the assembly (**sub-statement 3**, `chartBase_of`): parameters `b = (t, u) ∈ ℂ × ℂ^{|D|−3}`,
  `v = v₁ + Σ u_k e_k` (a basis of `E`), `Ψ(b, c) = (e^t, e^{tb}(y + Σ c_j h_j))`; the derivative at `(b₁, 0)` is
  injective (`z`-row `e^t`; `ν` and `NuTangent` separate the `c`-directions; `∂_v y` is injective on `E` for
  `t ≠ 0`) and square, so the inverse function theorem (`HasStrictFDerivAt.toOpenPartialHomeomorph`) gives
  openness on `B × ball(0, r)`. Paper: w2-a7.tex l.204–205 ("`Ψ : (z, y, a) ↦ (z, y + w)` is a local coordinate
  change near `a = 0`").
-/

open MvPolynomial Matrix Filter Topology

noncomputable section

namespace Circle

namespace S45

namespace TG

variable {m₁ m₂ m₃ : ℕ}

/-- **sub-statement 1**: holomorphic lifts of the unit vectors under `ν` near some chart point (the chart is needed
only somewhere: the eigenform input `graphEigenAll_of` holds on all of `(t, v)`; at a generic point near `t = 0`
section 3 gives `ν` onto `K`: `S3.local_nondeg`, `S3.normalMaps_sub`) -/
def ChartLifts (MM : MatchedMinimum m₁ m₂ m₃) (S3 : S3Data MM.T) : Prop :=
  ∃ t₁ v₁, S3.G.Pt t₁ v₁ ∧
    ∃ N : Set (ℂ × (Idx m₁ m₂ m₃ → ℂ)), IsOpen N ∧ (t₁, v₁) ∈ N ∧
    ∃ h : Fin 3 → ℂ × (Idx m₁ m₂ m₃ → ℂ) → Idx m₁ m₂ m₃ → ℂ, (∀ j, DifferentiableOn ℂ (h j) N) ∧
      ∀ tv ∈ N, S3.G.Pt tv.1 tv.2 → ∀ j,
        h j tv ∈ S3.G.Kker MM.T tv.1 tv.2 ∧ S3.G.nu tv.1 tv.2 (h j tv) = Pi.single j 1

/-- `ChartLifts` with the neighbourhood inside a given set `O` -/
def ChartLiftsIn (MM : MatchedMinimum m₁ m₂ m₃) (S3 : S3Data MM.T) (O : Set (ℂ × (Idx m₁ m₂ m₃ → ℂ))) : Prop :=
  ∃ t₁ v₁, S3.G.Pt t₁ v₁ ∧
    ∃ N : Set (ℂ × (Idx m₁ m₂ m₃ → ℂ)), IsOpen N ∧ (t₁, v₁) ∈ N ∧ N ⊆ O ∧
    ∃ h : Fin 3 → ℂ × (Idx m₁ m₂ m₃ → ℂ) → Idx m₁ m₂ m₃ → ℂ, (∀ j, DifferentiableOn ℂ (h j) N) ∧
      ∀ tv ∈ N, S3.G.Pt tv.1 tv.2 → ∀ j,
        h j tv ∈ S3.G.Kker MM.T tv.1 tv.2 ∧ S3.G.nu tv.1 tv.2 (h j tv) = Pi.single j 1

theorem chartLiftsIn_univ {MM : MatchedMinimum m₁ m₂ m₃} {S3 : S3Data MM.T} :
    ChartLiftsIn MM S3 Set.univ ↔ ChartLifts MM S3 := by
  constructor
  · rintro ⟨t₁, v₁, hpt, N, hN, hmem, -, h, hd, hK⟩
    exact ⟨t₁, v₁, hpt, N, hN, hmem, h, hd, hK⟩
  · rintro ⟨t₁, v₁, hpt, N, hN, hmem, h, hd, hK⟩
    exact ⟨t₁, v₁, hpt, N, hN, hmem, Set.subset_univ _, h, hd, hK⟩

/-- **sub-statement 2**: `ν` kills the derivative of `v ↦ y(t, v)` along `E` at chart points -/
def NuTangent (MM : MatchedMinimum m₁ m₂ m₃) (S3 : S3Data MM.T) : Prop :=
  ∀ t v, S3.G.Pt t v → ∀ u ∈ (zeroSum : Submodule ℂ (Idx m₁ m₂ m₃ → ℂ)),
    S3.G.nu t v (fderiv ℂ (fun v' => S3.G.y t v') v u) = 0

end TG

end S45

end Circle
