import P.S45.TangentAssembly

/-!
# S45/TanGraphStmt — `TangentGraphInput` (B4.7 (a)): the named inputs of its proof

Source: w2-a7.tex (paper `campaigns/dense-core/wall/paper-large/parts/`),
Lemma `lem:w2-tangdiv` (a) and its proof, l.533–546.

The source's proof works on the chart `x = y + Σ_j c_j h_j` of the distinguished eigenform `ℓ` (graph point `y`,
`h_j ∈ K_y` lifting the unit vectors under `ν`): `∂_{c_j} x = h_j ∈ K_y ⊆ G`; tangency makes `∂_{c_j}Π / Π`
holomorphic at generic points of the components of `{Π = 0}`; Hartogs extends it; uniqueness for a first-order
equation along the lines in `c` concludes. The Lean proof (`TanGraphMain.lean`) follows the same chart but
replaces Hartogs by a density statement, using that the chart is affine in `c` (so `Π` along a `c`-line is a
polynomial in one variable).

Definitions:
* `Gpt ED Δ x` — **`G` at a point `x` of `(z, x)`-space**: the values at `x` of the rational sections of
  `G = Gsp ED Δ` (vectors with entries in `ℂ(z,x)`, regular at `x`). At points where `G` is a vector bundle
  (off a proper algebraic subset) this is the fibre of `G`.
* `chartMap X W (b, c) = X b + Σ_j c_j W_j b` — the chart, in full coordinates.

Named inputs:
* `ChartGData` / `ChartGInput` (section 3 with B3.16 and the specialization of the algebraic eigenforms to
  points): a chart family through points of the focal graph, open (a local coordinate change), whose
  `c`-directions are values of rational sections of `G` off a proper algebraic subset. Paper: w2-a7.tex l.535–537
  ("On the chart `x = y + Σ c_j h_j` (graph variables and `c` as holomorphic coordinates, `z` allowed to vary),
  `∂_{c_j}x = h_j ∈ K_y ⊆ G`"); w2-a6.tex `prop:w2-planes` (proof: `Ψ : (z, y, a) ↦ (z, y + w)` is a local
  coordinate change near `a = 0`, in the paragraph "The choice of t, y and a" of `prop:w2-tri`, w2-a7.tex
  l.198–206); w2-a7.tex `lem:w2-leaves` (`K_ℓ = K_y`, `G = K_y + Σ_{λ≠ℓ} R_λ`); `ℓ ∈ Δ` (`prop:w2-orbit`, B3.16).
* `ZeroSetDense` (library fact, algebraic geometry): for relatively prime `F, E ∈ ℂ[X_σ]`, the points of
  `{F = 0}` where `E ≠ 0` are dense in `{F = 0}` (equivalently `{F = E = 0}`, of codimension two, has empty
  interior in the hypersurface `{F = 0}`). Not in mathlib (no dimension theory of zero sets). Reference:
  Shafarevich, *Basic Algebraic Geometry 1*, Ch. I §6.2, Thm 1.21 and Cor. 1.5 (dimension of a hypersurface
  section), with Ch. II §2.1 (a point of an `n`-dimensional variety has `n`-dimensional neighbourhoods in the
  classical topology; Mumford, *Algebraic Geometry I*, Cor. (1.24)).

Hypotheses `UnitaryRankBound`, `StripTheorem`, claim (4) (`bDs = bEs`) are carried in `ChartGInput`, as in the
section 3 chart theorems (`S3.charts_proof`, `S3.tangencyB39_proof`, `S3.hessianIdentities_generic`).
-/

open MvPolynomial Filter Topology

noncomputable section

namespace Circle

namespace S45

namespace TG

variable {m₁ m₂ m₃ : ℕ}

/-- a point `(z, x)` as a function on the variables `ZX` -/
def ptZX (pt : ℂ × (Idx m₁ m₂ m₃ → ℂ)) : ZX m₁ m₂ m₃ → ℂ := fun o => Option.elim o pt.1 pt.2

/-- a vector of `D` as a vector of `(z, x)`-space with zero `z`-component -/
def vecZX (w : Idx m₁ m₂ m₃ → ℂ) : ZX m₁ m₂ m₃ → ℂ := fun o => Option.elim o 0 w

theorem evalZX_eq (pt : ℂ × (Idx m₁ m₂ m₃ → ℂ)) (f : MvPolynomial (ZX m₁ m₂ m₃) ℂ) :
    evalZX pt f = eval (ptZX pt) f := rfl

/-- **`G` at a point**: values at `x` of rational sections of `G` regular at `x` -/
def Gpt {T : Trio m₁ m₂ m₃} (ED : EigenData T) (Δ : Finset (Fin ED.n)) (x : ZX m₁ m₂ m₃ → ℂ) :
    Set (Idx m₁ m₂ m₃ → ℂ) :=
  {w | ∃ (p : Idx m₁ m₂ m₃ → MvPolynomial (ZX m₁ m₂ m₃) ℂ) (q : MvPolynomial (ZX m₁ m₂ m₃) ℂ),
    eval x q ≠ 0 ∧
    toBar (fun a => algebraMap _ (Kzx m₁ m₂ m₃) (p a) / algebraMap _ (Kzx m₁ m₂ m₃) q) ∈ Gsp ED Δ ∧
    w = fun a => eval x (p a) / eval x q}

/-- the chart `Ψ(b, c) = X b + Σ_j c_j W_j b` (full coordinates; `W_j b` has zero `z`-component) -/
def chartMap {β : Type*} (X : β → ZX m₁ m₂ m₃ → ℂ) (W : Fin 3 → β → Idx m₁ m₂ m₃ → ℂ)
    (u : β × (Fin 3 → ℂ)) : ZX m₁ m₂ m₃ → ℂ :=
  X u.1 + ∑ j, u.2 j • vecZX (W j u.1)

/-- **the chart of `ℓ` through the focal graph, with `∂_{c_j}x ∈ G`** (see the module docstring): parameters
`b ∈ B ⊆ ℂ^p` open, nonempty (graph variables), `c ∈ ball(0, r) ⊆ ℂ³`; `X b` is a point of the graph of
`S3.G`; the chart is open (a local coordinate change); off the zero set of a nonzero polynomial `F`, each
`W_j b = ∂_{c_j}Ψ` is the value at `Ψ(b, c)` of a rational section of `G`. -/
def ChartGData (MM : MatchedMinimum m₁ m₂ m₃) (S3 : S3Data MM.T) (ED : EigenData MM.T)
    (Δ : Finset (Fin ED.n)) : Prop :=
  ∃ (p : ℕ) (B : Set (Fin p → ℂ)) (r : ℝ) (X : (Fin p → ℂ) → ZX m₁ m₂ m₃ → ℂ)
    (W : Fin 3 → (Fin p → ℂ) → Idx m₁ m₂ m₃ → ℂ) (F : MvPolynomial (ZX m₁ m₂ m₃) ℂ),
    IsOpen B ∧ B.Nonempty ∧ 0 < r ∧ ContinuousOn X B ∧ (∀ j, ContinuousOn (W j) B) ∧
    (∀ b ∈ B, ∃ pt ∈ S3.G.graphPoints MM.T, X b = ptZX pt) ∧
    (∀ u ∈ B ×ˢ Metric.ball (0 : Fin 3 → ℂ) r, ∀ O ∈ 𝓝 u,
      chartMap X W '' O ∈ 𝓝 (chartMap X W u)) ∧
    F ≠ 0 ∧
    ∀ u ∈ B ×ˢ Metric.ball (0 : Fin 3 → ℂ) r, eval (chartMap X W u) F ≠ 0 →
      ∀ j, W j u.1 ∈ Gpt ED Δ (chartMap X W u)

/-- **named input (section 3, B3.16, specialization)**: the chart of `ℓ` exists for every section 3 datum and
positive active orbit -/
def ChartGInput : Prop :=
  UnitaryRankBound → StripTheorem →
    ∀ {m₁ m₂ m₃ : ℕ} (MM : MatchedMinimum m₁ m₂ m₃) (S3 : S3Data MM.T) (ED : EigenData MM.T)
      (Δ : Finset (Fin ED.n)), bDs MM.T = bEs MM.T → IsPositiveActive MM S3 ED Δ →
      ChartGData MM S3 ED Δ

/-- **named input (library, algebraic geometry)**: for relatively prime `F, E`, the points of `{F = 0}` with
`E ≠ 0` are dense in `{F = 0}` -/
def ZeroSetDense : Prop :=
  ∀ (σ : Type) [Fintype σ] (F E : MvPolynomial σ ℂ), IsRelPrime F E →
    ∀ x : σ → ℂ, eval x F = 0 → ∀ ε > 0, ∃ y, dist y x < ε ∧ eval y F = 0 ∧ eval y E ≠ 0

end TG

end S45

end Circle
