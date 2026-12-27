import P.S45.SepHFactor
import P.S45.ChartOneDefs

/-!
# S45/RootChartDefs — the root of the power cover as data, pinned by the distinguished chart (FROZEN)

Source: w2-a7.tex `prop:w2-cover` l.645–647 ("`C ≅ ℙ¹_w` with `z = w^d`, and the distinguished sheet (`ℓ`) lies over
`w = 1`"), with "Vanishing at one" l.623–625 (`S_ℓ(1,x) = ∏ u_i(x_i)` on the distinguished chart) and l.798–799.

Statement finding : a pole at `P_*` (`IsPinnedRoot`) pins nothing, because
`OnePoleAt` is invariant under `w ↦ ζ w`. What pins the root is the distinguished chart. Here this is written with
the objects (`P/S45/ChartOneDefs.lean`):

* `RootAtChart G AF w` — **the root `w` is at `1` on the distinguished chart**: there are a finite family `f`
  (with `w`, `S_*/U` and a family `b ⊆ K_{s₀}` in `specAlg f`) and, for every nonzero polynomial `c`, a chart curve
  `s ↦ (e^s, e^{sb}(y(s,v) + k(s)))` (`chartCurve`) with end point `x₀ = v + k(0)`, `c(x₀) ≠ 0`, carrying branch
  homomorphisms of `specAlg f` (`CurveHom`) that are **identified with the chart** (the values of `b` span a space
  containing `e^{sb} K(s,v)`: the branch of `ℓ = λ_{s₀}` is the chart eigenform; this is the conclusion of
  `ChartCurveBranch`), and along which **`w → 1`** and `S_*/U → 1`.
* `FacAt`, `GraphAt`, `MultAt` — the inputs `hfac`, `hgraph`, `hmult` of `SepInputs` (`SepHFactor`), asked only
  at roots with `RootAtChart` (instead of at every root with `ChartAtOne AF w`).

Proved in `RootChartOne` (`RootAtChart G AF w → ChartAtOne AF w`) and `RootChartExists` (for every root `w₀` some
`ζ^j w₀` has `RootAtChart`); glue to `PowerCoverNorm AF` in `RootChartGlue`.
-/

open MvPolynomial Filter Topology

noncomputable section

namespace Circle

namespace S45

namespace Sep

variable {m₁ m₂ m₃ : ℕ}

local notation "𝕂" => Kbar m₁ m₂ m₃

/-- **FROZEN: the root `w` is at `1` on the distinguished chart** (w2-a7.tex l.647, l.623–625) -/
def RootAtChart {T : Trio m₁ m₂ m₃} {ED : EigenData T} {Δ : Finset (Fin ED.n)}
    {Dx : Idx m₁ m₂ m₃ → Derivation ℂ (Kbar m₁ m₂ m₃) (Kbar m₁ m₂ m₃)} {s₀ : Fin ED.n}
    (G : FocalChart m₁ m₂ m₃) (AF : ActiveForm ED Δ Dx s₀) (w : 𝕂) : Prop :=
  ∃ (k : ℕ) (f : Fin k → 𝕂) (r : ℕ) (b : Fin r → Idx m₁ m₂ m₃ → 𝕂) (hb : ∀ j a, b j a ∈ specAlg f)
    (hS : Sval 𝕂 T AF.ρ AF.nv / uProd m₁ m₂ m₃ ∈ specAlg f) (hw : w ∈ specAlg f),
    (∀ j, b j ∈ jointSpace 𝕂 T (ED.lam s₀)) ∧
    ∀ c : MvPolynomial (Idx m₁ m₂ m₃) ℂ, c ≠ 0 →
      ∃ (v : Idx m₁ m₂ m₃ → ℂ) (kc : ℝ → Idx m₁ m₂ m₃ → ℂ) (ε : ℝ) (H : CurveHom f (chartCurve T G v kc) ε),
        0 < ε ∧ ContinuousOn kc (Set.Ico 0 ε) ∧
        (∀ s ∈ Set.Ioo 0 ε, G.Pt (s : ℂ) v ∧ kc s ∈ G.Kker T s v) ∧
        MvPolynomial.eval (v + kc 0) c ≠ 0 ∧
        Tendsto (chartCurve T G v kc) (𝓝[>] 0) (𝓝 fun o => Option.elim o 1 (v + kc 0)) ∧
        (∀ s ∈ Set.Ioo 0 ε, ∀ h ∈ G.Kker T s v, shiftV T s h ∈
          Submodule.span ℂ (Set.range fun j => fun a => H.hom s ⟨b j a, hb j a⟩)) ∧
        Tendsto (fun s => H.hom s ⟨_, hS⟩) (𝓝[>] 0) (𝓝 1) ∧
        Tendsto (fun s => H.hom s ⟨w, hw⟩) (𝓝[>] 0) (𝓝 1)

variable {MM : MatchedMinimum m₁ m₂ m₃} {ED : EigenData MM.T}
  {Δ : Finset (Fin ED.n)} {Dx : Idx m₁ m₂ m₃ → Derivation ℂ (Kbar m₁ m₂ m₃) (Kbar m₁ m₂ m₃)} {s₀ : Fin ED.n}

/-- `hfac` of `SepInputs` at the roots pinned by the chart -/
def FacAt (S3 : S3Data MM.T) (G : FocalChart m₁ m₂ m₃) (AF : ActiveForm ED Δ Dx s₀) : Prop :=
  ∀ w : 𝕂, w ∈ eigenField ED s₀ → w ^ Δ.card = polyBar (X none) → RootAtChart G AF w →
    SepFactorExists S3 AF w

/-- `hgraph` of `SepInputs` at the roots pinned by the chart -/
def GraphAt (S3 : S3Data MM.T) (G : FocalChart m₁ m₂ m₃) (AF : ActiveForm ED Δ Dx s₀) : Prop :=
  ∀ w : 𝕂, w ∈ eigenField ED s₀ → w ^ Δ.card = polyBar (X none) → RootAtChart G AF w →
    ∀ i p, IsSepFactor S3 AF w Δ.card i p → Circle.uPoly i ∣ atOne p

/-- `hmult` of `SepInputs` at the roots pinned by the chart -/
def MultAt (S3 : S3Data MM.T) (G : FocalChart m₁ m₂ m₃) (AF : ActiveForm ED Δ Dx s₀) : Prop :=
  ∀ w : 𝕂, w ∈ eigenField ED s₀ → w ^ Δ.card = polyBar (X none) → RootAtChart G AF w →
    ∀ F : Fin 3 → Pwx m₁ m₂ m₃, (∀ i, IsSepFactor S3 AF w Δ.card i (F i)) →
    ∀ Num Den : Pwx m₁ m₂ m₃, Den ≠ 0 → Sval 𝕂 MM.T AF.ρ AF.nv * evw w Den = evw w Num →
      (∀ p, Irreducible p → p ∣ Num → ¬ p ∣ Den) →
      ∃ Num₁, Num = (∏ l, F l) * Num₁ ∧ ∀ l, ¬ F l ∣ Num₁

end Sep

end S45

end Circle
