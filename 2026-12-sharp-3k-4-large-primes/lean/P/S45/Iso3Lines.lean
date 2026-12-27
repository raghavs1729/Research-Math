import P.S45.Iso3Stmt

/-!
# S45/Iso3Lines — the cut of `Iso3.OrbitLines` (`prop:w2-planes` (a) at points): two statements (statements only)

Source: `w2-a6.tex` l.981–983 and the proof l.984–1016 (paper).

In the chart `V = D/K` the graph index `s₀` of `S3.GPt.GraphPt` has no pair `(μ, ψ)` (its joint space is
`K_y/H_x`, inside `K`), so `Iso3.OrbitLines` speaks only of the other members of the orbit, which the paper reaches
by "Galois conjugation preserves the lists and the joint decomposition" (l.1015–1016). The cut:

* `GraphLineGen ED sℓ G` (l.1008–1014): at the chart points of `G`, in `D` (full coordinates, pointwise joint
  spaces `PtJointSp`), the line clause of `OrbitLinesGen` for every index of the orbit whose value is the graph form
  `h₀ + β w ↦ β` of the decomposition.
* `OrbitLinesTransferAt` / `OrbitLinesTransfer` (l.1015–1016): from `GraphPt`, `GraphLineGen`, values at points
  (`BranchValExists`), the pointwise multiplicities and distinctness, `d = 1` on the orbit and the Zariski density
  of the chart points (`ChartDense`; from Form 2 of `S3.G16.GraphChart`), the line clause for EVERY member of the
  orbit at every point off a proper closed set: `OrbitLinesGen ED sℓ`.

Nothing is proved here.
-/

open Module MvPolynomial Matrix

noncomputable section

namespace Circle

namespace S45

namespace Iso3

variable {m₁ m₂ m₃ : ℕ}

/-- **the line for the graph index, at chart points, in `D`** (`w2-a6.tex` l.1008–1014): off `{cZ = 0}`, at a
point `p = (e^t, Z_t (y + w))` with `GoodPt G T t v w`, for every system of values `Lam` and every index `s₀` of
the orbit with `Lam_{s₀}(Z_t (h₀ + β w)) = β` (the graph form of `S3.GPt.GraphPt`), for every list `i` there is `e`
such that the component in the joint space of `Lam s₀` of every `q ∈ D_i` is a multiple of `e` modulo `H_X`
(the clause of `OrbitLinesGen`). -/
def GraphLineGen {T : Trio m₁ m₂ m₃} (ED : EigenData T) (sℓ : Fin ED.n) (G : FocalChart m₁ m₂ m₃) : Prop :=
  ∃ cZ : MvPolynomial (ZX m₁ m₂ m₃) ℂ, cZ ≠ 0 ∧
    ∀ (t : ℂ) (v w : Idx m₁ m₂ m₃ → ℂ), GoodPt G T t v w →
      MvPolynomial.eval (S3.GPt.ptOf T t (G.y t v + w)) cZ ≠ 0 →
      ∀ Lam, S3.G16.BranchVal ED (S3.GPt.ptOf T t (G.y t v + w)) Lam →
      ∀ s₀ ∈ S3.O15.orbitSet ED sℓ,
        (∀ h₀ ∈ G.H0 T t v, ∀ β : ℂ, ∑ a, Lam s₀ a * S3.G16.Zt T t (h₀ + β • w) a = β) →
        ∀ i : Fin 3, ∃ e : Idx m₁ m₂ m₃ → ℂ,
          ∀ q ∈ (onList i : Submodule ℂ (Idx m₁ m₂ m₃ → ℂ)),
          ∀ u ∈ PtJointSp T (Complex.exp t) (S3.G16.Zt T t (G.y t v + w)) (Lam s₀),
            (∀ u' ∈ PtJointSp T (Complex.exp t) (S3.G16.Zt T t (G.y t v + w)) (Lam s₀),
              tri (T.tauZ (Complex.exp t)) (S3.G16.Zt T t (G.y t v + w)) (q - u) u' = 0) →
            ∃ c : ℂ, u - c • e ∈ LinearMap.ker (tri (T.tauZ (Complex.exp t)) (S3.G16.Zt T t (G.y t v + w)))

/-- **the chart points are Zariski dense** (from Form 2 of `S3.G16.GraphChart`: the decompositions
`x = Z_t (y(t, v') + w)` exist on an open set of `ℂ^{ZX}`): no nonzero polynomial vanishes at all points
`(e^t, Z_t (y + w))` with `GoodPt G T t v w`. -/
def ChartDense (T : Trio m₁ m₂ m₃) (G : FocalChart m₁ m₂ m₃) : Prop :=
  ∀ c : MvPolynomial (ZX m₁ m₂ m₃) ℂ, c ≠ 0 → ∃ (t : ℂ) (v w : Idx m₁ m₂ m₃ → ℂ), GoodPt G T t v w ∧
    MvPolynomial.eval (S3.GPt.ptOf T t (G.y t v + w)) c ≠ 0

/-- **the Galois transfer at one chart** (`w2-a6.tex` l.1015–1016): the line for the graph index at the (dense)
chart points gives the line for every member of the orbit at every point off a proper closed set. -/
def OrbitLinesTransferAt (MM : MatchedMinimum m₁ m₂ m₃) (D3 : S3Data MM.T) (ED : EigenData MM.T)
    (sℓ : Fin ED.n) (G : FocalChart m₁ m₂ m₃) : Prop :=
  (∀ s, 1 ≤ ED.d s) → IsFocalChart MM.T D3.Rsp G → S3.G16.ChartSep G → ChartDense MM.T G →
  S3.GPt.GraphPt MM D3 ED sℓ → GraphLineGen ED sℓ G → BranchValExists ED → PtDistinct ED → PtMultGen ED →
  OrbitDOne ED sℓ → OrbitLinesGen ED sℓ

/-- `GraphLineGen` in the frame of `S3.GPt.GraphPtInput`, for every focal chart -/
def GraphLineGenInput : Prop :=
  ∀ {m₁ m₂ m₃ : ℕ} (MM : MatchedMinimum m₁ m₂ m₃) (D3 : S3Data MM.T) (ED : EigenData MM.T),
    (∀ s, 1 ≤ ED.d s) → ∀ sℓ, S3.O15.GraphPolar MM.T D3.Rsp ED sℓ →
    ∀ G : FocalChart m₁ m₂ m₃, IsFocalChart MM.T D3.Rsp G → S3.G16.ChartSep G → GraphLineGen ED sℓ G

/-- **the Galois transfer, quantified** -/
def OrbitLinesTransfer : Prop :=
  ∀ {m₁ m₂ m₃ : ℕ} (MM : MatchedMinimum m₁ m₂ m₃) (D3 : S3Data MM.T) (ED : EigenData MM.T) (sℓ : Fin ED.n)
    (G : FocalChart m₁ m₂ m₃), OrbitLinesTransferAt MM D3 ED sℓ G

end Iso3

end S45

end Circle
