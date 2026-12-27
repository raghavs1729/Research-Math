import P.S45.IsoChart
import P.S45.PtBlock
import P.S45.Chart4Loop
import P.S3.GraphPtStmt

/-!
# S45/Iso3Stmt — the open input `ChartActive F`: statements at points and the reduction (statements only)

Source: `w2-a7.tex` (`prop:w2-tri` (iii), l.196–274) and `w2-a6.tex` (`prop:w2-orbit`, l.912–958;
`prop:w2-planes`, l.981–1026), paper.

At a chart point `(t, v)` with `F : ChartTriFacts G T t v ρ vs A`, for `a ∈ ℂ³`: `w_a = Σ a_m vs_m` (`wOf`),
`x = y + w_a`, `p(a) = (e^t, Z_t x)` (`chartPt`). The joint operators at `x` on `V = D/K` are
`(I + A_a)^{-1}(A_{g₀} + β A_a)` for `g₀ + β w_a ∈ H_x = H₀ ⊕ ℂ w_a` (l.198–206), so a pair `(μ, ψ)` with
`JointSp a μ ψ ≠ ⊥` carries the eigenform `λ(g₀ + β w_a) = (ψ(A_{g₀}) + β μ)/(1 + μ)` (`eq:w2-lamform`, l.212–216).
`PairForm F a μ ψ lam`: this form is the form with coefficients `lam` in full coordinates (multiplied out by
`1 + μ`). The `K̄` layer enters only through the values `Lam` (`S3.G16.BranchVal`) of the eigenform coefficients at
`p(a)`, as in `S3.GPt.GraphPt`.

Nothing is proved here. Contents:

* statements at arbitrary points of `ℂ^{ZX}` (no chart): `BranchValExists`, `PtDistinct`, `OrbitFieldsPt`
  (`prop:w2-orbit` at points), `PtMultGen`, `OrbitLinesGen` (pointwise joint spaces `PtJointSp` in `D`);
* statements at the points `p(a)` of a chart, on the chart objects (`JointSp`, `chartL`, pairs `(μ, ψ)`):
  `PtComplete`, `PtMult`, `OrbitScalar` (`d = 1` at points), `OrbitLines` (`prop:w2-planes` (a) at points);
* `ChartActiveReductionAt`, `ChartActiveReduction`: the reduction of `ChartActive F` to these, `GraphPt` and
  `PathBranch`, at chart points whose slice `a ↦ p(a)` is not contained in `{cZ = 0}` (`SliceOff`).
-/

open Module MvPolynomial Matrix

noncomputable section

namespace Circle

namespace S45

namespace Iso3

variable {m₁ m₂ m₃ : ℕ}

/-! ## Notation at a chart point -/

/-- `w_a = Σ_m a_m v_m*` (`w2-a7.tex` l.196–197) -/
def wOf (vs : Fin 3 → Idx m₁ m₂ m₃ → ℂ) (a : Fin 3 → ℂ) : Idx m₁ m₂ m₃ → ℂ := ∑ m, a m • vs m

/-- the point `p(a) = (z, x) = (e^t, Z_t (y + w_a))` of `ℂ^{ZX}` -/
def chartPt (G : FocalChart m₁ m₂ m₃) (T : Trio m₁ m₂ m₃) (t : ℂ) (v : Idx m₁ m₂ m₃ → ℂ)
    (vs : Fin 3 → Idx m₁ m₂ m₃ → ℂ) (a : Fin 3 → ℂ) : ZX m₁ m₂ m₃ → ℂ :=
  S3.GPt.ptOf T t (G.y t v + wOf vs a)

/-- the value on `h` (exponential coordinates) of the form with coefficients `lam` in full coordinates:
`Σ_i lam_i (Z_t h)_i` -/
def formAt (T : Trio m₁ m₂ m₃) (t : ℂ) (lam h : Idx m₁ m₂ m₃ → ℂ) : ℂ := ∑ i, lam i * S3.G16.Zt T t h i

/-- the value at `p` on a polynomial field `Y` of the form with coefficients `lam`: `Σ_i lam_i Y_i(p)` -/
def fieldAt (lam : Idx m₁ m₂ m₃ → ℂ) (p : ZX m₁ m₂ m₃ → ℂ)
    (Y : Idx m₁ m₂ m₃ → MvPolynomial (ZX m₁ m₂ m₃) ℂ) : ℂ := ∑ i, lam i * MvPolynomial.eval p (Y i)

/-- the hypotheses of `S3.GPt.GraphPt` on a decomposition `x = y(t, v) + w`: a chart point, `w ∈ K_y` with all
`ν(w)_i ≠ 0`, and `ker L_t(y + w) = H₀ ⊕ ℂ w` (maximal rank at `x`; `w2-a7.tex` l.198–203) -/
def GoodPt (G : FocalChart m₁ m₂ m₃) (T : Trio m₁ m₂ m₃) (t : ℂ) (v w : Idx m₁ m₂ m₃ → ℂ) : Prop :=
  G.Pt t v ∧ w ∈ G.Kker T t v ∧ (∀ i, G.nu t v w i ≠ 0) ∧
    ∀ h, T.Lt t (G.y t v + w) *ᵥ h = 0 ↔ ∃ h₀ ∈ G.H0 T t v, ∃ c : ℂ, h = h₀ + c • w

/-- the slice `a ↦ p(a)` through the chart point is not contained in `{cZ = 0}` (step (1) of "The choice of `t`,
`y` and `a`", `w2-a7.tex` l.227–229: `𝖿(z, y, ·) ≢ 0`; `a ↦ cZ(p(a))` is a polynomial in `a`) -/
def SliceOff (G : FocalChart m₁ m₂ m₃) (T : Trio m₁ m₂ m₃) (t : ℂ) (v : Idx m₁ m₂ m₃ → ℂ)
    (vs : Fin 3 → Idx m₁ m₂ m₃ → ℂ) (cZ : MvPolynomial (ZX m₁ m₂ m₃) ℂ) : Prop :=
  ∃ a : Fin 3 → ℂ, MvPolynomial.eval (chartPt G T t v vs a) cZ ≠ 0

section Chart

variable {G : FocalChart m₁ m₂ m₃} {T : Trio m₁ m₂ m₃} {t : ℂ} {v : Idx m₁ m₂ m₃ → ℂ} {ρ : ℂ}
  {vs : Fin 3 → Idx m₁ m₂ m₃ → ℂ} {A : Fin 3 → Module.End ℂ (Idx m₁ m₂ m₃ → ℂ)}

/-- **the eigenform of a pair** (`eq:w2-lamform`, `w2-a7.tex` l.212–216, multiplied by `1 + μ`): the pair
`(μ, ψ)` at `a` has the form with coefficients `lam` (full coordinates) on `H_x = H₀ ⊕ ℂ w_a`:
`(1 + μ) λ(g₀ + β w_a) = ψ(A_{g₀}) + β μ` for `g₀ ∈ H₀`, `β ∈ ℂ` (`A_{g₀}` the operator induced on `D/K` by any
representing operator of `g₀`). -/
def PairForm (F : ChartTriFacts G T t v ρ vs A) (a : Fin 3 → ℂ) (μ : ℂ)
    (ψ : Module.End ℂ ((Idx m₁ m₂ m₃ → ℂ) ⧸ Ksub G T t v) → ℂ) (lam : Idx m₁ m₂ m₃ → ℂ) : Prop :=
  ∀ (g₀ : Idx m₁ m₂ m₃ → ℂ) (hg : g₀ ∈ G.H0 T t v) (B : Module.End ℂ (Idx m₁ m₂ m₃ → ℂ))
    (hB : G.Represents T t v ρ g₀ B) (β : ℂ),
    (1 + μ) * formAt T t lam (g₀ + β • wOf vs a) = ψ (F.opq hg.1 hB) + β * μ

end Chart

/-! ## Statements at arbitrary points (no chart) -/

/-- **values exist off a proper closed set** (library; the surjectivity half of "the eigenforms are branches of
algebraic functions", used in `w2-a7.tex` l.233–234): off `{cZ = 0}` there is a system of values of the eigenform
coefficients. -/
def BranchValExists {T : Trio m₁ m₂ m₃} (ED : EigenData T) : Prop :=
  ∃ cZ : MvPolynomial (ZX m₁ m₂ m₃) ℂ, cZ ≠ 0 ∧
    ∀ p : ZX m₁ m₂ m₃ → ℂ, MvPolynomial.eval p cZ ≠ 0 → ∃ Lam, S3.G16.BranchVal ED p Lam

/-- **the eigenforms stay pairwise distinct at points** (`w2-a7.tex` l.219–220: "the joint eigenforms are pairwise
distinct and as many as over the generic point" off `𝒵`): finitely many polynomial kernel fields `W_j` separate
the values `Lam s` at every point off `{cZ = 0}`. -/
def PtDistinct {T : Trio m₁ m₂ m₃} (ED : EigenData T) : Prop :=
  ∃ cZ : MvPolynomial (ZX m₁ m₂ m₃) ℂ, cZ ≠ 0 ∧
  ∃ (N : ℕ) (W : Fin N → Idx m₁ m₂ m₃ → MvPolynomial (ZX m₁ m₂ m₃) ℂ), (∀ j, PolyKernelField T (W j)) ∧
    ∀ p : ZX m₁ m₂ m₃ → ℂ, MvPolynomial.eval p cZ ≠ 0 → ∀ Lam, S3.G16.BranchVal ED p Lam →
      ∀ s s', s ≠ s' → ∃ j, fieldAt (Lam s) p (W j) ≠ fieldAt (Lam s') p (W j)

/-- **`prop:w2-orbit` at points** (`w2-a6.tex` l.912–917, proof l.933–956; used in `w2-a7.tex` l.221–223 and
l.239–245): there are finitely many polynomial kernel fields `Y_j` (chosen positive fields spanning `𝒰`) such that
at every point off `{cZ = 0}`, for every system of values `Lam`: every eigenform outside the orbit `Δ` of `sℓ`
vanishes on all `Y_j(p)`, and no member of `Δ` does. -/
def OrbitFieldsPt {T : Trio m₁ m₂ m₃} (ED : EigenData T) (sℓ : Fin ED.n) : Prop :=
  ∃ cZ : MvPolynomial (ZX m₁ m₂ m₃) ℂ, cZ ≠ 0 ∧
  ∃ (N : ℕ) (Y : Fin N → Idx m₁ m₂ m₃ → MvPolynomial (ZX m₁ m₂ m₃) ℂ), (∀ j, PolyKernelField T (Y j)) ∧
    ∀ p : ZX m₁ m₂ m₃ → ℂ, MvPolynomial.eval p cZ ≠ 0 → ∀ Lam, S3.G16.BranchVal ED p Lam →
      (∀ s, s ∉ S3.O15.orbitSet ED sℓ → ∀ j, fieldAt (Lam s) p (Y j) = 0) ∧
      (∀ s ∈ S3.O15.orbitSet ED sℓ, ∃ j, fieldAt (Lam s) p (Y j) ≠ 0)

/-- `d = 1` on the orbit at the generic point (`prop:w2-orbit`, `w2-a6.tex` l.914–915; second clause of
`S3.O15.OrbitHypD` for `Δ = orbitFinset ED sℓ`, conclusion of `S3.O15.orbit15`) -/
def OrbitDOne {T : Trio m₁ m₂ m₃} (ED : EigenData T) (sℓ : Fin ED.n) : Prop :=
  ∀ s ∈ S3.O15.orbitSet ED sℓ, ED.d s = 1

/-! ### Pointwise joint spaces in `D` (full coordinates), for an owner of section 3 -/

/-- the chain of generalized eigenspaces of the pencil `L(g) − c L(X)` relative to `L(X)`, as subspaces of `D`
containing `H_X = ker L(X)`: `E₀ = H_X`, `E_{k+1} = {u : (L(g) − c L(X)) u ∈ L(X) E_k}` (`L(h) = τ_z(h, ·, ·)`).
When the joint operator `A_g` on `D/H_X` exists (`L(X) A_g = L(g)`), `E_k` is the preimage of
`ker (A_g − c)^k`. -/
def genK (T : Trio m₁ m₂ m₃) (z : ℂ) (X g : Idx m₁ m₂ m₃ → ℂ) (c : ℂ) :
    ℕ → Submodule ℂ (Idx m₁ m₂ m₃ → ℂ)
  | 0 => LinearMap.ker (tri (T.tauZ z) X)
  | k + 1 => ((genK T z X g c k).map (tri (T.tauZ z) X)).comap (tri (T.tauZ z) g - c • tri (T.tauZ z) X)

/-- the joint generalized eigenspace at the point `(z, X)` (full coordinates) of the form with coefficients
`lam`, as a subspace of `D` containing `H_X` (the preimage of the `V_λ` of Section "commuting", at the point) -/
def PtJointSp (T : Trio m₁ m₂ m₃) (z : ℂ) (X lam : Idx m₁ m₂ m₃ → ℂ) : Submodule ℂ (Idx m₁ m₂ m₃ → ℂ) :=
  ⨅ g : LinearMap.ker (tri (T.tauZ z) X), ⨆ k, genK T z X g.1 (∑ i, lam i * g.1 i) k

/-- **joint multiplicities at points, in `D`** (specialization of `EigenData.factor`; `w2-a6.tex` l.921–925,
`w2-a7.tex` l.219–221): off `{cZ = 0}` the joint space of `Lam s` has dimension at most `2 d_s` modulo `H_X`. -/
def PtMultGen {T : Trio m₁ m₂ m₃} (ED : EigenData T) : Prop :=
  ∃ cZ : MvPolynomial (ZX m₁ m₂ m₃) ℂ, cZ ≠ 0 ∧
    ∀ p : ZX m₁ m₂ m₃ → ℂ, MvPolynomial.eval p cZ ≠ 0 → ∀ Lam, S3.G16.BranchVal ED p Lam → ∀ s,
      finrank ℂ (PtJointSp T (p none) (fun i => p (some i)) (Lam s)) ≤
        finrank ℂ (LinearMap.ker (tri (T.tauZ (p none)) fun i => p (some i))) + 2 * ED.d s

/-- **`prop:w2-planes` (a) at points, in `D`** (`w2-a6.tex` l.981–983, proof l.1008–1016; `w2-a7.tex` l.221–222):
off `{cZ = 0}`, for every member `s` of the orbit and every list `i` there is `e` such that the component in the
joint space of `Lam s` of every `q ∈ D_i` (the `u` in the joint space with `q − u` orthogonal to it under
`τ_z(X, ·, ·)`) is a multiple of `e` modulo `H_X`. -/
def OrbitLinesGen {T : Trio m₁ m₂ m₃} (ED : EigenData T) (sℓ : Fin ED.n) : Prop :=
  ∃ cZ : MvPolynomial (ZX m₁ m₂ m₃) ℂ, cZ ≠ 0 ∧
    ∀ p : ZX m₁ m₂ m₃ → ℂ, MvPolynomial.eval p cZ ≠ 0 → ∀ Lam, S3.G16.BranchVal ED p Lam →
      ∀ s ∈ S3.O15.orbitSet ED sℓ, ∀ i : Fin 3, ∃ e : Idx m₁ m₂ m₃ → ℂ,
        ∀ q ∈ (onList i : Submodule ℂ (Idx m₁ m₂ m₃ → ℂ)),
        ∀ u ∈ PtJointSp T (p none) (fun i => p (some i)) (Lam s),
          (∀ u' ∈ PtJointSp T (p none) (fun i => p (some i)) (Lam s),
            tri (T.tauZ (p none)) (fun i => p (some i)) (q - u) u' = 0) →
          ∃ c : ℂ, u - c • e ∈ LinearMap.ker (tri (T.tauZ (p none)) fun i => p (some i))

/-! ## Statements at the points `p(a)` of a chart, on the chart objects -/

/-- **every joint eigenform at the point is the value of an eigenform** (`w2-a7.tex` l.219–221, l.233–234;
specialization of `EigenData.factor` and the block computation l.198–206): off `{cZ = 0}`, every pair `(μ, ψ)`
with a nonzero joint space in `V = D/K` has the form `Lam s` for some index `s`. -/
def PtComplete {T : Trio m₁ m₂ m₃} (ED : EigenData T) (G : FocalChart m₁ m₂ m₃) : Prop :=
  ∃ cZ : MvPolynomial (ZX m₁ m₂ m₃) ℂ, cZ ≠ 0 ∧
    ∀ (t : ℂ) (v : Idx m₁ m₂ m₃ → ℂ) (ρ : ℂ) (vs : Fin 3 → Idx m₁ m₂ m₃ → ℂ)
      (A : Fin 3 → Module.End ℂ (Idx m₁ m₂ m₃ → ℂ)) (F : ChartTriFacts G T t v ρ vs A),
      PtFacts G T t v ρ → ∀ a : Fin 3 → ℂ, GoodPt G T t v (wOf vs a) →
      MvPolynomial.eval (chartPt G T t v vs a) cZ ≠ 0 →
      ∀ Lam, S3.G16.BranchVal ED (chartPt G T t v vs a) Lam →
        ∀ μ ψ, F.chartTri.JointSp a μ ψ ≠ ⊥ → ∃ s, PairForm F a μ ψ (Lam s)

/-- **joint multiplicities at the chart points** (as `PtMultGen`, on `V = D/K`): off `{cZ = 0}`, the joint space
of a pair with the form `Lam s` has dimension at most `2 d_s`. -/
def PtMult {T : Trio m₁ m₂ m₃} (ED : EigenData T) (G : FocalChart m₁ m₂ m₃) : Prop :=
  ∃ cZ : MvPolynomial (ZX m₁ m₂ m₃) ℂ, cZ ≠ 0 ∧
    ∀ (t : ℂ) (v : Idx m₁ m₂ m₃ → ℂ) (ρ : ℂ) (vs : Fin 3 → Idx m₁ m₂ m₃ → ℂ)
      (A : Fin 3 → Module.End ℂ (Idx m₁ m₂ m₃ → ℂ)) (F : ChartTriFacts G T t v ρ vs A),
      PtFacts G T t v ρ → ∀ a : Fin 3 → ℂ, GoodPt G T t v (wOf vs a) →
      MvPolynomial.eval (chartPt G T t v vs a) cZ ≠ 0 →
      ∀ Lam, S3.G16.BranchVal ED (chartPt G T t v vs a) Lam →
        ∀ s μ ψ, PairForm F a μ ψ (Lam s) → finrank ℂ (F.chartTri.JointSp a μ ψ) ≤ 2 * ED.d s

/-- **`d = 1` at points for the active forms** (`prop:w2-orbit`, `w2-a6.tex` l.914–915, with `lem:eigen`; used in
`w2-a7.tex` l.253–255): off `{cZ = 0}`, on the joint space of a pair whose form is the value of a member of the
orbit, `A_a` is the scalar `μ`. -/
def OrbitScalar {T : Trio m₁ m₂ m₃} (ED : EigenData T) (sℓ : Fin ED.n) (G : FocalChart m₁ m₂ m₃) : Prop :=
  ∃ cZ : MvPolynomial (ZX m₁ m₂ m₃) ℂ, cZ ≠ 0 ∧
    ∀ (t : ℂ) (v : Idx m₁ m₂ m₃ → ℂ) (ρ : ℂ) (vs : Fin 3 → Idx m₁ m₂ m₃ → ℂ)
      (A : Fin 3 → Module.End ℂ (Idx m₁ m₂ m₃ → ℂ)) (F : ChartTriFacts G T t v ρ vs A),
      PtFacts G T t v ρ → ∀ a : Fin 3 → ℂ, GoodPt G T t v (wOf vs a) →
      MvPolynomial.eval (chartPt G T t v vs a) cZ ≠ 0 →
      ∀ Lam, S3.G16.BranchVal ED (chartPt G T t v vs a) Lam →
        ∀ s ∈ S3.O15.orbitSet ED sℓ, ∀ μ ψ, PairForm F a μ ψ (Lam s) →
          ∀ u ∈ F.chartTri.JointSp a μ ψ, F.chartTri.Aa a u = μ • u

/-- **`prop:w2-planes` (a) at points** (`w2-a6.tex` l.981–983, proof l.1008–1016; used in `w2-a7.tex`
l.257–260): off `{cZ = 0}`, for a pair whose form is the value of a member of the orbit and every list `i`, there
is a line containing the component in the joint space (`x` in it with `p − x` `ω`-orthogonal to it) of every
`p ∈ L_i` (the image of `D_i ∩ T` in `D/K`). This is the line clause of `TriData.CanonActive`. -/
def OrbitLines {T : Trio m₁ m₂ m₃} (ED : EigenData T) (sℓ : Fin ED.n) (G : FocalChart m₁ m₂ m₃) : Prop :=
  ∃ cZ : MvPolynomial (ZX m₁ m₂ m₃) ℂ, cZ ≠ 0 ∧
    ∀ (t : ℂ) (v : Idx m₁ m₂ m₃ → ℂ) (ρ : ℂ) (vs : Fin 3 → Idx m₁ m₂ m₃ → ℂ)
      (A : Fin 3 → Module.End ℂ (Idx m₁ m₂ m₃ → ℂ)) (F : ChartTriFacts G T t v ρ vs A),
      PtFacts G T t v ρ → ∀ a : Fin 3 → ℂ, GoodPt G T t v (wOf vs a) →
      MvPolynomial.eval (chartPt G T t v vs a) cZ ≠ 0 →
      ∀ Lam, S3.G16.BranchVal ED (chartPt G T t v vs a) Lam →
        ∀ s ∈ S3.O15.orbitSet ED sℓ, ∀ μ ψ, PairForm F a μ ψ (Lam s) →
          ∀ i, ∃ e : (Idx m₁ m₂ m₃ → ℂ) ⧸ Ksub G T t v, ∀ p ∈ F.chartTri.L i,
            ∀ x ∈ F.chartTri.JointSp a μ ψ,
              (∀ w ∈ F.chartTri.JointSp a μ ψ, F.chartTri.ω (p - x) w = 0) → ∃ c : ℂ, x = c • e

/-! ## The inputs, quantified as `S3.GPt.GraphPtInput` -/

/-- `BranchValExists` for every eigen data -/
def BranchValExistsInput : Prop :=
  ∀ {m₁ m₂ m₃ : ℕ} (T : Trio m₁ m₂ m₃) (ED : EigenData T), BranchValExists ED

/-- `PtDistinct` for every eigen data -/
def PtDistinctInput : Prop :=
  ∀ {m₁ m₂ m₃ : ℕ} (T : Trio m₁ m₂ m₃) (ED : EigenData T), PtDistinct ED

/-- `PtComplete` for every eigen data and every chart -/
def PtCompleteInput : Prop :=
  ∀ {m₁ m₂ m₃ : ℕ} (T : Trio m₁ m₂ m₃) (ED : EigenData T) (G : FocalChart m₁ m₂ m₃), PtComplete ED G

/-- `PtMult` for every eigen data and every chart -/
def PtMultInput : Prop :=
  ∀ {m₁ m₂ m₃ : ℕ} (T : Trio m₁ m₂ m₃) (ED : EigenData T) (G : FocalChart m₁ m₂ m₃), PtMult ED G

/-- `OrbitFieldsPt` in the frame of `S3.GPt.GraphPtInput` (all `d ≥ 1`, the graph eigenform) -/
def OrbitFieldsInput : Prop :=
  ∀ {m₁ m₂ m₃ : ℕ} (MM : MatchedMinimum m₁ m₂ m₃) (D3 : S3Data MM.T) (ED : EigenData MM.T),
    (∀ s, 1 ≤ ED.d s) → ∀ sℓ, S3.O15.GraphPolar MM.T D3.Rsp ED sℓ → OrbitFieldsPt ED sℓ

/-- `OrbitScalar` in the frame of `S3.GPt.GraphPtInput`, for every focal chart -/
def OrbitScalarInput : Prop :=
  ∀ {m₁ m₂ m₃ : ℕ} (MM : MatchedMinimum m₁ m₂ m₃) (D3 : S3Data MM.T) (ED : EigenData MM.T),
    (∀ s, 1 ≤ ED.d s) → ∀ sℓ, S3.O15.GraphPolar MM.T D3.Rsp ED sℓ →
    ∀ G : FocalChart m₁ m₂ m₃, IsFocalChart MM.T D3.Rsp G → S3.G16.ChartSep G → OrbitScalar ED sℓ G

/-- `OrbitLines` in the frame of `S3.GPt.GraphPtInput`, for every focal chart -/
def OrbitLinesInput : Prop :=
  ∀ {m₁ m₂ m₃ : ℕ} (MM : MatchedMinimum m₁ m₂ m₃) (D3 : S3Data MM.T) (ED : EigenData MM.T),
    (∀ s, 1 ≤ ED.d s) → ∀ sℓ, S3.O15.GraphPolar MM.T D3.Rsp ED sℓ →
    ∀ G : FocalChart m₁ m₂ m₃, IsFocalChart MM.T D3.Rsp G → S3.G16.ChartSep G → OrbitLines ED sℓ G

/-- `OrbitLinesGen` in the frame of `S3.GPt.GraphPtInput` -/
def OrbitLinesGenInput : Prop :=
  ∀ {m₁ m₂ m₃ : ℕ} (MM : MatchedMinimum m₁ m₂ m₃) (D3 : S3Data MM.T) (ED : EigenData MM.T),
    (∀ s, 1 ≤ ED.d s) → ∀ sℓ, S3.O15.GraphPolar MM.T D3.Rsp ED sℓ → OrbitLinesGen ED sℓ

/-! ## The reduction (statements; not proved) -/

/-- **the reduction at one chart** (`prop:w2-tri` (iii), `w2-a7.tex` l.196–260, in the cut of
`TriData.CanonActive`): from `GraphPt`, `PathBranch` and the statements at points, there is a nonzero polynomial
`cZ` such that `ChartActive F` holds at every chart point with `ChartTriFacts`, `PtFacts` whose slice is not
contained in `{cZ = 0}`. -/
def ChartActiveReductionAt (MM : MatchedMinimum m₁ m₂ m₃) (D3 : S3Data MM.T) (ED : EigenData MM.T)
    (sℓ : Fin ED.n) (G : FocalChart m₁ m₂ m₃) : Prop :=
  S3.GPt.GraphPt MM D3 ED sℓ → PathBranch m₁ m₂ m₃ → BranchValExists ED → PtDistinct ED →
  OrbitFieldsPt ED sℓ → PtComplete ED G → OrbitScalar ED sℓ G → OrbitLines ED sℓ G →
  IsFocalChart MM.T D3.Rsp G → S3.G16.ChartSep G →
  ∃ cZ : MvPolynomial (ZX m₁ m₂ m₃) ℂ, cZ ≠ 0 ∧
    ∀ (t : ℂ) (v : Idx m₁ m₂ m₃ → ℂ) (ρ : ℂ) (vs : Fin 3 → Idx m₁ m₂ m₃ → ℂ)
      (A : Fin 3 → Module.End ℂ (Idx m₁ m₂ m₃ → ℂ)) (F : ChartTriFacts G MM.T t v ρ vs A),
      PtFacts G MM.T t v ρ → G.Pt t v → SliceOff G MM.T t v vs cZ → ChartActive F

/-- **the reduction of `ChartActive F`**: `GraphPtInput`, `PathBranch` and the inputs at points give, for every
matched minimum with section 3 data, every eigen data with all `d ≥ 1`, the graph eigenform `sℓ` and every focal
chart `G` with separation, a nonzero polynomial `cZ` such that `ChartActive F` holds at every chart point of `G`
with `ChartTriFacts`, `PtFacts` whose slice is not contained in `{cZ = 0}`. -/
def ChartActiveReduction : Prop :=
  S3.GPt.GraphPtInput → (∀ m₁ m₂ m₃ : ℕ, PathBranch m₁ m₂ m₃) → BranchValExistsInput → PtDistinctInput →
  OrbitFieldsInput → PtCompleteInput → OrbitScalarInput → OrbitLinesInput →
  ∀ {m₁ m₂ m₃ : ℕ} (MM : MatchedMinimum m₁ m₂ m₃) (D3 : S3Data MM.T) (ED : EigenData MM.T),
    (∀ s, 1 ≤ ED.d s) → ∀ sℓ, S3.O15.GraphPolar MM.T D3.Rsp ED sℓ →
    ∀ G : FocalChart m₁ m₂ m₃, IsFocalChart MM.T D3.Rsp G → S3.G16.ChartSep G →
    ∃ cZ : MvPolynomial (ZX m₁ m₂ m₃) ℂ, cZ ≠ 0 ∧
      ∀ (t : ℂ) (v : Idx m₁ m₂ m₃ → ℂ) (ρ : ℂ) (vs : Fin 3 → Idx m₁ m₂ m₃ → ℂ)
        (A : Fin 3 → Module.End ℂ (Idx m₁ m₂ m₃ → ℂ)) (F : ChartTriFacts G MM.T t v ρ vs A),
        PtFacts G MM.T t v ρ → G.Pt t v → SliceOff G MM.T t v vs cZ → ChartActive F

/-- the quantified reduction follows from the reduction at every chart -/
theorem chartActiveReduction_of_at
    (h : ∀ {m₁ m₂ m₃ : ℕ} (MM : MatchedMinimum m₁ m₂ m₃) (D3 : S3Data MM.T) (ED : EigenData MM.T)
      (sℓ : Fin ED.n) (G : FocalChart m₁ m₂ m₃), ChartActiveReductionAt MM D3 ED sℓ G) :
    ChartActiveReduction :=
  fun hG hP hE hD hF hC hS hL _ _ _ MM D3 ED hd sℓ hsℓ G hGc hsep =>
    h MM D3 ED sℓ G (hG MM D3 ED hd sℓ hsℓ) (hP _ _ _) (hE MM.T ED) (hD MM.T ED)
      (hF MM D3 ED hd sℓ hsℓ) (hC MM.T ED G) (hS MM D3 ED hd sℓ hsℓ G hGc hsep)
      (hL MM D3 ED hd sℓ hsℓ G hGc hsep) hGc hsep

/-- `OrbitScalar` from the multiplicities and `d = 1` on the orbit (statement; the proof is algebra in `V`: on a
joint space of dimension `≤ 2` on which `ω` is nondegenerate, an `ω`-self-adjoint operator is a scalar;
`lem:eigen`, used in `w2-a7.tex` l.253–255) -/
def OrbitScalarOfMult : Prop :=
  ∀ {m₁ m₂ m₃ : ℕ} (T : Trio m₁ m₂ m₃) (ED : EigenData T) (sℓ : Fin ED.n) (G : FocalChart m₁ m₂ m₃),
    PtMult ED G → OrbitDOne ED sℓ → OrbitScalar ED sℓ G

end Iso3

end S45

end Circle
