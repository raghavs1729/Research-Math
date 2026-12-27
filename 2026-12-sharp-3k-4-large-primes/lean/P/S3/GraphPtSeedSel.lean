import P.S3.GraphPtSeedCut
import P.S3.GraphPtSeedB1

/-!
# S3/GraphPtSeedSel — the seed `RootSeedB`, second cut: exact statements of the two pieces

Statement finding on the first cut (`SeedSel`, `SeedPolar`, GraphPtSeedCut.lean): `SeedPolar` asks, for ONE `Y`,
"an orbit that carries the root can be replaced by the orbit of `sℓ`"; the source argument does not give this for one
`Y` (it needs the selection for all `Y + c Y*` at the same point), and `SeedSel` at EVERY small bundle point needs
the facts of B3.5 and the density of the bundle map there, which are available only near the chart section. The
pieces are therefore cut at ONE bundle point, with the local facts as hypotheses:

* `BNear`: the bundle points within `r` of `(t₀, v₀, w₀)` with all `ν_i ≠ 0`;
* `BFacts`: at a bundle point, `ker L_t(y + w) ⊆ H₀ ⊕ ℂ w` and the conclusion of `PtFacts.eigen_K`;
* **(i) `SeedSelAt`** (B1 on the bundle + domain property + density): if arbitrarily near the point there is a
  bundle ball on which `BFacts` hold, and the bundle map is Zariski dense near the point, then on some ball every
  polynomial kernel field has an orbit that carries the root `betaF` (all presentations, also with `D(p) = 0`);
* **(ii) `PolarIdent`** (B2, polar valuation): there is a polynomial kernel field `Y*` such that on the chart near
  `s = 0` (any data with the clauses of `S3.G16.ChartNearZero`) only the orbit of `sℓ` can carry the root of `Y*`
  on a whole punctured neighbourhood of a generic base point.
-/

open Circle Topology

noncomputable section

namespace S3.GPt

open S3.O15 S3.G16

variable {m₁ m₂ m₃ : ℕ}

local notation "K" => Kzx m₁ m₂ m₃
local notation "Kb" => Kbar m₁ m₂ m₃
local notation "R" => MvPolynomial (ZX m₁ m₂ m₃) ℂ

/-- the bundle points within `r` of `(t₀, v₀, w₀)` with all `ν_i ≠ 0` -/
def BNear (T : Trio m₁ m₂ m₃) (G : FocalChart m₁ m₂ m₃) (t₀ : ℂ) (v₀ w₀ : Idx m₁ m₂ m₃ → ℂ) (r : ℝ)
    (t : ℂ) (v w : Idx m₁ m₂ m₃ → ℂ) : Prop :=
  ‖t - t₀‖ < r ∧ ‖v - v₀‖ < r ∧ ‖w - w₀‖ < r ∧ G.Pt t v ∧ w ∈ G.Kker T t v ∧ ∀ i, G.nu t v w i ≠ 0

/-- the facts at a bundle point: the kernel at `x = y + w` is inside `H₀ ⊕ ℂ w`, and the eigenform identity on
`K_y` (conclusion of `Circle.S45.PtFacts.eigen_K`, in the form used by `seedB1`) -/
def BFacts (T : Trio m₁ m₂ m₃) (G : FocalChart m₁ m₂ m₃) (t : ℂ) (v w : Idx m₁ m₂ m₃ → ℂ) : Prop :=
  (∀ h, Matrix.mulVec (T.Lt t (G.y t v + w)) h = 0 → ∃ h₀ ∈ G.H0 T t v, ∃ c : ℂ, h = h₀ + c • w) ∧
  ∀ h₀ ∈ G.H0 T t v, ∀ β : ℂ, ∀ k ∈ G.Kker T t v,
    Matrix.mulVec (T.Lt t (h₀ + β • w)) k = β • Matrix.mulVec (T.Lt t (G.y t v + w)) k

/-- **piece (i)**: selection of an orbit on a bundle ball around one bundle point -/
def SeedSelAt (MM : MatchedMinimum m₁ m₂ m₃) (S3 : S3Data MM.T) (ED : EigenData MM.T) : Prop :=
  ∀ G : FocalChart m₁ m₂ m₃, IsFocalChart MM.T S3.Rsp G → ChartSep G →
    ∀ (t₀ : ℂ) (v₀ w₀ : Idx m₁ m₂ m₃ → ℂ), G.Pt t₀ v₀ → w₀ ∈ G.Kker MM.T t₀ v₀ → (∀ i, G.nu t₀ v₀ w₀ i ≠ 0) →
      (∀ r : ℝ, 0 < r → ∃ (t₁ : ℂ) (v₁ w₁ : Idx m₁ m₂ m₃ → ℂ) (r₁ : ℝ), 0 < r₁ ∧
        BNear MM.T G t₀ v₀ w₀ r t₁ v₁ w₁ ∧
        ∀ t v w, BNear MM.T G t₁ v₁ w₁ r₁ t v w → BFacts MM.T G t v w) →
      (∀ P : R, P ≠ 0 → ∀ r : ℝ, 0 < r → ∃ t v w, BNear MM.T G t₀ v₀ w₀ r t v w ∧
        MvPolynomial.eval (ptOf MM.T t (G.y t v + w)) P ≠ 0) →
      ∃ r : ℝ, 0 < r ∧ ∀ Y : Idx m₁ m₂ m₃ → R, PolyKernelField MM.T Y →
        ∃ u : Fin ED.n, BallRoot MM.T ED (orbitFinset ED u) G t₀ v₀ w₀ r Y

/-- the clauses of `S3.G16.ChartNearZero` for given chart data `N`, `vc`, `wc`, `βc` over the base point `vt` -/
def ChartData (T : Trio m₁ m₂ m₃) (Rsp : SeparatedResponse m₁ m₂ m₃) (G : FocalChart m₁ m₂ m₃)
    (vt : Idx m₁ m₂ m₃ ⊕ Fin 3 → ℂ) (N : Set (SV m₁ m₂ m₃ → ℂ))
    (vc wc : (SV m₁ m₂ m₃ → ℂ) → Idx m₁ m₂ m₃ → ℂ) (βc : (SV m₁ m₂ m₃ → ℂ) → Fin 3 → ℂ) : Prop :=
  N ∈ 𝓝 (baseQ vt) ∧ DifferentiableOn ℂ vc N ∧ DifferentiableOn ℂ wc N ∧ ContinuousOn βc N ∧
    vc (baseQ vt) = wOf vt ∧ wc (baseQ vt) = 0 ∧ βc (baseQ vt) = pOf T vt + (fun l => Rsp.F l (wOf vt)) ∧
    ∀ q ∈ N, q none ≠ 0 →
      G.Pt (Complex.log (1 + q none)) (vc q) ∧
      wc q ∈ G.Kker T (Complex.log (1 + q none)) (vc q) ∧
      (∀ a, polarPt q (some a) =
        Zt T (Complex.log (1 + q none)) (G.y (Complex.log (1 + q none)) (vc q) + wc q) a) ∧
      ∀ i, G.nu (Complex.log (1 + q none)) (vc q) (wc q) i = q none * βc q i

/-- **piece (ii)**: the polar field `Y*`; only the orbit of `sℓ` carries its root near `s = 0` on the chart -/
def PolarIdent (MM : MatchedMinimum m₁ m₂ m₃) (S3 : S3Data MM.T) (ED : EigenData MM.T) (sℓ : Fin ED.n) : Prop :=
  ∀ G : FocalChart m₁ m₂ m₃, IsFocalChart MM.T S3.Rsp G → ChartSep G →
    ∃ Ys : Idx m₁ m₂ m₃ → R, PolyKernelField MM.T Ys ∧
    ∃ c : MvPolynomial (Idx m₁ m₂ m₃ ⊕ Fin 3) ℂ, c ≠ 0 ∧
      ∀ vt : Idx m₁ m₂ m₃ ⊕ Fin 3 → ℂ, MvPolynomial.eval vt c ≠ 0 → ‖wOf vt - G.v₀‖ < G.ρ →
        ∀ (N : Set (SV m₁ m₂ m₃ → ℂ)) (vc wc : (SV m₁ m₂ m₃ → ℂ) → Idx m₁ m₂ m₃ → ℂ)
          (βc : (SV m₁ m₂ m₃ → ℂ) → Fin 3 → ℂ), ChartData MM.T S3.Rsp G vt N vc wc βc →
          ∀ (u : Fin ED.n) (Q : Polynomial K) (D : R) (N₁ : Polynomial R), D ≠ 0 →
            Q.map (algebraMap K Kb) = ∏ u' ∈ orbitFinset ED u,
              (Polynomial.X - Polynomial.C (ED.lam u' (toBar fun a => algebraMap _ K (Ys a)))) →
            N₁.map (algebraMap _ K) = Polynomial.C (algebraMap _ K D) * Q →
            (∀ q ∈ N, q none ≠ 0 → ∀ i,
              (N₁.map (MvPolynomial.eval (polarPt q))).eval
                (betaF MM.T G (Complex.log (1 + q none)) (vc q) (wc q) i
                  fun a => MvPolynomial.eval (polarPt q) (Ys a)) = 0) →
            u ∈ orbitFinset ED sℓ

end S3.GPt
