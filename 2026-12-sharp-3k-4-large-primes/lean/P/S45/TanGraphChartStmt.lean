import P.S45.TanGraphStmt
import P.Circle.ChartStatements

/-!
# S45/TanGraphChartStmt — the named inputs of `ChartGInput`

`ChartGInput` (TanGraphStmt.lean) is to be derived (TanGraphChart.lean) from two named inputs and the
specialization of the algebraic eigenforms to points (`AlgBranchThm`, proved):

* `ChartBase MM S3` (**section 3**, analytic): inside any open set of chart parameters `(t, v)` that contains a chart
  point of `S3.G`, there is the affine chart of `ℓ`: parameters `b ∈ B ⊆ ℂ^p` (open, nonempty) mapped continuously to
  chart points `(t(b), v(b))`, continuous lifts `h_j(b) ∈ K = ker L_t(y)` with `ν(h_j(b)) = e_j`, and the chart
  `Ψ(b, c) = (e^t, e^{tb}(y + Σ_j c_j h_j))` is open on `B × ball(0, r)`.
  Paper: w2-a7.tex l.535–536 ("the chart `x = y + Σ_j c_j h_j` (graph variables and `c` as holomorphic coordinates, `z`
  allowed to vary)"); w2-a7.tex l.398–399 (lifts `h_i ∈ K_y` of the unit vectors under `ν`); w2-a7.tex l.204–205
  ("`Ψ : (z, y, a) ↦ (z, y + w)` is a local coordinate change near `a = 0`"); w2-a6.tex `lem:w2-normal`,
  `eq:w2-detrho` (`ν : K → ℂ³` onto).
* `GraphEigenAll MM S3 ED Δ` (**B3.16 at points**, in a decomposition-free form): near some chart point, for every
  decomposition `x = e^{tb}(y + w)` (`y` a graph point, `w ∈ K_y` small, `ν(w)_i ≠ 0`), off a proper algebraic
  subset of `(z, x)`, and for every system `Lam` of values at `x` of the coefficients of the eigenforms compatible
  with all relations over `K̄` (`BranchVal`), some `s₀ ∈ Δ` has `Lam_{s₀}(e^{tb} y) = 0`, and it is the only `s` with
  `d_s ≥ 1` with this property.
  Paper: w2-a6.tex l.983–1007 (`prop:w2-planes`, "An eigenform in the graph chart": `ℓ(g) = c` for
  `g = h₀ + c w`, so `ℓ(y) = 0`), `prop:w2-orbit` (`ℓ ∈ Δ`); w2-a7.tex l.190–193 (`prop:w2-tri` (iii):
  every other joint eigenform has `λ(y) = 1/(1 + μ) ≠ 0`, "`λ ≠ ℓ` as `λ(y) ≠ 0 = ℓ(y)`").
  **Why not `S3.G16.GraphChart` as is**: there the decomposition `x = Z_t(y(t, vc q) + wc q)` is fixed by its
  own (unspecified) holomorphic `vc, wc`; the decompositions of one point `x` (graph point `y`, `w ∈ K_y`) form a
  family of dimension `h`, and that the eigenform does not depend on the choice is an extra fact. The form here
  quantifies over every decomposition; it implies the eigenform clause of `GraphChart` at the points it covers.

`BranchVal` is the definition (`S3.G16.BranchVal`, Graph16Stmt.lean), copied word for
word.
-/

open MvPolynomial Filter Topology

noncomputable section

namespace Circle

namespace S45

namespace TG

variable {m₁ m₂ m₃ : ℕ}

/-- full coordinates `e^{tb} h` of a vector `h` in exponential coordinates (`= S3.G16.Zt`) -/
def zt (T : Trio m₁ m₂ m₃) (t : ℂ) (h : Idx m₁ m₂ m₃ → ℂ) : Idx m₁ m₂ m₃ → ℂ :=
  fun a => Complex.exp (t * (T.startOf a : ℂ)) * h a

/-- the generic point `(z, x)` and the coefficients `λ_s(e_a)` of the eigenforms, in `K̄` (`= S3.G16.eigVals`) -/
def eigVals {T : Trio m₁ m₂ m₃} (ED : EigenData T) :
    ZX m₁ m₂ m₃ ⊕ (Fin ED.n × Idx m₁ m₂ m₃) → Kbar m₁ m₂ m₃ :=
  Sum.elim (fun o => algebraMap (Kzx m₁ m₂ m₃) (Kbar m₁ m₂ m₃) (genPt o))
    (fun sa => ED.lam sa.1 (fun b => if sa.2 = b then 1 else 0))

/-- values of the eigenform coefficients at a point (`= S3.G16.BranchVal`) -/
def BranchVal {T : Trio m₁ m₂ m₃} (ED : EigenData T) (p : ZX m₁ m₂ m₃ → ℂ)
    (Lam : Fin ED.n → Idx m₁ m₂ m₃ → ℂ) : Prop :=
  ∀ P : MvPolynomial (ZX m₁ m₂ m₃ ⊕ (Fin ED.n × Idx m₁ m₂ m₃)) ℂ,
    MvPolynomial.aeval (eigVals ED) P = 0 →
      MvPolynomial.eval (Sum.elim p (fun sa => Lam sa.1 sa.2)) P = 0

/-- the chart point `X b = (e^t, e^{tb} y(t, v))` -/
def Xc {p : ℕ} (G : FocalChart m₁ m₂ m₃) (T : Trio m₁ m₂ m₃) (tf : (Fin p → ℂ) → ℂ)
    (vf : (Fin p → ℂ) → Idx m₁ m₂ m₃ → ℂ) (b : Fin p → ℂ) : ZX m₁ m₂ m₃ → ℂ :=
  ptZX (Complex.exp (tf b), zt T (tf b) (G.y (tf b) (vf b)))

/-- the chart directions `W_j b = e^{tb} h_j(b)` -/
def Wc {p : ℕ} (T : Trio m₁ m₂ m₃) (tf : (Fin p → ℂ) → ℂ) (hf : Fin 3 → (Fin p → ℂ) → Idx m₁ m₂ m₃ → ℂ)
    (j : Fin 3) (b : Fin p → ℂ) : Idx m₁ m₂ m₃ → ℂ :=
  zt T (tf b) (hf j b)

/-- **named input (section 3)**: the affine chart of `ℓ` inside any open set of chart parameters -/
def ChartBase (MM : MatchedMinimum m₁ m₂ m₃) (S3 : S3Data MM.T) : Prop :=
  ∀ O : Set (ℂ × (Idx m₁ m₂ m₃ → ℂ)), IsOpen O → (∃ tv ∈ O, S3.G.Pt tv.1 tv.2) →
  ∃ (p : ℕ) (B : Set (Fin p → ℂ)) (r : ℝ) (tf : (Fin p → ℂ) → ℂ) (vf : (Fin p → ℂ) → Idx m₁ m₂ m₃ → ℂ)
    (hf : Fin 3 → (Fin p → ℂ) → Idx m₁ m₂ m₃ → ℂ),
    IsOpen B ∧ B.Nonempty ∧ 0 < r ∧ ContinuousOn tf B ∧ ContinuousOn vf B ∧ (∀ j, ContinuousOn (hf j) B) ∧
    (∀ b ∈ B, (tf b, vf b) ∈ O ∧ S3.G.Pt (tf b) (vf b) ∧
      ∀ j, hf j b ∈ S3.G.Kker MM.T (tf b) (vf b) ∧ S3.G.nu (tf b) (vf b) (hf j b) = Pi.single j 1) ∧
    ∀ u ∈ B ×ˢ Metric.ball (0 : Fin 3 → ℂ) r, ∀ O' ∈ 𝓝 u,
      chartMap (Xc S3.G MM.T tf vf) (Wc MM.T tf hf) '' O' ∈ 𝓝 (chartMap (Xc S3.G MM.T tf vf) (Wc MM.T tf hf) u)

/-- **named input (B3.16 at points, decomposition-free)** -/
def GraphEigenAll (MM : MatchedMinimum m₁ m₂ m₃) (S3 : S3Data MM.T) (ED : EigenData MM.T)
    (Δ : Finset (Fin ED.n)) : Prop :=
  ∃ O : Set (ℂ × (Idx m₁ m₂ m₃ → ℂ)), IsOpen O ∧ (∃ tv ∈ O, S3.G.Pt tv.1 tv.2) ∧ ∃ δ > (0 : ℝ),
    ∃ cZ : MvPolynomial (ZX m₁ m₂ m₃) ℂ, cZ ≠ 0 ∧
    ∀ t v, (t, v) ∈ O → S3.G.Pt t v → ∀ w ∈ S3.G.Kker MM.T t v, ‖w‖ < δ → (∀ i, S3.G.nu t v w i ≠ 0) →
      eval (ptZX (Complex.exp t, zt MM.T t (S3.G.y t v + w))) cZ ≠ 0 →
      ∀ Lam, BranchVal ED (ptZX (Complex.exp t, zt MM.T t (S3.G.y t v + w))) Lam →
        ∃ s₀ ∈ Δ, ∑ a, Lam s₀ a * zt MM.T t (S3.G.y t v) a = 0 ∧
          ∀ s, 1 ≤ ED.d s → ∑ a, Lam s a * zt MM.T t (S3.G.y t v) a = 0 → s = s₀

end TG

end S45

end Circle
