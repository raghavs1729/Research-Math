import P.S3.Orbit15Main
import P.S3.ChartKernel
import P.S3.Graph16Poly

/-!
# S3/Graph16Stmt — B3.16 "An eigenform in the graph chart": the two statements

Source: w2-a6.tex (paper `campaigns/dense-core/wall/paper-large/parts/`), proof of
Proposition `prop:w2-planes`, first paragraph, l.983–1007.

* **Form 1** (`S3.O15.GraphInput`, Orbit15Main.lean, unchanged): for every `ED` with all `d ≥ 1` some index `sℓ`
  has `GraphPolar MM.T S3.Rsp ED sℓ`: `s λ_{sℓ}(Y') ≡ g` for every regular `Y'` in `H ⊗ Ω` with list sums
  `≡ r_l g`.
* **Form 2** (`GraphChart`, here): the pointwise chart form. In the polar coordinates `q = (s, v, t)` of the source
  (`z = 1 + s`, `x = π v + s t e`, `polarPt`), near a generic point `q₀ = (0, v₀, t₀)` there are holomorphic graph
  parameters `v' = vc q` and kernel vectors `w = wc q ∈ K_y` with `x = Z_t (y(t, v') + w)` (`t = log(1 + s)`,
  `Z_t = diag(e^{t b_a})`, full coordinates), `ν(w)` with nonzero entries, `ker L_t(y + w) = H₀ ⊕ ℂ w`, and at
  every such point off a proper algebraic subset, for every system of values `Lam` of the coefficients of the
  eigenforms at the point that satisfies all polynomial relations holding over `K̄` (`BranchVal`; the values of
  holomorphic branches as given by `Circle.S45.AlgBranchThm` are such), one index `s₀` of the Galois orbit of
  `sℓ` has `λ_{s₀}(Z_t (h₀ + c w)) = c` for `h₀ ∈ H₀`, `c ∈ ℂ`.
* `GraphInput2`: both, with the same `sℓ`.
-/

open MvPolynomial Matrix Circle S3 S3.PV Filter Topology

noncomputable section

namespace S3.G16

variable {m₁ m₂ m₃ : ℕ}

/-- the point `(z, x) = (1 + s, π v + s t e)` of `ℂ^{ZX}` with polar coordinates `q = (s, v, t) ∈ ℂ^{SV}` -/
def polarPt (q : SV m₁ m₂ m₃ → ℂ) : ZX m₁ m₂ m₃ → ℂ :=
  fun o => MvPolynomial.eval q (polarSubE (X o : MvPolynomial (ZX m₁ m₂ m₃) ℂ))

/-- the polar point over `(v, t)` at `s = 0` -/
def baseQ (vt : Idx m₁ m₂ m₃ ⊕ Fin 3 → ℂ) : SV m₁ m₂ m₃ → ℂ := fun o => Option.elim o 0 vt

/-- full coordinates `Z_t h = (e^{t b_a} h_a)_a` of a vector `h` in exponential coordinates -/
def Zt (T : Trio m₁ m₂ m₃) (t : ℂ) (h : Idx m₁ m₂ m₃ → ℂ) : Idx m₁ m₂ m₃ → ℂ :=
  fun a => Complex.exp (t * (T.startOf a : ℂ)) * h a

/-- the generic point `(z, x)` and the coefficients `λ_s(e_a)` of the eigenforms, in `K̄` -/
def eigVals {T : Trio m₁ m₂ m₃} (ED : EigenData T) :
    ZX m₁ m₂ m₃ ⊕ (Fin ED.n × Idx m₁ m₂ m₃) → Kbar m₁ m₂ m₃ :=
  Sum.elim (fun o => algebraMap (Kzx m₁ m₂ m₃) (Kbar m₁ m₂ m₃) (genPt o))
    (fun sa => ED.lam sa.1 (fun b => if sa.2 = b then 1 else 0))

/-- **values of the eigenform coefficients at a point**: `Lam s a` at `p` satisfy every polynomial relation
between `(z, x)` and the `λ_s(e_a)` that holds in `K̄` -/
def BranchVal {T : Trio m₁ m₂ m₃} (ED : EigenData T) (p : ZX m₁ m₂ m₃ → ℂ)
    (Lam : Fin ED.n → Idx m₁ m₂ m₃ → ℂ) : Prop :=
  ∀ P : MvPolynomial (ZX m₁ m₂ m₃ ⊕ (Fin ED.n × Idx m₁ m₂ m₃)) ℂ,
    MvPolynomial.aeval (eigVals ED) P = 0 →
      MvPolynomial.eval (Sum.elim p (fun sa => Lam sa.1 sa.2)) P = 0

/-- the separation hypothesis on a chart (B3.4, as in `S3.normalMaps_generic`) -/
def ChartSep (G : FocalChart m₁ m₂ m₃) : Prop :=
  ∀ t v v' (l : Fin 3), v ∈ (zeroSum : Submodule ℂ (Idx m₁ m₂ m₃ → ℂ)) →
    v' ∈ (zeroSum : Submodule ℂ (Idx m₁ m₂ m₃ → ℂ)) →
    (∀ a, listOf a = l → v a = v' a) → G.p t v l = G.p t v' l

/-- **B3.16, chart form** (Form 2): see the module docstring -/
def GraphChart (MM : MatchedMinimum m₁ m₂ m₃) (S3 : S3Data MM.T) (ED : EigenData MM.T) (sℓ : Fin ED.n) :
    Prop :=
  ∀ G : FocalChart m₁ m₂ m₃, IsFocalChart MM.T S3.Rsp G → ChartSep G →
  ∃ cZ : MvPolynomial (ZX m₁ m₂ m₃) ℂ, cZ ≠ 0 ∧
  ∃ c : MvPolynomial (Idx m₁ m₂ m₃ ⊕ Fin 3) ℂ, c ≠ 0 ∧
    ∀ vt : Idx m₁ m₂ m₃ ⊕ Fin 3 → ℂ, MvPolynomial.eval vt c ≠ 0 →
      ‖projE' (fun a => vt (Sum.inl a)) - G.v₀‖ < G.ρ →
      ∃ N ∈ 𝓝 (baseQ vt), ∃ vc wc : (SV m₁ m₂ m₃ → ℂ) → Idx m₁ m₂ m₃ → ℂ,
        DifferentiableOn ℂ vc N ∧ DifferentiableOn ℂ wc N ∧
        vc (baseQ vt) = projE' (fun a => vt (Sum.inl a)) ∧ wc (baseQ vt) = 0 ∧
        ∀ q ∈ N, q none ≠ 0 →
          G.Pt (Complex.log (1 + q none)) (vc q) ∧
          wc q ∈ G.Kker MM.T (Complex.log (1 + q none)) (vc q) ∧
          (∀ a, polarPt q (some a) =
            Zt MM.T (Complex.log (1 + q none)) (G.y (Complex.log (1 + q none)) (vc q) + wc q) a) ∧
          (∀ i, G.nu (Complex.log (1 + q none)) (vc q) (wc q) i ≠ 0) ∧
          (∀ h, MM.T.Lt (Complex.log (1 + q none)) (G.y (Complex.log (1 + q none)) (vc q) + wc q) *ᵥ h = 0 ↔
            ∃ h₀ ∈ G.H0 MM.T (Complex.log (1 + q none)) (vc q), ∃ c : ℂ, h = h₀ + c • wc q) ∧
          (MvPolynomial.eval (polarPt q) cZ ≠ 0 → ∀ Lam, BranchVal ED (polarPt q) Lam →
            ∃ s₀ ∈ O15.orbitSet ED sℓ, ∀ h₀ ∈ G.H0 MM.T (Complex.log (1 + q none)) (vc q), ∀ c : ℂ,
              ∑ a, Lam s₀ a * Zt MM.T (Complex.log (1 + q none)) (h₀ + c • wc q) a = c)

/-- **B3.16, both forms with the same index** -/
def GraphInput2 : Prop :=
  ∀ {m₁ m₂ m₃ : ℕ} (MM : MatchedMinimum m₁ m₂ m₃) (S3 : S3Data MM.T) (ED : EigenData MM.T),
    (∀ s, 1 ≤ ED.d s) → ∃ sℓ, O15.GraphPolar MM.T S3.Rsp ED sℓ ∧ GraphChart MM S3 ED sℓ

theorem graphInput_of_two (h : GraphInput2) : O15.GraphInput := by
  intro m₁ m₂ m₃ MM S3 ED hd
  obtain ⟨sℓ, h1, -⟩ := h MM S3 ED hd
  exact ⟨sℓ, h1⟩

/-! ## corrected Form 2 (Statement finding on `GraphChart`)

`GraphChart` (first version) asks `vc (baseQ vt) = projE' v`; at `s = 0` the polar point is
`x = π v` (`π v = v − u(v) e`, the projection `wOf`), and the graph parameter there is `π v`, not `projE' v`
(they differ unless `u(v) = 0`): that clause is false. Corrected in `GraphChartC`: `vc (baseQ vt) = wOf vt`
(and the radius condition on `wOf vt`). Also the kernel equality `ker L_t(y + w) = H₀ ⊕ ℂ w` is asked only off the
proper algebraic set `cZ = 0` (maximal rank of `ω` at the point), like the eigenform clause. -/

/-- **B3.16, chart form, corrected** -/
def GraphChartC (MM : MatchedMinimum m₁ m₂ m₃) (S3 : S3Data MM.T) (ED : EigenData MM.T) (sℓ : Fin ED.n) :
    Prop :=
  ∀ G : FocalChart m₁ m₂ m₃, IsFocalChart MM.T S3.Rsp G → ChartSep G →
  ∃ cZ : MvPolynomial (ZX m₁ m₂ m₃) ℂ, cZ ≠ 0 ∧
  ∃ c : MvPolynomial (Idx m₁ m₂ m₃ ⊕ Fin 3) ℂ, c ≠ 0 ∧
    ∀ vt : Idx m₁ m₂ m₃ ⊕ Fin 3 → ℂ, MvPolynomial.eval vt c ≠ 0 → ‖wOf vt - G.v₀‖ < G.ρ →
      ∃ N ∈ 𝓝 (baseQ vt), ∃ vc wc : (SV m₁ m₂ m₃ → ℂ) → Idx m₁ m₂ m₃ → ℂ,
        DifferentiableOn ℂ vc N ∧ DifferentiableOn ℂ wc N ∧
        vc (baseQ vt) = wOf vt ∧ wc (baseQ vt) = 0 ∧
        ∀ q ∈ N, q none ≠ 0 →
          G.Pt (Complex.log (1 + q none)) (vc q) ∧
          wc q ∈ G.Kker MM.T (Complex.log (1 + q none)) (vc q) ∧
          (∀ a, polarPt q (some a) =
            Zt MM.T (Complex.log (1 + q none)) (G.y (Complex.log (1 + q none)) (vc q) + wc q) a) ∧
          (∀ i, G.nu (Complex.log (1 + q none)) (vc q) (wc q) i ≠ 0) ∧
          (MvPolynomial.eval (polarPt q) cZ ≠ 0 →
            (∀ h, MM.T.Lt (Complex.log (1 + q none)) (G.y (Complex.log (1 + q none)) (vc q) + wc q) *ᵥ h = 0 ↔
              ∃ h₀ ∈ G.H0 MM.T (Complex.log (1 + q none)) (vc q), ∃ c : ℂ, h = h₀ + c • wc q) ∧
            ∀ Lam, BranchVal ED (polarPt q) Lam →
              ∃ s₀ ∈ O15.orbitSet ED sℓ, ∀ h₀ ∈ G.H0 MM.T (Complex.log (1 + q none)) (vc q), ∀ c : ℂ,
                ∑ a, Lam s₀ a * Zt MM.T (Complex.log (1 + q none)) (h₀ + c • wc q) a = c)

/-- **B3.16, both forms with the same index (corrected chart form)** -/
def GraphInput2C : Prop :=
  ∀ {m₁ m₂ m₃ : ℕ} (MM : MatchedMinimum m₁ m₂ m₃) (S3 : S3Data MM.T) (ED : EigenData MM.T),
    (∀ s, 1 ≤ ED.d s) → ∃ sℓ, O15.GraphPolar MM.T S3.Rsp ED sℓ ∧ GraphChartC MM S3 ED sℓ

/-- **the chart near `s = 0`** (analytic input, no eigen-data): in polar coordinates near a generic `(0, v₀, t₀)`,
holomorphic graph parameter `vc` and kernel vector `wc ∈ K_y` with `x = Z_t (y + w)`, and `ν(w) = s β` with `β`
continuous, `β(0, v₀, t₀) = r(v₀, t₀) = p + F(πv₀)` (w2-a6 l.988–992: "`b = ν w = s r + O(s²)`"). -/
def ChartNearZero (T : Trio m₁ m₂ m₃) (Rsp : SeparatedResponse m₁ m₂ m₃) (G : FocalChart m₁ m₂ m₃) : Prop :=
  ∃ c : MvPolynomial (Idx m₁ m₂ m₃ ⊕ Fin 3) ℂ, c ≠ 0 ∧
    ∀ vt : Idx m₁ m₂ m₃ ⊕ Fin 3 → ℂ, MvPolynomial.eval vt c ≠ 0 → ‖wOf vt - G.v₀‖ < G.ρ →
      ∃ N ∈ 𝓝 (baseQ vt), ∃ vc wc : (SV m₁ m₂ m₃ → ℂ) → Idx m₁ m₂ m₃ → ℂ, ∃ βc : (SV m₁ m₂ m₃ → ℂ) → Fin 3 → ℂ,
        DifferentiableOn ℂ vc N ∧ DifferentiableOn ℂ wc N ∧ ContinuousOn βc N ∧
        vc (baseQ vt) = wOf vt ∧ wc (baseQ vt) = 0 ∧ βc (baseQ vt) = pOf T vt + (fun l => Rsp.F l (wOf vt)) ∧
        ∀ q ∈ N, q none ≠ 0 →
          G.Pt (Complex.log (1 + q none)) (vc q) ∧
          wc q ∈ G.Kker T (Complex.log (1 + q none)) (vc q) ∧
          (∀ a, polarPt q (some a) =
            Zt T (Complex.log (1 + q none)) (G.y (Complex.log (1 + q none)) (vc q) + wc q) a) ∧
          ∀ i, G.nu (Complex.log (1 + q none)) (vc q) (wc q) i = q none * βc q i

/-! ## the right inverse at fixed `s` (requested by the local chart; same index, extra clause)

`RightInvAt N vc`: at every `q ∈ N` with `s ≠ 0`, the graph parameter `vc` has a holomorphic right inverse in the
directions of `E = {listSum = 0}` at fixed `s`: for `v'` near `vc q` in `E` a point `q'(v') ∈ N` with the same `s`,
`q'(vc q) = q` and `vc (q'(v')) = v'`. (True for `N` small: at `s = 0`, `vc = wOf`, a linear surjection onto `E`.) -/

/-- holomorphic right inverse of `vc` at fixed `s` -/
def RightInvAt (N : Set (SV m₁ m₂ m₃ → ℂ)) (vc : (SV m₁ m₂ m₃ → ℂ) → Idx m₁ m₂ m₃ → ℂ) : Prop :=
  ∀ q ∈ N, q none ≠ 0 → ∃ ε > 0, ∃ q' : (Idx m₁ m₂ m₃ → ℂ) → SV m₁ m₂ m₃ → ℂ,
    DifferentiableOn ℂ q' (Metric.ball (vc q) ε) ∧ q' (vc q) = q ∧
    ∀ v' ∈ Metric.ball (vc q) ε, (∀ l, listSum l v' = 0) → q' v' ∈ N ∧ q' v' none = q none ∧ vc (q' v') = v'

/-- **`ChartNearZero` with the right inverse at fixed `s`** -/
def ChartNearZeroR (T : Trio m₁ m₂ m₃) (Rsp : SeparatedResponse m₁ m₂ m₃) (G : FocalChart m₁ m₂ m₃) : Prop :=
  ∃ c : MvPolynomial (Idx m₁ m₂ m₃ ⊕ Fin 3) ℂ, c ≠ 0 ∧
    ∀ vt : Idx m₁ m₂ m₃ ⊕ Fin 3 → ℂ, MvPolynomial.eval vt c ≠ 0 → ‖wOf vt - G.v₀‖ < G.ρ →
      ∃ N ∈ 𝓝 (baseQ vt), ∃ vc wc : (SV m₁ m₂ m₃ → ℂ) → Idx m₁ m₂ m₃ → ℂ, ∃ βc : (SV m₁ m₂ m₃ → ℂ) → Fin 3 → ℂ,
        DifferentiableOn ℂ vc N ∧ DifferentiableOn ℂ wc N ∧ ContinuousOn βc N ∧
        vc (baseQ vt) = wOf vt ∧ wc (baseQ vt) = 0 ∧ βc (baseQ vt) = pOf T vt + (fun l => Rsp.F l (wOf vt)) ∧
        RightInvAt N vc ∧
        ∀ q ∈ N, q none ≠ 0 →
          G.Pt (Complex.log (1 + q none)) (vc q) ∧
          wc q ∈ G.Kker T (Complex.log (1 + q none)) (vc q) ∧
          (∀ a, polarPt q (some a) =
            Zt T (Complex.log (1 + q none)) (G.y (Complex.log (1 + q none)) (vc q) + wc q) a) ∧
          ∀ i, G.nu (Complex.log (1 + q none)) (vc q) (wc q) i = q none * βc q i

theorem ChartNearZeroR.toChartNearZero {T : Trio m₁ m₂ m₃} {Rsp : SeparatedResponse m₁ m₂ m₃}
    {G : FocalChart m₁ m₂ m₃} (h : ChartNearZeroR T Rsp G) : ChartNearZero T Rsp G := by
  obtain ⟨c, hc, h⟩ := h
  refine ⟨c, hc, fun vt hvt hρ => ?_⟩
  obtain ⟨N, hN, vc, wc, βc, h1, h2, h3, h4, h5, h6, -, h7⟩ := h vt hvt hρ
  exact ⟨N, hN, vc, wc, βc, h1, h2, h3, h4, h5, h6, h7⟩

/-- **B3.16, chart form, corrected, with the right inverse at fixed `s`** -/
def GraphChartCR (MM : MatchedMinimum m₁ m₂ m₃) (S3 : S3Data MM.T) (ED : EigenData MM.T) (sℓ : Fin ED.n) :
    Prop :=
  ∀ G : FocalChart m₁ m₂ m₃, IsFocalChart MM.T S3.Rsp G → ChartSep G →
  ∃ cZ : MvPolynomial (ZX m₁ m₂ m₃) ℂ, cZ ≠ 0 ∧
  ∃ c : MvPolynomial (Idx m₁ m₂ m₃ ⊕ Fin 3) ℂ, c ≠ 0 ∧
    ∀ vt : Idx m₁ m₂ m₃ ⊕ Fin 3 → ℂ, MvPolynomial.eval vt c ≠ 0 → ‖wOf vt - G.v₀‖ < G.ρ →
      ∃ N ∈ 𝓝 (baseQ vt), ∃ vc wc : (SV m₁ m₂ m₃ → ℂ) → Idx m₁ m₂ m₃ → ℂ,
        DifferentiableOn ℂ vc N ∧ DifferentiableOn ℂ wc N ∧
        vc (baseQ vt) = wOf vt ∧ wc (baseQ vt) = 0 ∧ RightInvAt N vc ∧
        ∀ q ∈ N, q none ≠ 0 →
          G.Pt (Complex.log (1 + q none)) (vc q) ∧
          wc q ∈ G.Kker MM.T (Complex.log (1 + q none)) (vc q) ∧
          (∀ a, polarPt q (some a) =
            Zt MM.T (Complex.log (1 + q none)) (G.y (Complex.log (1 + q none)) (vc q) + wc q) a) ∧
          (∀ i, G.nu (Complex.log (1 + q none)) (vc q) (wc q) i ≠ 0) ∧
          (MvPolynomial.eval (polarPt q) cZ ≠ 0 →
            (∀ h, MM.T.Lt (Complex.log (1 + q none)) (G.y (Complex.log (1 + q none)) (vc q) + wc q) *ᵥ h = 0 ↔
              ∃ h₀ ∈ G.H0 MM.T (Complex.log (1 + q none)) (vc q), ∃ c : ℂ, h = h₀ + c • wc q) ∧
            ∀ Lam, BranchVal ED (polarPt q) Lam →
              ∃ s₀ ∈ O15.orbitSet ED sℓ, ∀ h₀ ∈ G.H0 MM.T (Complex.log (1 + q none)) (vc q), ∀ c : ℂ,
                ∑ a, Lam s₀ a * Zt MM.T (Complex.log (1 + q none)) (h₀ + c • wc q) a = c)

theorem GraphChartCR.toGraphChartC {MM : MatchedMinimum m₁ m₂ m₃} {S3 : S3Data MM.T} {ED : EigenData MM.T}
    {sℓ : Fin ED.n} (h : GraphChartCR MM S3 ED sℓ) : GraphChartC MM S3 ED sℓ := by
  intro G hG hS
  obtain ⟨cZ, hcZ, c, hc, h⟩ := h G hG hS
  refine ⟨cZ, hcZ, c, hc, fun vt hvt hρ => ?_⟩
  obtain ⟨N, hN, vc, wc, h1, h2, h3, h4, -, h5⟩ := h vt hvt hρ
  exact ⟨N, hN, vc, wc, h1, h2, h3, h4, h5⟩

/-- **B3.16, both forms with the same index, with the right inverse** -/
def GraphInput2CR : Prop :=
  ∀ {m₁ m₂ m₃ : ℕ} (MM : MatchedMinimum m₁ m₂ m₃) (S3 : S3Data MM.T) (ED : EigenData MM.T),
    (∀ s, 1 ≤ ED.d s) → ∃ sℓ, O15.GraphPolar MM.T S3.Rsp ED sℓ ∧ GraphChartCR MM S3 ED sℓ

end S3.G16
