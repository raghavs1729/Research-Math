import P.S45.CISpec
import P.S45.Iso3Stmt
import P.S45.Iso3Pre
import P.S45.Iso3LoopB

/-!
# S45/CIActDefs — gap_Act (Theorem A, prop:w2-tri (iii) at chart points): the frozen statements of its pieces

Definitions only. Activity predicate: `Iso3.Act ED sℓ F a` (the joint space is zero, or its eigenform
`PairForm` is the value `Lam s` of a member of `orbitSet ED sℓ` for a system of values `Lam` at `chartPt a`), so that
the proved clauses apply: `Iso3.plane_of` (plane), `Iso3.two_at` (two, pointwise), `Iso3.loop_of` (loop, from
`PathBranch` — `pathBranch` — `PtDistinct`, `PtComplete`, all proved).

Pieces (in the frame `MM, S3d, ED`):
* (A4) `ActPlanePiece` — `OrbitScalar ∧ OrbitLines` for every graph eigenform `sℓ` and every focal separated
  chart (`w2-a7.tex` l.253–264; prop:w2-orbit `d_λ = 1`, prop:w2-planes (a)). Owner: the generic point (the orbit points reduced
  `OrbitScalarInput` to `PtMultInput` + orbit15 inputs and `OrbitLinesInput` to `OrbitLinesGenInput`).
* (A5) `ActTwoPiece` — `OrbitFieldsPt ED s` for every `s ∈ Δ` (prop:w2-orbit at points, `w2-a7.tex`
  l.221–223, 239–245). PROVED from `IsPositiveActive` (`CIActTwo.actTwo_of_posActive`).
* (A6) the loop: no open piece (`Iso3.loop_of` + `pathBranch`, `w2-a7.tex` l.227–243).
* (v) `ActCoverPiece` — at every point `p` of a `CoverSpec` (the output of `chartSpec_circle` with `Sp.V` off a given
  `cZ ≠ 0`): `PtFacts`, `ChartTriFacts` at `(tt p, vv p)` and a nonempty open `Ω` of `a` whose `a₁`-circles are
  `GoodA` for `cZ`, with at every `a ∈ Ω` a system of values `Lam` at `chartPt a` for which some member of the orbit
  is the distinguished form `ℓ(h₀ + βw_a) = β` (`w2-a7.tex` l.198–212, 227–236 (1)–(3); `ℓ ∈ Δ` at the points of the
  chart: `ChartOpen.hval`).

Why at cover points and not on generic sub-charts (the skeleton's `gap_Act`): the conditions `𝒵` are generic only in
the analytic sense in `(z, y)` (`w2-a7.tex` l.233–236), which does not give the `OnGenericSub` shape;
`HC_of_cover_active` (the only consumer) needs `ChartActive` at the cover points only.
-/

open Module Matrix

noncomputable section

namespace Circle

namespace S45

variable {m₁ m₂ m₃ : ℕ}

/-- **the data of `exists_ptData` inside `specAlg f`** (the hypotheses of `ptJoint_facts_of_hom`) -/
structure ActPtData {T : Trio m₁ m₂ m₃} (ED : EigenData T) {k : ℕ} (f : Fin k → Kbar m₁ m₂ m₃) where
  hzi : (zF (Kbar m₁ m₂ m₃) T)⁻¹ ∈ specAlg f
  hlam : ∀ t a, ED.lam t (fun b => if a = b then 1 else 0) ∈ specAlg f
  rt : Fin ED.n → ℕ
  b : ∀ t, Fin (rt t) → Idx m₁ m₂ m₃ → Kbar m₁ m₂ m₃
  hb : ∀ t j a, b t j a ∈ specAlg f
  hbK : ∀ t j, b t j ∈ jointSpace (Kbar m₁ m₂ m₃) T (ED.lam t)
  hbsp : ∀ t, jointSpace (Kbar m₁ m₂ m₃) T (ED.lam t) ≤ Submodule.span (Kbar m₁ m₂ m₃) (Set.range (b t))
  hbm : ∀ t, ∃ e : Fin (rt t) → Idx m₁ m₂ m₃, (Matrix.of fun i j => b t i (e j)).det ≠ 0 ∧
    (Matrix.of fun i j => b t i (e j)).det⁻¹ ∈ specAlg f
  r₀ : ℕ
  hk : Fin r₀ → Idx m₁ m₂ m₃ → Kbar m₁ m₂ m₃
  hkm : ∀ j a, hk j a ∈ specAlg f
  hkK : ∀ j, hk j ∈ kerF (Kbar m₁ m₂ m₃) T
  hksp : kerF (Kbar m₁ m₂ m₃) T ≤ Submodule.span (Kbar m₁ m₂ m₃) (Set.range hk)
  hkmin : ∃ e : Fin r₀ → Idx m₁ m₂ m₃, (Matrix.of fun i j => hk i (e j)).det ≠ 0 ∧
    (Matrix.of fun i j => hk i (e j)).det⁻¹ ∈ specAlg f
  A : Fin r₀ → Matrix (Idx m₁ m₂ m₃) (Idx m₁ m₂ m₃) (Kbar m₁ m₂ m₃)
  hA : ∀ j i l, A j i l ∈ specAlg f
  hArep : ∀ j, RepresentsF (Kbar m₁ m₂ m₃) T (hk j) (Matrix.toLin' (A j))
  hω : ∃ e₁ e₂ : Fin (contract (T.tauZ (zF (Kbar m₁ m₂ m₃) T)) (xF (Kbar m₁ m₂ m₃) T)).rank → Idx m₁ m₂ m₃,
    ((contract (T.tauZ (zF (Kbar m₁ m₂ m₃) T)) (xF (Kbar m₁ m₂ m₃) T)).submatrix e₁ e₂).det ≠ 0 ∧
    ((contract (T.tauZ (zF (Kbar m₁ m₂ m₃) T)) (xF (Kbar m₁ m₂ m₃) T)).submatrix e₁ e₂).det⁻¹ ∈ specAlg f
  hdist : ∀ s s', s ≠ s' → ∃ j, ED.lam s (hk j) ≠ ED.lam s' (hk j) ∧
    (ED.lam s (hk j) - ED.lam s' (hk j))⁻¹ ∈ specAlg f
  htop : ⨆ s, jointSpace (Kbar m₁ m₂ m₃) T (ED.lam s) = ⊤

/-- `ChartTriFacts` at a chart point, for some lifts -/
def ChartTriG (G : FocalChart m₁ m₂ m₃) (T : Trio m₁ m₂ m₃) (t : ℂ) (v : Idx m₁ m₂ m₃ → ℂ) : Prop :=
  ∃ (ρ : ℂ) (vs : Fin 3 → Idx m₁ m₂ m₃ → ℂ) (A : Fin 3 → Module.End ℂ (Idx m₁ m₂ m₃ → ℂ)),
    ChartTriFacts G T t v ρ vs A

/-- the pointwise property `Φ` of the chart of `chartSpec_circle` (with `Ψ = ChartTriG`) -/
def CovPhi (G : FocalChart m₁ m₂ m₃) (T : Trio m₁ m₂ m₃) (t : ℂ) (v : Idx m₁ m₂ m₃ → ℂ) : Prop :=
  ((∃ ρ, PtFacts G T t v ρ) ∧ HessPt G T t v) ∧ ChartTriG G T t v

variable (MM : MatchedMinimum m₁ m₂ m₃) (S3d : S3Data MM.T) (ED : EigenData MM.T)

/-- **the outputs of `chartSpec_circle`** (with `Ψ = ChartTriG` and the specialization off `cZ G sℓ' = 0`), bundled with
the chart `C` itself -/
structure CoverSpec (cZ : FocalChart m₁ m₂ m₃ → Fin ED.n → MvPolynomial (ZX m₁ m₂ m₃) ℂ)
    (Dx : Idx m₁ m₂ m₃ → Derivation ℂ (Kbar m₁ m₂ m₃) (Kbar m₁ m₂ m₃)) where
  G : FocalChart m₁ m₂ m₃
  hG : IsFocalChart MM.T S3d.Rsp G
  hsep : S3.Sep G
  sℓ' : Fin ED.n
  s₀ : Fin ED.n
  hP : _root_.S3.O15.GraphPolar MM.T S3d.Rsp ED sℓ'
  hs₀ : s₀ ∈ _root_.S3.O15.orbitSet ED sℓ'
  e : Fin 3 → Idx m₁ m₂ m₃
  he : ∀ i, listOf (e i) = i
  C : ChartOpen MM.T G e ED (_root_.S3.O15.orbitSet ED sℓ') (CovPhi G MM.T)
  htt : ∀ p ∈ C.U, ∀ q ∈ C.U, p none = q none → C.tt p = C.tt q
  hsec : ∀ p ∈ C.U, ∃ ε > 0, ∃ P' : (Idx m₁ m₂ m₃ → ℂ) → (ZX m₁ m₂ m₃ → ℂ),
    DifferentiableOn ℂ P' (Metric.ball (C.vv p) ε) ∧ P' (C.vv p) = p ∧
    ∀ v' ∈ Metric.ball (C.vv p) ε, (∀ l, listSum l v' = 0) →
      P' v' ∈ C.U ∧ P' v' none = p none ∧ C.vv (P' v') = v'
  hls : ∀ p ∈ C.U, ∀ l, listSum l (C.vv p) = 0
  k : ℕ
  f : Fin k → Kbar m₁ m₂ m₃
  Sp : Spec f
  hV : Sp.V ⊆ C.U
  hoff : ∀ q ∈ Sp.V, MvPolynomial.eval q (cZ G sℓ') ≠ 0
  hcl : DxClosed f Dx
  hSD : SpecDeriv Sp Dx
  D : ActPtData ED f
  hci : ∀ i j j', (tauF (Kbar m₁ m₂ m₃) MM.T (D.b s₀ j) (D.b s₀ j') (Pi.single (e i) 1))⁻¹ ∈ specAlg f
  hKW : ∀ p ∈ Sp.V, Sp.KptF (D.b s₀) (D.hb s₀) p =
    (LinearMap.ker (MM.T.Lt (C.tt p) (G.y (C.tt p) (C.vv p))).mulVecLin).map (scl MM.T (C.tt p))
  HSub : PtSub MM.T e Sp.V (Sp.KptF (D.b s₀) (D.hb s₀))
  HLog : PtLog MM.T e Sp.V (Sp.KptF (D.b s₀) (D.hb s₀))
  J : PtJointData MM.T Sp.V (fun t => Sp.KptF (D.b t) (D.hb t))

/-- **(A4) planes and lines** (`w2-a7.tex` l.253–258, 260–264): `OrbitScalar` and `OrbitLines` for every
graph eigenform and every focal separated chart -/
def ActPlanePiece : Prop :=
  ∀ sℓ, _root_.S3.O15.GraphPolar MM.T S3d.Rsp ED sℓ → ∀ G : FocalChart m₁ m₂ m₃, IsFocalChart MM.T S3d.Rsp G →
    _root_.S3.G16.ChartSep G → Iso3.OrbitScalar ED sℓ G ∧ Iso3.OrbitLines ED sℓ G

/-- **(A5) the orbit fields at points** (`w2-a7.tex` l.221–223, 239–245; prop:w2-orbit): `OrbitFieldsPt` for
every member of `Δ` -/
def ActTwoPiece (Δ : Finset (Fin ED.n)) : Prop :=
  ∀ s ∈ Δ, Iso3.OrbitFieldsPt ED s

/-- **(v) the assembly at the cover points** (`w2-a7.tex` l.198–212, 227–236): for every choice `cZ G sℓ ≠ 0` and
every `CoverSpec` off `cZ G sℓ'` (its own chart and graph eigenform), at every point `p` of the specialization: `PtFacts`, `ChartTriFacts` at `(tt p, vv p)`, and a
nonempty open `Ω` whose `a₁`-circles are `GoodA` for `cZ`, with at every `a ∈ Ω` a system of values at `chartPt a`
in which a member of the orbit is the distinguished form `ℓ(h₀ + βw_a) = β` -/
def ActCoverPiece : Prop :=
  ∀ (cZ : FocalChart m₁ m₂ m₃ → Fin ED.n → MvPolynomial (ZX m₁ m₂ m₃) ℂ), (∀ G sℓ, cZ G sℓ ≠ 0) →
  ∀ (Dx : Idx m₁ m₂ m₃ → Derivation ℂ (Kbar m₁ m₂ m₃) (Kbar m₁ m₂ m₃)) (C : CoverSpec MM S3d ED cZ Dx),
  ∀ p ∈ C.Sp.V,
    ∃ (ρ : ℂ) (vs : Fin 3 → Idx m₁ m₂ m₃ → ℂ) (A : Fin 3 → Module.End ℂ (Idx m₁ m₂ m₃ → ℂ)),
      PtFacts C.G MM.T (C.C.tt p) (C.C.vv p) ρ ∧
      ∃ (F : ChartTriFacts C.G MM.T (C.C.tt p) (C.C.vv p) ρ vs A) (Ω : Set (Fin 3 → ℂ)),
        IsOpen Ω ∧ Ω.Nonempty ∧ (∀ a ∈ Ω, ∀ θ ∈ Set.Icc (0 : ℝ) 1, Iso3.GoodA F (cZ C.G C.sℓ') (Iso3.rot θ a)) ∧
        ∀ a ∈ Ω, ∃ Lam, S3.G16.BranchVal ED (Iso3.chartPt C.G MM.T (C.C.tt p) (C.C.vv p) vs a) Lam ∧
          ∃ s₀ ∈ _root_.S3.O15.orbitSet ED C.sℓ', ∀ h₀ ∈ C.G.H0 MM.T (C.C.tt p) (C.C.vv p), ∀ β : ℂ,
            ∑ i, Lam s₀ i * S3.G16.Zt MM.T (C.C.tt p) (h₀ + β • Iso3.wOf vs a) i = β

/-- **gap_Act at the cover points, in pieces**: (A4), (A5), (v) -/
def ActPieces (Δ : Finset (Fin ED.n)) : Prop :=
  ActPlanePiece MM S3d ED ∧ ActTwoPiece MM ED Δ ∧ ActCoverPiece MM S3d ED

end S45

end Circle
