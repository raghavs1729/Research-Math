import P.S45.Chart4One

/-!
# S45/ChartOneDefs — exact statements for `ChartAtOne` (block (C) of the chart cut)

`ChartAtOne N` (`Chart4One`) asks for branches of `S_{s₀}/U` along a curve of the distinguished chart ending at a
generic point `(1, x₀)` of `{z = 1}`, tending to `1`. Here the two inputs it needs are written as exact statements.

* `ChartCont T G v₁ δ w` — **continuation of the lifts to `t = 0`** (w2-a6.tex l.163–166: "At `t = 0` we use instead
  `K₀ = ker M(0, v, −F(v))`, the limit of `K` … it varies holomorphically", and `lem:w2-normal` at `t = 0`,
  l.169–176, 186–187: `u` maps `K₀` onto `ℂ³`): three vectors `w_l(t, v)`, holomorphic in `(t, v)` on a product of
  balls around `(0, v₁)` **including `t = 0`**, in `K = ker L_t(y(t, v))` at the chart points of the sub-chart, with
  list sums `u(w_l(0, v)) = δ_l` (the lifts `v_l*` of the standard basis; at `t = 0` they are `ẽ_l` modulo `H_v`).
  Proved for generic `v₁` in `ChartOneCont` (from the Cramer kernel vectors `uz`, divided by their minor).
* `ChartCurveBranch T G f b hb` — **branch homomorphisms along the whole curve, identified with the chart**
  (input; B3.16 at points + block computation `prop:w2-tri` (iii) / "Nearby points of `K_y`", and continuation of
  branches along the curve, `PathBranch`): there is a nonzero polynomial `c₁` in `x` such that for every chart curve
  `s ↦ (e^s, e^{sb}(y(s, v) + k(s)))`, `k(s) ∈ K(s, v)` continuous on `[0, ε₀)`, whose end point `x₀ = v + k(0)` has
  `c₁(x₀) ≠ 0`, the subalgebra `specAlg f` has branch homomorphisms along the curve for small `s > 0` under which
  the values of `b` (a spanning family of `K_{s₀}` over `K̄`) span a space containing `e^{sb} K(s, v)`.

The vector `e^{sb} h` is `shiftV T s h` (`(e^{s b_a} h_a)_a`, `b_a` the lifted starts `T.startOf`).
-/

open MvPolynomial Filter Topology

noncomputable section

namespace Circle

namespace S45

variable {m₁ m₂ m₃ : ℕ}

/-- `e^{t b} h = (e^{t b_a} h_a)_a` -/
def shiftV (T : Trio m₁ m₂ m₃) (t : ℂ) (h : Idx m₁ m₂ m₃ → ℂ) : Idx m₁ m₂ m₃ → ℂ :=
  fun a => Complex.exp (t * (T.startOf a : ℂ)) * h a

/-- the list sums `u(h) ∈ ℂ³` -/
def lsums (h : Idx m₁ m₂ m₃ → ℂ) : Fin 3 → ℂ := fun i => listSum i h

/-- **continuation of the lifts to `t = 0`** (w2-a6.tex l.163–176, 186–187) -/
def ChartCont (T : Trio m₁ m₂ m₃) (G : FocalChart m₁ m₂ m₃) (v₁ : Idx m₁ m₂ m₃ → ℂ) (δ : ℝ)
    (w : ℂ × (Idx m₁ m₂ m₃ → ℂ) → Fin 3 → Idx m₁ m₂ m₃ → ℂ) : Prop :=
  0 < δ ∧ (∀ l, DifferentiableOn ℂ (fun z => w z l) (Metric.ball 0 δ ×ˢ Metric.ball v₁ δ)) ∧
  (∀ t v, (G.sub v₁ δ).Pt t v → ∀ l, w (t, v) l ∈ G.Kker T t v) ∧
  ∀ v, ‖v - v₁‖ < δ → ∀ l, lsums (w (0, v) l) = Pi.single l 1

/-- branch homomorphisms of `specAlg f` along a real curve `γ` on `(0, ε)` -/
structure CurveHom {k : ℕ} (f : Fin k → Kbar m₁ m₂ m₃) (γ : ℝ → (ZX m₁ m₂ m₃ → ℂ)) (ε : ℝ) where
  hom : ℝ → (specAlg f →ₐ[ℂ] ℂ)
  coord : ∀ s ∈ Set.Ioo 0 ε, ∀ o, hom s ⟨gco o, gco_mem f o⟩ = γ s o
  cont : ∀ r : specAlg f, ContinuousOn (fun s => hom s r) (Set.Ioo 0 ε)

/-- the chart curve `s ↦ (e^s, e^{sb}(y(s, v) + k(s)))` in full coordinates -/
def chartCurve (T : Trio m₁ m₂ m₃) (G : FocalChart m₁ m₂ m₃) (v : Idx m₁ m₂ m₃ → ℂ) (k : ℝ → Idx m₁ m₂ m₃ → ℂ)
    (s : ℝ) : ZX m₁ m₂ m₃ → ℂ :=
  fun o => Option.elim o (Complex.exp s) (shiftV T s (G.y s v + k s))

/-- **branch homomorphisms along the chart curves, identified with the chart** (input; see the module doc) -/
def ChartCurveBranch (T : Trio m₁ m₂ m₃) (G : FocalChart m₁ m₂ m₃) {k : ℕ} (f : Fin k → Kbar m₁ m₂ m₃)
    {r : ℕ} (b : Fin r → Idx m₁ m₂ m₃ → Kbar m₁ m₂ m₃) (hb : ∀ j a, b j a ∈ specAlg f) : Prop :=
  ∃ c₁ : MvPolynomial (Idx m₁ m₂ m₃) ℂ, c₁ ≠ 0 ∧
    ∀ (v : Idx m₁ m₂ m₃ → ℂ) (kc : ℝ → Idx m₁ m₂ m₃ → ℂ) (ε₀ : ℝ), 0 < ε₀ →
      ContinuousOn kc (Set.Ico 0 ε₀) →
      (∀ s ∈ Set.Ioo 0 ε₀, G.Pt (s : ℂ) v ∧ kc s ∈ G.Kker T s v) →
      MvPolynomial.eval (v + kc 0) c₁ ≠ 0 →
      ∃ ε ∈ Set.Ioc 0 ε₀, ∃ H : CurveHom f (chartCurve T G v kc) ε, ∀ s ∈ Set.Ioo 0 ε,
        ∀ h ∈ G.Kker T s v, shiftV T s h ∈
          Submodule.span ℂ (Set.range fun j => fun a => H.hom s ⟨b j a, hb j a⟩)

/-- `ChartCurveBranch` for the curves whose points satisfy `Φ` (in the application: facts holding on generic sub-charts) -/
def ChartCurveBranchG (Φ : ℂ → (Idx m₁ m₂ m₃ → ℂ) → Prop) (T : Trio m₁ m₂ m₃) (G : FocalChart m₁ m₂ m₃) {k : ℕ} (f : Fin k → Kbar m₁ m₂ m₃)
    {r : ℕ} (b : Fin r → Idx m₁ m₂ m₃ → Kbar m₁ m₂ m₃) (hb : ∀ j a, b j a ∈ specAlg f) : Prop :=
  ∃ c₁ : MvPolynomial (Idx m₁ m₂ m₃) ℂ, c₁ ≠ 0 ∧
    ∀ (v : Idx m₁ m₂ m₃ → ℂ) (kc : ℝ → Idx m₁ m₂ m₃ → ℂ) (ε₀ : ℝ), 0 < ε₀ →
      ContinuousOn kc (Set.Ico 0 ε₀) →
      (∀ s ∈ Set.Ioo 0 ε₀, G.Pt (s : ℂ) v ∧ kc s ∈ G.Kker T s v) →
      (∀ s ∈ Set.Ioo (0 : ℝ) ε₀, Φ (s : ℂ) v) →
      MvPolynomial.eval (v + kc 0) c₁ ≠ 0 →
      ∃ ε ∈ Set.Ioc 0 ε₀, ∃ H : CurveHom f (chartCurve T G v kc) ε, ∀ s ∈ Set.Ioo 0 ε,
        ∀ h ∈ G.Kker T s v, shiftV T s h ∈
          Submodule.span ℂ (Set.range fun j => fun a => H.hom s ⟨b j a, hb j a⟩)

/-- `Φ` holds on generic sub-charts (the shape of `S3.normalMaps_generic`) -/
def OnGenSub (G : FocalChart m₁ m₂ m₃) (Φ : ℂ → (Idx m₁ m₂ m₃ → ℂ) → Prop) : Prop :=
  ∃ c : MvPolynomial (Idx m₁ m₂ m₃) ℂ, c ≠ 0 ∧ ∀ x, MvPolynomial.eval x c ≠ 0 →
    ‖projE' x - G.v₀‖ < G.ρ → ∃ δ > 0, ∀ t v, (G.sub (projE' x) δ).Pt t v → Φ t v

end S45

end Circle
