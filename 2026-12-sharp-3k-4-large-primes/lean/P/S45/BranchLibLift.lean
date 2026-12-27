import P.S45.AlgBranchCore
import Mathlib.Analysis.Polynomial.CauchyBound
import Mathlib.Topology.Homotopy.Lifting

/-!
# S45/BranchLibLift — roots of a monic polynomial with simple roots along a path (library)

`m` a monic polynomial over `ℂ[X_σ]`, `γ : X → ℂ^σ` continuous on a compact Hausdorff space `X`, all roots of
`m_{γ(x)}` simple for every `x`. Then the space of pairs `(x, t)`, `m_{γ(x)}(t) = 0`, is a covering of `X`
(`isCoveringMap_roots`), so for `X = [0, 1]` a root at `γ(0)` continues along `γ` (`exists_root_path`).

Proof. The projection is a local homeomorphism by the implicit function theorem, and the space is compact since
the roots are bounded by the coefficients (`Polynomial.IsRoot.norm_lt_cauchyBound`).
-/

open MvPolynomial Topology

noncomputable section

namespace Circle

namespace S45

namespace BranchLib

open AlgBranch

variable {σ : Type*} [Fintype σ]

/-- near a simple root the zero set is the graph of a continuous function -/
theorem exists_root_unique (m : Polynomial (MvPolynomial σ ℂ)) (p : σ → ℂ) (t : ℂ)
    (h0 : m.eval₂ (eval p) t = 0) (h1 : m.derivative.eval₂ (eval p) t ≠ 0) :
    ∃ Θ : (σ → ℂ) → ℂ, Θ p = t ∧ ContinuousAt Θ p ∧ (∀ᶠ q in 𝓝 p, m.eval₂ (eval q) (Θ q) = 0) ∧
      ∀ᶠ u : (σ → ℂ) × ℂ in 𝓝 (p, t), m.eval₂ (eval u.1) u.2 = 0 → Θ u.1 = u.2 := by
  have cd : ContDiffAt ℂ 1 (fun u : (σ → ℂ) × ℂ => m.eval₂ (eval u.1) u.2) (p, t) :=
    (contDiff_eval₂ m).contDiffAt
  have hd : HasDerivAt (fun s : ℂ => m.eval₂ (eval p) s) (m.derivative.eval₂ (eval p) t) t := by
    have := (m.map (eval p)).hasDerivAt t
    simpa [Polynomial.eval_map, Polynomial.derivative_map] using this
  have hc := (cd.differentiableAt one_ne_zero).hasFDerivAt.comp t (hasFDerivAt_prodMk_right p t)
  have he : fderiv ℂ (fun u : (σ → ℂ) × ℂ => m.eval₂ (eval u.1) u.2) (p, t) ∘L .inr ℂ (σ → ℂ) ℂ =
      (ContinuousLinearEquiv.unitsEquivAut ℂ (Units.mk0 _ h1) : ℂ →L[ℂ] ℂ) := by
    refine hc.unique (hd.hasFDerivAt.congr_fderiv ?_)
    ext
    simp
  have hi : (fderiv ℂ (fun u : (σ → ℂ) × ℂ => m.eval₂ (eval u.1) u.2) (p, t) ∘L
      .inr ℂ (σ → ℂ) ℂ).IsInvertible := ⟨_, he.symm⟩
  refine ⟨cd.implicitFunction one_ne_zero hi, cd.implicitFunction_apply_self one_ne_zero hi,
    (cd.contDiffAt_implicitFunction one_ne_zero hi).continuousAt, ?_, ?_⟩
  · filter_upwards [cd.eventually_apply_implicitFunction one_ne_zero hi] with q hq
    simpa [h0] using hq
  · filter_upwards [cd.eventually_apply_eq_iff_implicitFunction one_ne_zero hi] with u hu hz
    exact hu.1 (by rw [hz, h0])

variable {X : Type*} [TopologicalSpace X]

/-- the pairs `(x, t)` with `t` a root of `m` at `γ x` -/
abbrev RootSp (m : Polynomial (MvPolynomial σ ℂ)) (γ : X → σ → ℂ) : Type _ :=
  {e : X × ℂ // m.eval₂ (eval (γ e.1)) e.2 = 0}

/-- the projection to the base -/
def rootProj (m : Polynomial (MvPolynomial σ ℂ)) (γ : X → σ → ℂ) (e : RootSp m γ) : X := e.1.1

theorem isLocalHomeomorph_roots (m : Polynomial (MvPolynomial σ ℂ)) {γ : X → σ → ℂ} (hγ : Continuous γ)
    (hs : ∀ x t, m.eval₂ (eval (γ x)) t = 0 → m.derivative.eval₂ (eval (γ x)) t ≠ 0) :
    IsLocalHomeomorph (rootProj m γ) := by
  have hcont : Continuous (rootProj m γ) := continuous_fst.comp continuous_subtypeVal
  have hop : IsOpenMap (rootProj m γ) := by
    rw [isOpenMap_iff_nhds_le]
    rintro ⟨⟨x, t⟩, h⟩
    obtain ⟨Θ, h1, h2, h3, -⟩ := exists_root_unique m (γ x) t h (hs x t h)
    intro A hA
    replace hA : rootProj m γ ⁻¹' A ∈ 𝓝 (⟨(x, t), h⟩ : RootSp m γ) := hA
    obtain ⟨O, hO, hOA⟩ := (mem_nhds_induced Subtype.val _ _).1 hA
    have hc : ContinuousAt (fun y => (y, Θ (γ y))) x :=
      continuousAt_id.prodMk (ContinuousAt.comp (f := γ) h2 hγ.continuousAt)
    have hO' : O ∈ 𝓝 (x, Θ (γ x)) := by rw [h1]; exact hO
    show A ∈ 𝓝 x
    filter_upwards [hc hO', hγ.continuousAt.eventually h3] with y hy hz
    exact hOA (a := ⟨(y, Θ (γ y)), hz⟩) hy
  rw [isLocalHomeomorph_iff_isOpenEmbedding_restrict]
  rintro ⟨⟨x, t⟩, h⟩
  obtain ⟨Θ, -, -, -, h4⟩ := exists_root_unique m (γ x) t h (hs x t h)
  have hc : ContinuousAt (fun e : RootSp m γ => (γ e.1.1, e.1.2)) ⟨(x, t), h⟩ :=
    (((hγ.comp continuous_fst).prodMk continuous_snd).comp continuous_subtypeVal).continuousAt
  obtain ⟨U, hU, hUo, hxU⟩ := eventually_nhds_iff.1 (hc.eventually h4)
  refine ⟨U, hUo.mem_nhds hxU, .of_continuous_injective_isOpenMap (hcont.comp continuous_subtypeVal) ?_
    (hop.domRestrict hUo)⟩
  rintro ⟨⟨⟨y, u⟩, hu⟩, hyU⟩ ⟨⟨⟨y', u'⟩, hu'⟩, hyU'⟩ hyy
  obtain rfl : y = y' := hyy
  have e1 := hU _ hyU hu
  have e2 := hU _ hyU' hu'
  simp only at e1 e2
  obtain rfl : u = u' := e1.symm.trans e2
  rfl

/-- a bound for the roots of `m` at `q` -/
def coeffBound (m : Polynomial (MvPolynomial σ ℂ)) (q : σ → ℂ) : ℝ :=
  (∑ i ∈ Finset.range m.natDegree, ‖eval q (m.coeff i)‖) + 1

omit [Fintype σ] in
/-- the roots at a point are bounded by the coefficients -/
theorem root_bound {m : Polynomial (MvPolynomial σ ℂ)} (hm : m.Monic) (q : σ → ℂ) (t : ℂ)
    (h : m.eval₂ (eval q) t = 0) : ‖t‖ ≤ coeffBound m q := by
  have h1 : (m.map (eval q)).IsRoot t := by rw [Polynomial.IsRoot.def, Polynomial.eval_map]; exact h
  have h2 := h1.norm_lt_cauchyBound (hm.map _).ne_zero
  rw [Polynomial.cauchyBound, (hm.map _).leadingCoeff, nnNorm_one, div_one, hm.natDegree_map] at h2
  have h4 : (Finset.range m.natDegree).sup (fun i => ‖(m.map (eval q)).coeff i‖₊) ≤
      ∑ i ∈ Finset.range m.natDegree, ‖eval q (m.coeff i)‖₊ := Finset.sup_le fun i hi => by
    rw [Polynomial.coeff_map]
    exact Finset.single_le_sum (f := fun i => ‖eval q (m.coeff i)‖₊) (fun _ _ => zero_le) hi
  have h5 : ‖t‖₊ ≤ ∑ i ∈ Finset.range m.natDegree, ‖eval q (m.coeff i)‖₊ + 1 :=
    h2.le.trans (add_le_add_left h4 1)
  have h6 := NNReal.coe_le_coe.2 h5
  rw [NNReal.coe_add, NNReal.coe_sum] at h6
  exact h6

theorem continuous_coeffBound (m : Polynomial (MvPolynomial σ ℂ)) : Continuous (coeffBound m) := by
  have h1 : ∀ i, Continuous fun q : σ → ℂ => ‖eval q (m.coeff i)‖ := fun i =>
    (contDiff_eval (m.coeff i) (n := 0)).continuous.norm
  have h3 : Continuous fun q : σ → ℂ => ∑ i ∈ Finset.range m.natDegree, ‖eval q (m.coeff i)‖ :=
    continuous_finsetSum (Finset.range m.natDegree) (f := fun i q => ‖eval q (m.coeff i)‖) fun i _ => h1 i
  unfold coeffBound
  exact Continuous.add h3 continuous_const

theorem isClosed_roots (m : Polynomial (MvPolynomial σ ℂ)) {γ : X → σ → ℂ} (hγ : Continuous γ) :
    IsClosed {e : X × ℂ | m.eval₂ (eval (γ e.1)) e.2 = 0} := by
  have hc1 : Continuous fun u : (σ → ℂ) × ℂ => m.eval₂ (eval u.1) u.2 := (contDiff_eval₂ m (n := 0)).continuous
  have hc2 : Continuous fun e : X × ℂ => (γ e.1, e.2) := (hγ.comp continuous_fst).prodMk continuous_snd
  have hZ : IsClosed ((fun u : (σ → ℂ) × ℂ => m.eval₂ (eval u.1) u.2) ⁻¹' {0}) := isClosed_singleton.preimage hc1
  exact hZ.preimage hc2

theorem compactSpace_roots [CompactSpace X] {m : Polynomial (MvPolynomial σ ℂ)} (hm : m.Monic) {γ : X → σ → ℂ}
    (hγ : Continuous γ) : CompactSpace (RootSp m γ) := by
  obtain ⟨R, hR⟩ := (isCompact_range ((continuous_coeffBound m).comp hγ)).bddAbove
  have hK : IsCompact ((Set.univ : Set X) ×ˢ Metric.closedBall (0 : ℂ) R) :=
    isCompact_univ.prod (isCompact_closedBall _ _)
  have hE : IsCompact {e : X × ℂ | m.eval₂ (eval (γ e.1)) e.2 = 0} :=
    hK.of_isClosed_subset (isClosed_roots m hγ) fun e he =>
      ⟨trivial, mem_closedBall_zero_iff.2 ((root_bound hm _ _ he).trans (hR (Set.mem_range_self e.1)))⟩
  exact isCompact_iff_compactSpace.1 hE

/-- **the roots of `m` along `γ` form a covering** -/
theorem isCoveringMap_roots [CompactSpace X] [T2Space X] {m : Polynomial (MvPolynomial σ ℂ)} (hm : m.Monic)
    {γ : X → σ → ℂ} (hγ : Continuous γ)
    (hs : ∀ x t, m.eval₂ (eval (γ x)) t = 0 → m.derivative.eval₂ (eval (γ x)) t ≠ 0) :
    IsCoveringMap (rootProj m γ) := by
  have := compactSpace_roots hm hγ
  exact isLocalHomeomorph_iff_isCoveringMap.1 (isLocalHomeomorph_roots m hγ hs)

/-- **continuation of a root along a path** -/
theorem exists_root_path {m : Polynomial (MvPolynomial σ ℂ)} (hm : m.Monic) {γ : unitInterval → σ → ℂ}
    (hγ : Continuous γ) (hs : ∀ x t, m.eval₂ (eval (γ x)) t = 0 → m.derivative.eval₂ (eval (γ x)) t ≠ 0)
    (t₀ : ℂ) (h0 : m.eval₂ (eval (γ 0)) t₀ = 0) :
    ∃ Θ : unitInterval → ℂ, Continuous Θ ∧ Θ 0 = t₀ ∧ ∀ x, m.eval₂ (eval (γ x)) (Θ x) = 0 := by
  obtain ⟨Γ, h1, h2⟩ := (isCoveringMap_roots hm hγ hs).exists_path_lifts (ContinuousMap.id _)
    (⟨(0, t₀), h0⟩ : RootSp m γ) rfl
  refine ⟨fun x => (Γ x).1.2, (continuous_snd.comp continuous_subtypeVal).comp Γ.continuous, congrArg (fun e => e.1.2) h2, fun x => ?_⟩
  have h3 : (Γ x).1.1 = x := congrFun h1 x
  have h4 := (Γ x).2
  rwa [h3] at h4

end BranchLib

end S45

end Circle
