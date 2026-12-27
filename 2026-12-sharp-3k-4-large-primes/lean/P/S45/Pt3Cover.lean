import P.S45.Pt3Chart
import P.S45.Pt3Joint

/-!
# S45/Pt3Cover — `ChartCover` on an open subset for one fixed branch

* `Spec.continuousOn_fn`: the branch of an element of the subalgebra of a specialization is continuous on `V`.
* `exists_cover_of_joint`: from the chart on an open set and the pointwise joint spaces of a specialization, a
  branch `s₀ ∈ Δ` and a nonempty open `W ⊆ V` on which `Kpt (b s₀)` is the rescaled `K_y` (finite relatively
  closed cover of `V` by the sets `{Kpt (b s) ≤ e^{tb} K_y}` over the branches `s ∈ Δ` of the right dimension).
-/

open Matrix Module

noncomputable section

namespace Circle

namespace S45

variable {m₁ m₂ m₃ : ℕ}

/-- **the branch of an element of the subalgebra is continuous on `V`** -/
theorem Spec.continuousOn_fn {k : ℕ} {f : Fin k → Kbar m₁ m₂ m₃} (Sp : Spec f) (r : Kbar m₁ m₂ m₃)
    (hr : r ∈ specAlg f) : ContinuousOn (Sp.fn r hr) Sp.V := by
  obtain ⟨P, rfl⟩ := (AlgHom.mem_range _).1 hr
  have h1 : ContinuousOn (fun q : ZX m₁ m₂ m₃ → ℂ => (Sum.elim q fun i => Sp.F i q : ZX m₁ m₂ m₃ ⊕ Fin k → ℂ))
      Sp.V := by
    rw [continuousOn_pi]
    intro o
    rcases o with o | i
    · exact (continuous_apply o).continuousOn
    · exact (Sp.diff i).continuousOn
  have h2 : ContinuousOn (fun q : ZX m₁ m₂ m₃ → ℂ => MvPolynomial.eval (Sum.elim q fun i => Sp.F i q) P) Sp.V :=
    (MvPolynomial.continuous_eval P).comp_continuousOn h1
  refine h2.congr fun q hq => ?_
  show Sp.fn _ hr q = _
  simp only [Spec.fn, hq, dite_eq_left]
  rw [Sp.val_evK hq P hr]
  show MvPolynomial.aeval _ P = _
  rw [MvPolynomial.aeval_eq_eval]

/-- the entries of the exponential tensor are continuous in `t` -/
theorem continuous_tauExp (T : Trio m₁ m₂ m₃) (i j k : Idx m₁ m₂ m₃) :
    Continuous fun t : ℂ => T.tauExp t i j k := by
  rcases i with a | b | c <;> rcases j with a' | b' | c' <;> rcases k with a'' | b'' | c'' <;>
    simp only [Trio.tauExp, altExtend] <;> fun_prop

theorem continuousOn_Lt_mulVec (T : Trio m₁ m₂ m₃) {X : Type*} [TopologicalSpace X] {s : Set X} {t : X → ℂ}
    {y h : X → Idx m₁ m₂ m₃ → ℂ} (ht : ContinuousOn t s) (hy : ContinuousOn y s) (hh : ContinuousOn h s) :
    ContinuousOn (fun p => T.Lt (t p) (y p) *ᵥ h p) s := by
  rw [continuousOn_pi]
  intro v
  simp only [Matrix.mulVec, dotProduct, Trio.Lt, contract]
  refine continuousOn_finsetSum _ fun w _ => ContinuousOn.mul ?_ ((continuousOn_pi.1 hh) w)
  refine continuousOn_finsetSum _ fun u _ => ContinuousOn.mul ((continuousOn_pi.1 hy) u) ?_
  exact (continuous_tauExp T u v w).comp_continuousOn ht

theorem continuousOn_scl (T : Trio m₁ m₂ m₃) {X : Type*} [TopologicalSpace X] {s : Set X} {t : X → ℂ}
    {a : X → Idx m₁ m₂ m₃ → ℂ} (ht : ContinuousOn t s) (ha : ContinuousOn a s) :
    ContinuousOn (fun p => scl T (t p) (a p)) s := by
  rw [continuousOn_pi]
  intro i
  simp only [scl_apply]
  refine ContinuousOn.mul ?_ ((continuousOn_pi.1 ha) i)
  exact Complex.continuous_exp.comp_continuousOn (ht.mul continuousOn_const)

/-- membership in the rescaled `K_y` at a point of the chart, in terms of the point -/
theorem ChartOpen.mem_K_iff {T : Trio m₁ m₂ m₃} {G : FocalChart m₁ m₂ m₃} {e : Fin 3 → Idx m₁ m₂ m₃}
    {ED : EigenData T} {Δ : Set (Fin ED.n)} {Φ : ℂ → (Idx m₁ m₂ m₃ → ℂ) → Prop} (C : ChartOpen T G e ED Δ Φ)
    {p : ZX m₁ m₂ m₃ → ℂ} (hp : p ∈ C.U) (h : Idx m₁ m₂ m₃ → ℂ) :
    h ∈ (LinearMap.ker (T.Lt (C.tt p) (G.y (C.tt p) (C.vv p))).mulVecLin).map (scl T (C.tt p)) ↔
      T.Lt (C.tt p) (scl T (-(C.tt p)) (fun a => p (some a)) - C.ww p) *ᵥ scl T (-(C.tt p)) h = 0 := by
  have hy : scl T (-(C.tt p)) (fun a => p (some a)) - C.ww p = G.y (C.tt p) (C.vv p) := by
    rw [C.hx p hp, scl_neg_scl, add_sub_cancel_right]
  rw [hy, ← ptKer_scl, mem_ptKer_scl, LinearMap.mem_ker, Matrix.mulVecLin_apply]

/-- the dimension of the rescaled `K_y` at a point of the chart -/
theorem ChartOpen.finrank_K {T : Trio m₁ m₂ m₃} {Rsp : SeparatedResponse m₁ m₂ m₃} {G : FocalChart m₁ m₂ m₃}
    (hG : IsFocalChart T Rsp G) {e : Fin 3 → Idx m₁ m₂ m₃}
    {ED : EigenData T} {Δ : Set (Fin ED.n)} {Φ : ℂ → (Idx m₁ m₂ m₃ → ℂ) → Prop} (C : ChartOpen T G e ED Δ Φ)
    {p : ZX m₁ m₂ m₃ → ℂ} (hp : p ∈ C.U) :
    finrank ℂ ((LinearMap.ker (T.Lt (C.tt p) (G.y (C.tt p) (C.vv p))).mulVecLin).map (scl T (C.tt p))) =
      Fintype.card (Idx m₁ m₂ m₃) - twoK T := by
  have hinj : Function.Injective (scl T (C.tt p)) := fun a a' haa => by
    have := congrArg (scl T (-(C.tt p))) haa
    rwa [scl_neg_scl, scl_neg_scl] at this
  obtain ⟨h1, h2, h3, h4⟩ := C.hPt p hp
  have hrank := hG.2.2.2.2.2.1 _ _ h1 h2 h3 h4
  have hk := finrank_ker_add_rank (T.Lt (C.tt p) (G.y (C.tt p) (C.vv p)))
  rw [← (Submodule.equivMapOfInjective _ hinj _).finrank_eq]
  omega

set_option maxHeartbeats 800000 in
/-- **`ChartCover` on an open subset for one fixed branch `s₀`** from the chart on an open set and the pointwise
joint spaces of a specialization -/
theorem exists_cover_of_joint {m₁ m₂ m₃ : ℕ} {T : Trio m₁ m₂ m₃} {Rsp : SeparatedResponse m₁ m₂ m₃}
    {G : FocalChart m₁ m₂ m₃} (hG : IsFocalChart T Rsp G) {e : Fin 3 → Idx m₁ m₂ m₃} {ED : EigenData T}
    {Δ : Set (Fin ED.n)} {Φ : ℂ → (Idx m₁ m₂ m₃ → ℂ) → Prop} (C : ChartOpen T G e ED Δ Φ)
    (hΦ : ∀ t v, Φ t v → ∃ ρ, PtFacts G T t v ρ)
    {k : ℕ} {f : Fin k → Kbar m₁ m₂ m₃} (Sp : Spec f) (hV : Sp.V ⊆ C.U)
    (hlam : ∀ s a, ED.lam s (fun b => if a = b then 1 else 0) ∈ specAlg f)
    (rt : Fin ED.n → ℕ) (b : ∀ t, Fin (rt t) → Idx m₁ m₂ m₃ → Kbar m₁ m₂ m₃) (hb : ∀ t j a, b t j a ∈ specAlg f)
    (hmax : ∀ q ∈ Sp.V, ∀ y, Module.finrank ℂ (LinearMap.range (T3pt T (q none) y)) ≤
      Module.finrank ℂ (LinearMap.range (T3pt T (q none) fun a => q (some a))))
    (hrk : ∀ q (hq : q ∈ Sp.V) t, Module.finrank ℂ (Sp.Kpt (b t) (hb t) hq) = rt t)
    (hJ : ∀ q (hq : q ∈ Sp.V) t, Sp.Kpt (b t) (hb t) hq =
      ptJoint T (q none) (fun a => q (some a)) (Sp.lamPt hq (ED.lam t) (hlam t))) :
    ∃ s₀ ∈ Δ, ∃ W : Set (ZX m₁ m₂ m₃ → ℂ), ∃ hW : IsOpen W, ∃ hne : W.Nonempty, ∃ hWV : W ⊆ Sp.V,
      Nonempty (ChartCover G T e (Sp.restrict hW hne hWV).V ((Sp.restrict hW hne hWV).KptF (b s₀) (hb s₀))) := by
  classical
  set N : ℕ := Fintype.card (Idx m₁ m₂ m₃) - twoK T with hN
  set K : (ZX m₁ m₂ m₃ → ℂ) → Submodule ℂ (Idx m₁ m₂ m₃ → ℂ) := fun p =>
    (LinearMap.ker (T.Lt (C.tt p) (G.y (C.tt p) (C.vv p))).mulVecLin).map (scl T (C.tt p)) with hKdef
  have hKrk : ∀ p ∈ C.U, finrank ℂ (K p) = N := fun p hp => C.finrank_K hG hp
  -- (1) at every point some branch of `Δ` has `Kpt = K`
  have step1 : ∀ p (hp : p ∈ Sp.V), ∃ s ∈ Δ, Sp.Kpt (b s) (hb s) hp = K p := by
    intro p hp
    obtain ⟨s, hs, hval⟩ := C.hval p (hV hp) _ (Spec.branchVal (ED := ED) Sp hlam hp)
    obtain ⟨ρ, F⟩ := hΦ _ _ (C.hΦ p (hV hp))
    refine ⟨s, hs, ?_⟩
    rw [hJ p hp s]
    refine C.ptJoint_eq_K (hV hp) F (hmax p hp) _ fun h₀ hh c => ?_
    show ∑ a, scl T (C.tt p) (h₀ + c • C.ww p) a * Sp.val hp _ (hlam s a) = c
    refine Eq.trans ?_ (hval h₀ hh c)
    exact Finset.sum_congr rfl fun a _ => mul_comm _ _
  -- (3) the finite cover
  set S : Finset (Fin ED.n) := Finset.univ.filter (fun s => s ∈ Δ ∧ rt s = N) with hS
  set A : Fin ED.n → Set (ZX m₁ m₂ m₃ → ℂ) := fun s => {p | ∃ hp : p ∈ Sp.V, Sp.Kpt (b s) (hb s) hp ≤ K p}
    with hA
  have hcov : Sp.V ⊆ ⋃ s ∈ S, A s := by
    intro p hp
    obtain ⟨s, hs, hsK⟩ := step1 p hp
    simp only [Set.mem_iUnion]
    refine ⟨s, ?_, hp, hsK.le⟩
    rw [hS, Finset.mem_filter]
    refine ⟨Finset.mem_univ _, hs, ?_⟩
    rw [← hrk p hp s, hsK, hKrk p (hV hp)]
  -- (4) relative closedness
  set Fs : ∀ s : Fin ED.n, (ZX m₁ m₂ m₃ → ℂ) → Fin (rt s) → Idx m₁ m₂ m₃ → ℂ := fun s p j =>
    T.Lt (C.tt p) (scl T (-(C.tt p)) (fun a => p (some a)) - C.ww p) *ᵥ
      scl T (-(C.tt p)) (fun a => Sp.fn (b s j a) (hb s j a) p) with hFs
  have htt : ContinuousOn C.tt Sp.V := C.dtt.continuousOn.mono hV
  have hww : ContinuousOn C.ww Sp.V := C.dww.continuousOn.mono hV
  have hFc : ∀ s, ContinuousOn (Fs s) Sp.V := by
    intro s
    rw [continuousOn_pi]
    intro j
    have hx : ContinuousOn (fun p : ZX m₁ m₂ m₃ → ℂ => (fun a => p (some a) : Idx m₁ m₂ m₃ → ℂ)) Sp.V :=
      (continuous_pi fun a => continuous_apply (some a)).continuousOn
    have hβ : ContinuousOn (fun p : ZX m₁ m₂ m₃ → ℂ =>
        (fun a => Sp.fn (b s j a) (hb s j a) p : Idx m₁ m₂ m₃ → ℂ)) Sp.V :=
      continuousOn_pi.2 fun a => Sp.continuousOn_fn _ _
    exact continuousOn_Lt_mulVec T htt ((continuousOn_scl T htt.neg hx).sub hww) (continuousOn_scl T htt.neg hβ)
  have hcl : ∀ s, ∃ u : Set (ZX m₁ m₂ m₃ → ℂ), IsClosed u ∧ Fs s ⁻¹' {0} ∩ Sp.V = u ∩ Sp.V := fun s =>
    (continuousOn_iff_isClosed.1 (hFc s)) {0} isClosed_singleton
  choose Cs hCs hCeq using hcl
  have hAF : ∀ s, ∀ q ∈ Sp.V, q ∈ A s ↔ Fs s q = 0 := by
    intro s q hq
    have hβ : ∀ j, (fun a => Sp.fn (b s j a) (hb s j a) q) = Sp.valV hq (b s j) (hb s j) := fun j => by
      funext a; simp only [Spec.fn, hq, dite_eq_left]; rfl
    constructor
    · rintro ⟨_, hle⟩
      funext j
      show T.Lt (C.tt q) (scl T (-(C.tt q)) (fun a => q (some a)) - C.ww q) *ᵥ
        scl T (-(C.tt q)) (fun a => Sp.fn (b s j a) (hb s j a) q) = 0
      rw [← C.mem_K_iff (hV hq), hβ]
      exact hle (Submodule.subset_span ⟨j, rfl⟩)
    · intro h0
      refine ⟨hq, Submodule.span_le.2 ?_⟩
      rintro _ ⟨j, rfl⟩
      show Sp.valV hq (b s j) (hb s j) ∈ K q
      rw [hKdef]
      show _ ∈ (LinearMap.ker (T.Lt (C.tt q) (G.y (C.tt q) (C.vv q))).mulVecLin).map (scl T (C.tt q))
      rw [C.mem_K_iff (hV hq), ← hβ]
      exact congrFun h0 j
  have hAC : ∀ s, ∀ q ∈ Sp.V, q ∈ A s ↔ q ∈ Cs s := by
    intro s q hq
    rw [hAF s q hq]
    have := Set.ext_iff.1 (hCeq s) q
    simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff, hq, and_true] at this
    exact this
  -- (5) a nonempty open subset inside one `A s`
  obtain ⟨s, hsS, W, hW, hne, hWV, hWA⟩ :=
    exists_open_of_finite_closed_cover S A Cs hCs Sp.V Sp.isOpen Sp.nonempty hAC hcov
  rw [hS, Finset.mem_filter] at hsS
  obtain ⟨-, hsΔ, hsN⟩ := hsS
  refine ⟨s, hsΔ, W, hW, hne, hWV, ⟨?_⟩⟩
  refine C.toCover hΦ (V := W) (hWV.trans hV) (Kp := (Sp.restrict hW hne hWV).KptF (b s) (hb s)) fun p hp => ?_
  rw [Sp.restrict_KptF hW hne hWV (b s) (hb s) hp, Sp.KptF_eq (b s) (hb s) (hWV hp)]
  obtain ⟨_, hle⟩ := hWA hp
  refine Submodule.eq_of_le_of_finrank_le hle ?_
  have h1 := hKrk p (hV (hWV hp))
  have h2 := hrk p (hWV hp) s
  exact (h1.trans (h2.trans hsN).symm).le

end S45

end Circle
