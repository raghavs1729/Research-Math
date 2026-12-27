import P.S45.CIChartCircle
import P.S45.Pt3Main
import P.S45.ChartOneData
import P.S45.BranchLibDeriv

/-!
# S45/CISpec — item 1: a specialization matched to the corrected chart, with HN, HSub, HLog and (J⁺)

* `exists_cover_of_jointK`: `exists_cover_of_joint` (Pt3Cover; proof copied) with the conclusion made
  explicit: on `W`, `Kpt (b s₀)` is the rescaled `K_y` of the chart `C` itself.
* `Spec.specDeriv_restrict`: derivative compatibility passes to a restriction.
* `chartSpec_circle`: at a matched minimum (all `d ≥ 1`), for every `Dx` extending `∂/∂x`: the corrected chart
  (`chartOpen_circle`), the data of `exists_ptData` and the inverses/entries `chartInputs_of_spec` asks for,
  enlarged by `branchDerivP` (DxClosed, SpecDeriv), a specialization inside the chart, and on a
  restriction of it to an open `W` (`exists_cover_of_jointK`, some `s₀ ∈ orbitSet ED sℓ'`): `HN` (`HN_of_cover`),
  `HSub`, `HLog` (`chartOpen_ptSubLog`), (J⁺) (`ptJointData_of_spec`), and a chart cover with `w ∈ K`,
  `ker L_t(y + w) = H₀ ⊕ ℂw` (from `C`) and the extra generic property `Ψ` at its base points. What is left for
  `chartInputs_of_spec` is `HC`.
-/

open Matrix Module MvPolynomial

noncomputable section

namespace Circle

namespace S45

variable {m₁ m₂ m₃ : ℕ}

set_option maxHeartbeats 800000 in
/-- **`exists_cover_of_joint` with the identification made explicit**: on the open set `W`, `Kpt (b s₀)` is the
rescaled `K_y` of the chart `C` itself (so `C.toCover` and the inputs of `chartOpen_ptSubLog` apply to `W`) -/
theorem exists_cover_of_jointK {m₁ m₂ m₃ : ℕ} {T : Trio m₁ m₂ m₃} {Rsp : SeparatedResponse m₁ m₂ m₃}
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
      ∀ p ∈ W, (Sp.restrict hW hne hWV).KptF (b s₀) (hb s₀) p =
        (LinearMap.ker (T.Lt (C.tt p) (G.y (C.tt p) (C.vv p))).mulVecLin).map (scl T (C.tt p)) := by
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
  refine ⟨s, hsΔ, W, hW, hne, hWV, fun p hp => ?_⟩
  rw [Sp.restrict_KptF hW hne hWV (b s) (hb s) hp, Sp.KptF_eq (b s) (hb s) (hWV hp)]
  obtain ⟨_, hle⟩ := hWA hp
  refine Submodule.eq_of_le_of_finrank_le hle ?_
  have h1 := hKrk p (hV (hWV hp))
  have h2 := hrk p (hWV hp) s
  exact (h1.trans (h2.trans hsN).symm).le


/-- derivative compatibility passes to a restriction -/
theorem Spec.specDeriv_restrict {k : ℕ} {f : Fin k → Kbar m₁ m₂ m₃} (Sp : Spec f)
    {Dx : Idx m₁ m₂ m₃ → Derivation ℂ (Kbar m₁ m₂ m₃) (Kbar m₁ m₂ m₃)} (hSD : SpecDeriv Sp Dx)
    {W : Set (ZX m₁ m₂ m₃ → ℂ)} (hW : IsOpen W) (hne : W.Nonempty) (hWV : W ⊆ Sp.V) :
    SpecDeriv (Sp.restrict hW hne hWV) Dx := by
  have hfn : ∀ r (hr : r ∈ specAlg f), ∀ q ∈ W, (Sp.restrict hW hne hWV).fn r hr q = Sp.fn r hr q := by
    intro r hr q hq
    have hq' : q ∈ (Sp.restrict hW hne hWV).V := hq
    simp only [Spec.fn, hq', hWV hq, dite_true]
    exact Sp.restrict_val hW hne hWV hq r hr
  intro r hr
  refine ⟨((hSD r hr).1.mono hWV).congr fun q hq => hfn r hr q hq, fun a hdr p hp => ?_⟩
  have hev : (Sp.restrict hW hne hWV).fn r hr =ᶠ[nhds p] Sp.fn r hr :=
    Filter.mem_of_superset (hW.mem_nhds hp) fun q hq => hfn r hr q hq
  rw [pdx, hev.fderiv_eq, ← pdx, (hSD r hr).2 a hdr p (hWV hp)]
  exact (Sp.restrict_val hW hne hWV hp _ hdr).symm

set_option maxHeartbeats 4000000 in
/-- **item 1: a specialization matched to the corrected chart** (everything of `chartInputs_of_spec` but `HC`) -/
theorem chartSpec_circle (hHol : S3.HolFDeriv) (hU : UnitaryRankBound) (hstrip : StripTheorem)
    (MM : MatchedMinimum m₁ m₂ m₃) (S3d : S3Data MM.T) (hb4 : bDs MM.T = bEs MM.T)
    (ED : EigenData MM.T) (hd : ∀ s, 1 ≤ ED.d s)
    (Dx : Idx m₁ m₂ m₃ → Derivation ℂ (Kbar m₁ m₂ m₃) (Kbar m₁ m₂ m₃)) (hDx : PdExt Dx)
    (Ψ : FocalChart m₁ m₂ m₃ → ℂ → (Idx m₁ m₂ m₃ → ℂ) → Prop)
    (hΨ : ∀ G, IsFocalChart MM.T S3d.Rsp G → S3.Sep G → BranchLib.OnGenericSub G (Ψ G)) :
    ∃ (G : FocalChart m₁ m₂ m₃) (sℓ' s₀ : Fin ED.n), _root_.S3.O15.GraphPolar MM.T S3d.Rsp ED sℓ' ∧
      s₀ ∈ _root_.S3.O15.orbitSet ED sℓ' ∧
      ∃ (k : ℕ) (f : Fin k → Kbar m₁ m₂ m₃) (Sp : Spec f), DxClosed f Dx ∧ SpecDeriv Sp Dx ∧
      ∃ (e : Fin 3 → Idx m₁ m₂ m₃) (_ : ∀ i, listOf (e i) = i) (rt : Fin ED.n → ℕ)
        (b : ∀ t, Fin (rt t) → Idx m₁ m₂ m₃ → Kbar m₁ m₂ m₃) (hb : ∀ t j a, b t j a ∈ specAlg f),
        (∀ t j, b t j ∈ jointSpace (Kbar m₁ m₂ m₃) MM.T (ED.lam t)) ∧
        (∀ t, jointSpace (Kbar m₁ m₂ m₃) MM.T (ED.lam t) ≤
          Submodule.span (Kbar m₁ m₂ m₃) (Set.range (b t))) ∧
        (zF (Kbar m₁ m₂ m₃) MM.T)⁻¹ ∈ specAlg f ∧
        (∀ i j j', (tauF (Kbar m₁ m₂ m₃) MM.T (b s₀ j) (b s₀ j') (Pi.single (e i) 1))⁻¹ ∈ specAlg f) ∧
        (∀ p (hp : p ∈ Sp.V), ∃ ρ ν,
          PtNormal MM.T e (p none) (fun a => p (some a)) (Sp.Kpt (b s₀) (hb s₀) hp) ρ ν) ∧
        PtSub MM.T e Sp.V (Sp.KptF (b s₀) (hb s₀)) ∧ PtLog MM.T e Sp.V (Sp.KptF (b s₀) (hb s₀)) ∧
        PtJointData MM.T Sp.V (fun t => Sp.KptF (b t) (hb t)) ∧
        ∃ CC : ChartCover G MM.T e Sp.V (Sp.KptF (b s₀) (hb s₀)),
          (∀ p ∈ Sp.V, CC.ww p ∈ G.Kker MM.T (CC.tt p) (CC.vv p)) ∧
          (∀ p ∈ Sp.V, ∀ h, MM.T.Lt (CC.tt p) (G.y (CC.tt p) (CC.vv p) + CC.ww p) *ᵥ h = 0 ↔
            ∃ h₀ ∈ G.H0 MM.T (CC.tt p) (CC.vv p), ∃ c : ℂ, h = h₀ + c • CC.ww p) ∧
          ∀ p ∈ Sp.V, Ψ G (CC.tt p) (CC.vv p) := by
  classical
  have hn := _root_.S3.nonempty3_of_MM MM
  set e : Fin 3 → Idx m₁ m₂ m₃ := _root_.S3.rep hn with he_def
  have he : ∀ i, listOf (e i) = i := _root_.S3.listOf_rep hn
  obtain ⟨G, sℓ', hG, hsep, hP, C, -, -, -, hSL⟩ := chartOpen_circle hHol hU hstrip MM S3d hb4 ED hd he Ψ hΨ
  obtain ⟨L, rt, b, r₀, Y, A, hbL, hbK, hbsp, hbm, hY, hksp, hkmin, hAL, hArep, hω, hdist⟩ := exists_ptData ED
  -- the extra elements
  set lamL : List (Kbar m₁ m₂ m₃) := (Finset.univ.image fun p : Fin ED.n × Idx m₁ m₂ m₃ =>
    ED.lam p.1 (fun b => if p.2 = b then 1 else 0)).toList with hlamL
  set tauL : List (Kbar m₁ m₂ m₃) := (Finset.univ.image fun p : (Σ t : Fin ED.n, Fin 3 × Fin (rt t) × Fin (rt t)) =>
    (tauF (Kbar m₁ m₂ m₃) MM.T (b p.1 p.2.2.1) (b p.1 p.2.2.2) (Pi.single (e p.2.1) 1))⁻¹).toList with htauL
  set L₁ : List (Kbar m₁ m₂ m₃) := L ++ ((zF (Kbar m₁ m₂ m₃) MM.T)⁻¹ :: (lamL ++ tauL)) with hL₁
  obtain ⟨k, f, hle, hcl, hSpec⟩ := BranchLib.branchDerivP Dx hDx _ (listFam L₁)
  have hm : ∀ x ∈ L₁, x ∈ specAlg f := fun x hx => hle (mem_specAlg_listFam hx)
  have hmemL : ∀ x ∈ L, x ∈ specAlg f := fun x hx => hm x (List.mem_append_left _ hx)
  have hzi : (zF (Kbar m₁ m₂ m₃) MM.T)⁻¹ ∈ specAlg f := hm _ (List.mem_append_right _ List.mem_cons_self)
  have hlam : ∀ t a, ED.lam t (fun b => if a = b then 1 else 0) ∈ specAlg f := fun t a =>
    hm _ (List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_append_left _
      (Finset.mem_toList.2 (Finset.mem_image.2 ⟨(t, a), Finset.mem_univ _, rfl⟩)))))
  have htau : ∀ t i j j', (tauF (Kbar m₁ m₂ m₃) MM.T (b t j) (b t j') (Pi.single (e i) 1))⁻¹ ∈ specAlg f :=
    fun t i j j' => hm _ (List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_append_right _
      (Finset.mem_toList.2 (Finset.mem_image.2 ⟨⟨t, i, j, j'⟩, Finset.mem_univ _, rfl⟩)))))
  have hb : ∀ t j a, b t j a ∈ specAlg f := fun t j a => hmemL _ (hbL t j a)
  set hk : Fin r₀ → Idx m₁ m₂ m₃ → Kbar m₁ m₂ m₃ := fun j => toBar fun a => algebraMap _ (Kzx m₁ m₂ m₃) (Y j a)
    with hhk
  have hkm : ∀ j a, hk j a ∈ specAlg f := fun j a => polyBar'_mem f (Y j a)
  have hkK : ∀ j, hk j ∈ kerF (Kbar m₁ m₂ m₃) MM.T := fun j => toBar_mem (hY j)
  have hbm' : ∀ t, ∃ e : Fin (rt t) → Idx m₁ m₂ m₃, (Matrix.of fun i j => b t i (e j)).det ≠ 0 ∧
      (Matrix.of fun i j => b t i (e j)).det⁻¹ ∈ specAlg f := fun t =>
    let ⟨e, h1, h2⟩ := hbm t; ⟨e, h1, hmemL _ h2⟩
  have hkmin' : ∃ e : Fin r₀ → Idx m₁ m₂ m₃, (Matrix.of fun i j => hk i (e j)).det ≠ 0 ∧
      (Matrix.of fun i j => hk i (e j)).det⁻¹ ∈ specAlg f :=
    let ⟨e, h1, h2⟩ := hkmin; ⟨e, h1, hmemL _ h2⟩
  have hA : ∀ j i l, A j i l ∈ specAlg f := fun j i l => hmemL _ (hAL j i l)
  have hω' : ∃ e₁ e₂ : Fin (contract (MM.T.tauZ (zF (Kbar m₁ m₂ m₃) MM.T)) (xF (Kbar m₁ m₂ m₃) MM.T)).rank →
        Idx m₁ m₂ m₃,
      ((contract (MM.T.tauZ (zF (Kbar m₁ m₂ m₃) MM.T)) (xF (Kbar m₁ m₂ m₃) MM.T)).submatrix e₁ e₂).det ≠ 0 ∧
      ((contract (MM.T.tauZ (zF (Kbar m₁ m₂ m₃) MM.T)) (xF (Kbar m₁ m₂ m₃) MM.T)).submatrix e₁ e₂).det⁻¹ ∈
        specAlg f :=
    let ⟨e₁, e₂, h1, h2⟩ := hω; ⟨e₁, e₂, h1, hmemL _ h2⟩
  have hdist' : ∀ s s', s ≠ s' → ∃ j, ED.lam s (hk j) ≠ ED.lam s' (hk j) ∧
      (ED.lam s (hk j) - ED.lam s' (hk j))⁻¹ ∈ specAlg f := fun s s' hss =>
    let ⟨j, h1, h2⟩ := hdist s s' hss; ⟨j, h1, hmemL _ h2⟩
  have htop := S45.jointDecomp_proof MM ED
  -- a specialization inside the chart with derivative compatibility
  obtain ⟨Sp₁, hV₁, hSD₁⟩ := hSpec C.U C.isOpen C.nonempty
  have facts := ptJoint_facts_of_spec Sp₁ hzi hlam rt b hb hbK hbsp hbm' hk hkm hkK hksp hkmin' A hA hArep hω'
    hdist' htop
  obtain ⟨s₀, hs₀, W, hW, hne, hWV, hKW⟩ := exists_cover_of_jointK hG C (fun t v h => h.1.1) Sp₁ hV₁ hlam rt b hb
    (fun q hq => (facts q hq).1) (fun q hq t => (facts q hq).2.1 t) (fun q hq t => (facts q hq).2.2.2.2.1 t)
  set Sp := Sp₁.restrict hW hne hWV with hSp
  have hWU : Sp.V ⊆ C.U := hWV.trans hV₁
  set CC := C.toCover (fun t v h => h.1.1) hWU hKW with hCC
  obtain ⟨HSub, HLog⟩ := hSL Sp.V (Sp.KptF (b s₀) (hb s₀)) hW hWU hKW
  refine ⟨G, sℓ', s₀, hP, hs₀, k, f, Sp, hcl, Sp₁.specDeriv_restrict hSD₁ hW hne hWV, e, he, rt, b, hb, hbK, hbsp,
    hzi, fun i j j' => htau s₀ i j j', HN_of_cover Sp (b s₀) (hb s₀) CC, HSub, HLog,
    ptJointData_of_spec Sp hzi hlam rt b hb hbK hbsp hbm' hk hkm hkK hksp hkmin' A hA hArep hω' hdist' htop,
    CC, fun p hp => C.hwK p (hWU hp), fun p hp => C.hker p (hWU hp), fun p hp => (C.hΦ p (hWU hp)).2⟩

end S45

end Circle
