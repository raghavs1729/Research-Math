import P.S45.CIActPt
import P.S45.GenPointCTa
import P.QD.QGTri
import P.S3.BQQuarterPt
import P.S3.Chart0RightS

/-!
# S45/CITrio — the chart inputs over a chart trio (the generic point; quarter port of the items 0–6)

Port of the chart input's / the circle chain (`chartOpen_circle`, `exists_coverSpec`, `actCover_proof2`,
`chartActive_of_omegaPt`, `chartInputs_circle_trio`) from `MM.T` to a trio `T` with `ChartTrio T`, `S3Data T`,
`bDs T = bEs T`, using the trio suppliers of the quarter grid / the quarter assembly (`normalMaps_generic_trio`, `generic_package_trio`,
`chartTriFacts_generic_trio`, `exists_goodChartT`, `graphChartAtRSC_atT`, `chartNearZeroRS_of`) and
`holFDeriv_S3`. The only open input is `PlanePtTrio` (A4, one statement for both models).
-/

open Matrix Module MvPolynomial

noncomputable section

namespace Circle

namespace S45

variable {m₁ m₂ m₃ : ℕ}

section Chart

variable {T : Trio m₁ m₂ m₃} (hT : ChartTrio T)
include hT

/-- `PtFacts` on generic sub-charts (trio form of `ptFacts_generic`) -/
theorem ptFacts_trio (Rsp : SeparatedResponse m₁ m₂ m₃) (G : FocalChart m₁ m₂ m₃)
    (hG : IsFocalChart T Rsp G) (hsep : S3.Sep G) :
    BranchLib.OnGenericSub G fun t v => ∃ ρ, PtFacts G T t v ρ := by
  obtain ⟨c, hc, H⟩ := _root_.S3.normalMaps_generic_trio holFDeriv_S3 T hT.rank hT.ne3 Rsp G hG hsep
  refine ⟨c, hc, fun x hx hxρ => ?_⟩
  obtain ⟨δ, hδ, -, ρ, -, -, hpts⟩ := H x hx hxρ
  refine ⟨δ, hδ, fun t v hpt => ?_⟩
  obtain ⟨hρ0, hi, hii, -, hiv, hv, -⟩ := hpts t v hpt
  exact ⟨ρ t v, ⟨norm_pos_iff.1 hpt.1, hρ0, hi, hii, hiv, hv⟩⟩

/-- `HessPt` on generic sub-charts (trio form of `hessPt_onGeneric`) -/
theorem hessPt_trio (Rsp : SeparatedResponse m₁ m₂ m₃) (G : FocalChart m₁ m₂ m₃)
    (hG : IsFocalChart T Rsp G) (hsep : S3.Sep G) (hb4 : bDs T = bEs T) :
    BranchLib.OnGenericSub G fun t v => HessPt G T t v := by
  obtain ⟨c, hc, H⟩ := _root_.S3.generic_package_trio holFDeriv_S3 T hT.rank hT.ne3 Rsp G hG hsep hb4
  refine ⟨c, hc, fun x hx hxρ => ?_⟩
  obtain ⟨δ, hδ, H'⟩ := H x hx hxρ
  exact ⟨δ, hδ, fun t v hpt => (H' t v hpt).2⟩

/-- `ChartTriFacts` on generic sub-charts (trio form of `chartTriG_generic`) -/
theorem chartTriG_trio (S3d : S3Data T) (hb4 : bDs T = bEs T) :
    ∀ G, IsFocalChart T S3d.Rsp G → S3.Sep G → BranchLib.OnGenericSub G (ChartTriG G T) := by
  intro G hG hsep
  obtain ⟨c, hc, H⟩ := chartTriFacts_generic_trio holFDeriv_S3 T hT.rank hT.ne3 S3d.Rsp G hG hsep hb4
  refine ⟨c, hc, fun x hx hxρ => ?_⟩
  obtain ⟨δ, hδ, -, ρ, H'⟩ := H x hx hxρ
  refine ⟨δ, hδ, fun t v hp => ?_⟩
  obtain ⟨vs, A, CF⟩ := H' t v hp
  exact ⟨ρ t v, vs, A, ⟨CF.hν, CF.hθ, CF.hrad, CF.hrep, CF.hsa, CF.hvs, CF.hνvs, CF.hA, CF.h2, CF.h3⟩⟩

/-- **the corrected chart on a trio** (trio form of `chartOpen_circle`) -/
theorem chartOpen_trio (S3d : S3Data T) (hb4 : bDs T = bEs T)
    (ED : EigenData T) (hd : ∀ s, 1 ≤ ED.d s) {e : Fin 3 → Idx m₁ m₂ m₃} (he : ∀ i, listOf (e i) = i)
    (Ψ : FocalChart m₁ m₂ m₃ → ℂ → (Idx m₁ m₂ m₃ → ℂ) → Prop)
    (hΨ : ∀ G, IsFocalChart T S3d.Rsp G → S3.Sep G → BranchLib.OnGenericSub G (Ψ G)) :
    ∃ (G : FocalChart m₁ m₂ m₃) (sℓ' : Fin ED.n), IsFocalChart T S3d.Rsp G ∧ S3.Sep G ∧
      _root_.S3.O15.GraphPolar T S3d.Rsp ED sℓ' ∧
      ∃ C : ChartOpen T G e ED (_root_.S3.O15.orbitSet ED sℓ')
          (fun t v => ((∃ ρ, PtFacts G T t v ρ) ∧ HessPt G T t v) ∧ Ψ G t v),
        (∀ p ∈ C.U, ∀ q ∈ C.U, p none = q none → C.tt p = C.tt q) ∧
        (∀ p ∈ C.U, ∃ ε > 0, ∃ P' : (Idx m₁ m₂ m₃ → ℂ) → (ZX m₁ m₂ m₃ → ℂ),
          DifferentiableOn ℂ P' (Metric.ball (C.vv p) ε) ∧ P' (C.vv p) = p ∧
          ∀ v' ∈ Metric.ball (C.vv p) ε, (∀ l, listSum l v' = 0) →
            P' v' ∈ C.U ∧ P' v' none = p none ∧ C.vv (P' v') = v') ∧
        (∀ p ∈ C.U, ∀ l, listSum l (C.vv p) = 0) ∧
        ∀ (V : Set (ZX m₁ m₂ m₃ → ℂ)) (Kp : (ZX m₁ m₂ m₃ → ℂ) → Submodule ℂ (Idx m₁ m₂ m₃ → ℂ)),
          IsOpen V → V ⊆ C.U →
          (∀ p ∈ V, Kp p = (LinearMap.ker (T.Lt (C.tt p) (G.y (C.tt p) (C.vv p))).mulVecLin).map
            (scl T (C.tt p))) →
          PtSub T e V Kp ∧ PtLog T e V Kp := by
  have hn := hT.ne3
  have hε := _root_.S3.M17.listSum_eVec_one hn
  obtain ⟨G, hG, hsep, hCI, -, -⟩ := _root_.S3.M17.exists_goodChartT holFDeriv_S3 T hT.rank hn S3d hb4
  obtain ⟨sℓ', hP, hchart⟩ := _root_.S3.G16.graphChartAtRSC_atT holFDeriv_S3 T hT.rank hn S3d ED hd
    (fun G hG _ => _root_.S3.CZ.chartNearZeroRS_of hn hG)
  have hΦ := BranchLib.generic_and
    (BranchLib.generic_and (ptFacts_trio hT S3d.Rsp G hG hsep) (hessPt_trio hT S3d.Rsp G hG hsep hb4))
    (hΨ G hG hsep)
  obtain ⟨C, htz, hinv, hzs, hSL⟩ := chartOpen_ptSubLog hn hG hsep hε he (hchart G hG hsep hCI) hΦ
    (fun t v h => h.1.1) (fun t v h => h.1.2)
  exact ⟨G, sℓ', hG, hsep, hP, C, htz, hinv, hzs, hSL⟩

end Chart

section Cover

/-- **the outputs of `chartSpec_circle`** (with `Ψ = ChartTriG` and the specialization off `cZ G sℓ' = 0`), bundled with
the chart `C` itself -/
structure CoverSpecT (T : Trio m₁ m₂ m₃) (S3d : S3Data T) (ED : EigenData T)
    (cZ : FocalChart m₁ m₂ m₃ → Fin ED.n → MvPolynomial (ZX m₁ m₂ m₃) ℂ)
    (Dx : Idx m₁ m₂ m₃ → Derivation ℂ (Kbar m₁ m₂ m₃) (Kbar m₁ m₂ m₃)) where
  G : FocalChart m₁ m₂ m₃
  hG : IsFocalChart T S3d.Rsp G
  hsep : S3.Sep G
  sℓ' : Fin ED.n
  s₀ : Fin ED.n
  hP : _root_.S3.O15.GraphPolar T S3d.Rsp ED sℓ'
  hs₀ : s₀ ∈ _root_.S3.O15.orbitSet ED sℓ'
  e : Fin 3 → Idx m₁ m₂ m₃
  he : ∀ i, listOf (e i) = i
  C : ChartOpen T G e ED (_root_.S3.O15.orbitSet ED sℓ') (CovPhi G T)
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
  hci : ∀ i j j', (tauF (Kbar m₁ m₂ m₃) T (D.b s₀ j) (D.b s₀ j') (Pi.single (e i) 1))⁻¹ ∈ specAlg f
  hKW : ∀ p ∈ Sp.V, Sp.KptF (D.b s₀) (D.hb s₀) p =
    (LinearMap.ker (T.Lt (C.tt p) (G.y (C.tt p) (C.vv p))).mulVecLin).map (scl T (C.tt p))
  HSub : PtSub T e Sp.V (Sp.KptF (D.b s₀) (D.hb s₀))
  HLog : PtLog T e Sp.V (Sp.KptF (D.b s₀) (D.hb s₀))
  J : PtJointData T Sp.V (fun t => Sp.KptF (D.b t) (D.hb t))


set_option maxHeartbeats 4000000 in
/-- **`chartSpec_circle` off a chosen polynomial, bundled** -/
theorem exists_coverSpecT {T : Trio m₁ m₂ m₃} (hT : ChartTrio T) (S3d : S3Data T) (hb4 : bDs T = bEs T)
    (ED : EigenData T) (hd : ∀ s, 1 ≤ ED.d s)
    (Dx : Idx m₁ m₂ m₃ → Derivation ℂ (Kbar m₁ m₂ m₃) (Kbar m₁ m₂ m₃)) (hDx : PdExt Dx)
    (cZ : FocalChart m₁ m₂ m₃ → Fin ED.n → MvPolynomial (ZX m₁ m₂ m₃) ℂ) (hcZ : ∀ G sℓ, cZ G sℓ ≠ 0) :
    Nonempty (CoverSpecT T S3d ED cZ Dx) := by
  classical
  have hn := hT.ne3
  set e : Fin 3 → Idx m₁ m₂ m₃ := _root_.S3.rep hn with he_def
  have he : ∀ i, listOf (e i) = i := _root_.S3.listOf_rep hn
  obtain ⟨G, sℓ', hG, hsep, hP, C, htt, hsec, hls, hSL⟩ := chartOpen_trio hT S3d hb4 ED hd he
    (fun G => ChartTriG G T) (chartTriG_trio hT S3d hb4)
  obtain ⟨L, rt, b, r₀, Y, A, hbL, hbK, hbsp, hbm, hY, hksp, hkmin, hAL, hArep, hω, hdist⟩ := exists_ptData ED
  set lamL : List (Kbar m₁ m₂ m₃) := (Finset.univ.image fun p : Fin ED.n × Idx m₁ m₂ m₃ =>
    ED.lam p.1 (fun b => if p.2 = b then 1 else 0)).toList with hlamL
  set tauL : List (Kbar m₁ m₂ m₃) := (Finset.univ.image fun p : (Σ t : Fin ED.n, Fin 3 × Fin (rt t) × Fin (rt t)) =>
    (tauF (Kbar m₁ m₂ m₃) T (b p.1 p.2.2.1) (b p.1 p.2.2.2) (Pi.single (e p.2.1) 1))⁻¹).toList with htauL
  set L₀ : List (Kbar m₁ m₂ m₃) := L ++ ((zF (Kbar m₁ m₂ m₃) T)⁻¹ :: (lamL ++ tauL)) with hL₀
  obtain ⟨k, f, hle, hcl, hSpec⟩ := BranchLib.branchDerivP Dx hDx _ (listFam L₀)
  have hm : ∀ x ∈ L₀, x ∈ specAlg f := fun x hx => hle (mem_specAlg_listFam hx)
  have hmemL : ∀ x ∈ L, x ∈ specAlg f := fun x hx => hm x (List.mem_append_left _ hx)
  have hzi : (zF (Kbar m₁ m₂ m₃) T)⁻¹ ∈ specAlg f := hm _ (List.mem_append_right _ List.mem_cons_self)
  have hlam : ∀ t a, ED.lam t (fun b => if a = b then 1 else 0) ∈ specAlg f := fun t a =>
    hm _ (List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_append_left _
      (Finset.mem_toList.2 (Finset.mem_image.2 ⟨(t, a), Finset.mem_univ _, rfl⟩)))))
  have htau : ∀ t i j j', (tauF (Kbar m₁ m₂ m₃) T (b t j) (b t j') (Pi.single (e i) 1))⁻¹ ∈ specAlg f :=
    fun t i j j' => hm _ (List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_append_right _
      (Finset.mem_toList.2 (Finset.mem_image.2 ⟨⟨t, i, j, j'⟩, Finset.mem_univ _, rfl⟩)))))
  have hb : ∀ t j a, b t j a ∈ specAlg f := fun t j a => hmemL _ (hbL t j a)
  set hk : Fin r₀ → Idx m₁ m₂ m₃ → Kbar m₁ m₂ m₃ := fun j => toBar fun a => algebraMap _ (Kzx m₁ m₂ m₃) (Y j a)
    with hhk
  have hkm : ∀ j a, hk j a ∈ specAlg f := fun j a => polyBar'_mem f (Y j a)
  have hkK : ∀ j, hk j ∈ kerF (Kbar m₁ m₂ m₃) T := fun j => toBar_mem (hY j)
  have hbm' : ∀ t, ∃ e : Fin (rt t) → Idx m₁ m₂ m₃, (Matrix.of fun i j => b t i (e j)).det ≠ 0 ∧
      (Matrix.of fun i j => b t i (e j)).det⁻¹ ∈ specAlg f := fun t =>
    let ⟨e, h1, h2⟩ := hbm t; ⟨e, h1, hmemL _ h2⟩
  have hkmin' : ∃ e : Fin r₀ → Idx m₁ m₂ m₃, (Matrix.of fun i j => hk i (e j)).det ≠ 0 ∧
      (Matrix.of fun i j => hk i (e j)).det⁻¹ ∈ specAlg f :=
    let ⟨e, h1, h2⟩ := hkmin; ⟨e, h1, hmemL _ h2⟩
  have hA : ∀ j i l, A j i l ∈ specAlg f := fun j i l => hmemL _ (hAL j i l)
  have hω' : ∃ e₁ e₂ : Fin (contract (T.tauZ (zF (Kbar m₁ m₂ m₃) T)) (xF (Kbar m₁ m₂ m₃) T)).rank →
        Idx m₁ m₂ m₃,
      ((contract (T.tauZ (zF (Kbar m₁ m₂ m₃) T)) (xF (Kbar m₁ m₂ m₃) T)).submatrix e₁ e₂).det ≠ 0 ∧
      ((contract (T.tauZ (zF (Kbar m₁ m₂ m₃) T)) (xF (Kbar m₁ m₂ m₃) T)).submatrix e₁ e₂).det⁻¹ ∈
        specAlg f :=
    let ⟨e₁, e₂, h1, h2⟩ := hω; ⟨e₁, e₂, h1, hmemL _ h2⟩
  have hdist' : ∀ s s', s ≠ s' → ∃ j, ED.lam s (hk j) ≠ ED.lam s' (hk j) ∧
      (ED.lam s (hk j) - ED.lam s' (hk j))⁻¹ ∈ specAlg f := fun s s' hss =>
    let ⟨j, h1, h2⟩ := hdist s s' hss; ⟨j, h1, hmemL _ h2⟩
  have htop := hT.joint ED
  -- a specialization inside the chart, off `cZ G sℓ'`
  have hUo : IsOpen (C.U ∩ {q | MvPolynomial.eval q (cZ G sℓ') ≠ 0}) :=
    C.isOpen.inter (isOpen_ne_fun (MvPolynomial.continuous_eval _) continuous_const)
  have hUne : (C.U ∩ {q | MvPolynomial.eval q (cZ G sℓ') ≠ 0}).Nonempty := by
    obtain ⟨q, hq, hq'⟩ := S3.M17.exists_eval_ne_zero_of_open (cZ G sℓ') (hcZ G sℓ') C.U C.isOpen C.nonempty
    exact ⟨q, hq, hq'⟩
  obtain ⟨Sp₁, hV₁, hSD₁⟩ := hSpec _ hUo hUne
  have hV₁' : Sp₁.V ⊆ C.U := fun q hq => (hV₁ hq).1
  have facts := ptJoint_facts_of_spec Sp₁ hzi hlam rt b hb hbK hbsp hbm' hk hkm hkK hksp hkmin' A hA hArep hω'
    hdist' htop
  obtain ⟨s₀, hs₀, W, hW, hne, hWV, hKW⟩ := exists_cover_of_jointK hG C (fun t v h => h.1.1) Sp₁ hV₁' hlam rt b
    hb (fun q hq => (facts q hq).1) (fun q hq t => (facts q hq).2.1 t) (fun q hq t => (facts q hq).2.2.2.2.1 t)
  set Sp := Sp₁.restrict hW hne hWV with hSp
  have hWU : Sp.V ⊆ C.U := hWV.trans hV₁'
  have hoff : ∀ q ∈ Sp.V, MvPolynomial.eval q (cZ G sℓ') ≠ 0 := fun q hq => (hV₁ (hWV hq)).2
  obtain ⟨HSub, HLog⟩ := hSL Sp.V (Sp.KptF (b s₀) (hb s₀)) hW hWU hKW
  let D : ActPtData ED f :=
    { hzi := hzi, hlam := hlam, rt := rt, b := b, hb := hb, hbK := hbK, hbsp := hbsp, hbm := hbm', r₀ := r₀,
      hk := hk, hkm := hkm, hkK := hkK, hksp := hksp, hkmin := hkmin', A := A, hA := hA, hArep := hArep,
      hω := hω', hdist := hdist', htop := htop }
  exact ⟨{ G := G, hG := hG, hsep := hsep, sℓ' := sℓ', s₀ := s₀, hP := hP, hs₀ := hs₀, e := e, he := he,
            C := C, htt := htt, hsec := hsec, hls := hls, k := k, f := f, Sp := Sp, hV := hWU, hoff := hoff,
            hcl := hcl, hSD := Sp₁.specDeriv_restrict hSD₁ hW hne hWV, D := D,
            hci := fun i j j' => htau s₀ i j j', hKW := hKW, HSub := HSub, HLog := HLog,
            J := ptJointData_of_spec Sp hzi hlam rt b hb hbK hbsp hbm' hk hkm hkK hksp hkmin' A hA hArep hω'
              hdist' htop }⟩


end Cover

section ActCover

/-- `ActCoverPiece` with the points `chartPt a`, `a ∈ Ω`, inside the specialization -/
def ActCoverPiece2T (T : Trio m₁ m₂ m₃) (S3d : S3Data T) (ED : EigenData T) : Prop :=
  ∀ (cZ : FocalChart m₁ m₂ m₃ → Fin ED.n → MvPolynomial (ZX m₁ m₂ m₃) ℂ), (∀ G sℓ, cZ G sℓ ≠ 0) →
  ∀ (Dx : Idx m₁ m₂ m₃ → Derivation ℂ (Kbar m₁ m₂ m₃) (Kbar m₁ m₂ m₃)) (C : CoverSpecT T S3d ED cZ Dx),
  ∀ p ∈ C.Sp.V,
    ∃ (ρ : ℂ) (vs : Fin 3 → Idx m₁ m₂ m₃ → ℂ) (A : Fin 3 → Module.End ℂ (Idx m₁ m₂ m₃ → ℂ)),
      PtFacts C.G T (C.C.tt p) (C.C.vv p) ρ ∧
      ∃ (F : ChartTriFacts C.G T (C.C.tt p) (C.C.vv p) ρ vs A) (Ω : Set (Fin 3 → ℂ)),
        IsOpen Ω ∧ Ω.Nonempty ∧ (∀ a ∈ Ω, ∀ θ ∈ Set.Icc (0 : ℝ) 1, Iso3.GoodA F (cZ C.G C.sℓ') (Iso3.rot θ a)) ∧
        (∀ a ∈ Ω, Iso3.chartPt C.G T (C.C.tt p) (C.C.vv p) vs a ∈ C.Sp.V) ∧
        ∀ a ∈ Ω, ∃ Lam, S3.G16.BranchVal ED (Iso3.chartPt C.G T (C.C.tt p) (C.C.vv p) vs a) Lam ∧
          ∃ s₀ ∈ _root_.S3.O15.orbitSet ED C.sℓ', ∀ h₀ ∈ C.G.H0 T (C.C.tt p) (C.C.vv p), ∀ β : ℂ,
            ∑ i, Lam s₀ i * S3.G16.Zt T (C.C.tt p) (h₀ + β • Iso3.wOf vs a) i = β

set_option maxHeartbeats 8000000 in
/-- **(v) the assembly at the cover points**, with `chartPt a ∈ Sp.V` on `Ω` -/
theorem actCover_trio (T : Trio m₁ m₂ m₃) (S3d : S3Data T) (ED : EigenData T) :
    ActCoverPiece2T T S3d ED := by
  classical
  intro cZ hcZ Dx C p hp
  have hpU : p ∈ C.C.U := C.hV hp
  set t := C.C.tt p with ht_def
  set v := C.C.vv p with hv_def
  set w0 := C.C.ww p with hw0_def
  obtain ⟨⟨⟨ρ, PF⟩, -⟩, ρ', vs₁, A₁, CF₁⟩ := C.C.hΦ p hpU
  have hρ : ρ' = ρ := rho_unique PF CF₁
  subst hρ
  -- (1) shift the lifts so that `ww p = Σ a⁰_m vs_m`
  set a0 : Fin 3 → ℂ := C.G.nu t v w0 with ha0_def
  have ha0 : ∀ i, a0 i ≠ 0 := C.C.hν p hpU
  have hw0K : w0 ∈ C.G.Kker T t v := C.C.hwK p hpU
  set r := w0 - Iso3.wOf vs₁ a0 with hr_def
  have hrK : r ∈ C.G.Kker T t v := by
    show r ∈ Ksub C.G T t v
    exact (Ksub C.G T t v).sub_mem hw0K (Iso3.wOf_mem CF₁ a0)
  have hνr : C.G.nu t v r = 0 := by
    rw [hr_def, ← nuL_apply, map_sub, nuL_apply, nuL_apply, Iso3.nu_wOf CF₁ a0, sub_self]
  obtain ⟨A, CF⟩ := CF₁.shift0 hrK hνr (a0 0)⁻¹
  set vs : Fin 3 → Idx m₁ m₂ m₃ → ℂ := fun j => if j = 0 then vs₁ 0 + (a0 0)⁻¹ • r else vs₁ j with hvs_def
  have hw0 : Iso3.wOf vs a0 = w0 := by
    have e1 : Iso3.wOf vs a0 = Iso3.wOf vs₁ a0 + (a0 0 * (a0 0)⁻¹) • r := by
      simp only [Iso3.wOf, hvs_def, Fin.sum_univ_three]
      simp only [Fin.isValue, if_true, show (1 : Fin 3) ≠ 0 by decide, show (2 : Fin 3) ≠ 0 by decide,
        if_false, smul_add, mul_smul]
      abel
    rw [e1, mul_inv_cancel₀ (ha0 0), one_smul, hr_def, add_sub_cancel]
  -- (2) the points `P(a)`
  set Pt : (Fin 3 → ℂ) → ZX m₁ m₂ m₃ → ℂ := fun a => Iso3.chartPt C.G T t v vs a with hPt_def
  have hPt0 : Pt a0 = p := by
    funext o
    rcases o with _ | b
    · exact (C.C.hz p hpU).symm
    · show S3.G16.Zt T t (C.G.y t v + Iso3.wOf vs a0) b = p (some b)
      rw [hw0]
      exact (congrFun (C.C.hx p hpU) b).symm
  have hPc : Continuous Pt := by
    refine continuous_pi fun o => ?_
    have e : (fun a => Pt a o) = fun a => MvPolynomial.eval a (Iso3.chartPoly C.G T t v vs o) :=
      funext fun a => (Iso3.eval_chartPoly a o).symm
    rw [e]
    exact MvPolynomial.continuous_eval _
  -- (3) a ball of `a` with `P(a) ∈ Sp.V` and `a₁a₂a₃ ≠ 0`
  set O : Set (Fin 3 → ℂ) := Pt ⁻¹' C.Sp.V ∩ ⋂ i, {a | a i ≠ 0} with hO_def
  have hOo : IsOpen O :=
    (C.Sp.isOpen.preimage hPc).inter (isOpen_iInter_of_finite fun i =>
      isOpen_ne_fun (continuous_apply i) continuous_const)
  have ha0O : a0 ∈ O := ⟨by show Pt a0 ∈ C.Sp.V; rw [hPt0]; exact hp, Set.mem_iInter.2 fun i => ha0 i⟩
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hOo a0 ha0O
  set N := Metric.ball a0 ε with hN_def
  have hNq : ∀ a ∈ N, Pt a ∈ C.Sp.V := fun a ha => (hball ha).1
  have hNa : ∀ a ∈ N, ∀ i, a i ≠ 0 := fun a ha i => Set.mem_iInter.1 (hball ha).2 i
  -- (4) the pointwise facts of the specialization
  have facts := ptJoint_facts_of_spec_P C.Sp C.D.hzi C.D.hlam C.D.rt C.D.b C.D.hb C.D.hbK C.D.hbsp C.D.hbm C.D.hk
    C.D.hkm C.D.hkK C.D.hksp C.D.hkmin C.D.A C.D.hA C.D.hArep C.D.hω C.D.hdist C.D.htop
  -- (5) `dim ptKer = dim H₀ + 1` (at `p`, hence on `Sp.V`)
  have hfin : ∀ x, finrank ℂ (ptKer T (Complex.exp t) (scl T t x)) =
      finrank ℂ (LinearMap.ker (T.Lt t x).mulVecLin) := fun x => by
    rw [ptKer_sclE]; exact LinearEquiv.finrank_map_eq _ _
  have hνw0 : C.G.nu t v w0 ≠ 0 := fun h => ha0 0 (by rw [ha0_def, h]; rfl)
  have hr0 : C.D.r₀ = finrank ℂ (H0s C.G T t v) + 1 := by
    have h1 := (facts p hp).2.2.1
    have e : ptKer T (p none) (fun b => p (some b)) =
        ptKer T (Complex.exp t) (scl T t (C.G.y t v + w0)) := by
      rw [C.C.hz p hpU, C.C.hx p hpU]
    rw [e, hfin, ker_eq_sup (C.C.hker p hpU), finrank_sup_span hνw0] at h1
    exact h1.symm
  have h0H : (0 : Idx m₁ m₂ m₃ → ℂ) ∈ C.G.H0 T t v := mem_H0s.1 (Submodule.zero_mem _)
  -- (6) at every `a` of the ball: maximal rank, and the label of `e^{tb}K` exists and is unique
  set Lp : ∀ (a : Fin 3 → ℂ), Pt a ∈ C.Sp.V → Fin ED.n → Prop := fun a hq s =>
    ∀ h₀ ∈ C.G.H0 T t v, ∀ c : ℂ,
      C.Sp.lamPt hq (ED.lam s) (C.D.hlam s) (scl T t (h₀ + c • Iso3.wOf vs a)) = c with hLp_def
  have perA : ∀ a ∈ N, ∀ hq : Pt a ∈ C.Sp.V, (∃ s, Lp a hq s) ∧ ∀ s s', Lp a hq s → Lp a hq s' → s = s' := by
    intro a ha hq
    have hνa : C.G.nu t v (Iso3.wOf vs a) ≠ 0 := by
      rw [Iso3.nu_wOf CF a]; intro h; exact hNa a ha 0 (by rw [h]; rfl)
    have hwa := Iso3.wOf_mem CF a
    have hfa := facts (Pt a) hq
    have hle : H0s C.G T t v ⊔ Submodule.span ℂ {Iso3.wOf vs a} ≤
        LinearMap.ker (T.Lt t (C.G.y t v + Iso3.wOf vs a)).mulVecLin := by
      refine sup_le (fun h hh => ?_) ((Submodule.span_singleton_le_iff_mem _ _).2 ?_)
      · have := PF.ker_ge hwa (mem_H0s.1 hh) 0
        rwa [zero_smul, add_zero] at this
      · have := PF.ker_ge hwa h0H 1
        rwa [one_smul, zero_add] at this
    have heq : LinearMap.ker (T.Lt t (C.G.y t v + Iso3.wOf vs a)).mulVecLin =
        H0s C.G T t v ⊔ Submodule.span ℂ {Iso3.wOf vs a} := by
      refine (Submodule.eq_of_le_of_finrank_eq hle ?_).symm
      have ePt : ptKer T ((Pt a) none) (fun b => (Pt a) (some b)) =
          ptKer T (Complex.exp t) (scl T t (C.G.y t v + Iso3.wOf vs a)) := rfl
      rw [finrank_sup_span hνa, ← hr0, ← hfa.2.2.1, ePt, hfin (C.G.y t v + Iso3.wOf vs a)]
    have hkerA : ∀ h, T.Lt t (C.G.y t v + Iso3.wOf vs a) *ᵥ h = 0 ↔
        ∃ h₀ ∈ C.G.H0 T t v, ∃ c : ℂ, h = h₀ + c • Iso3.wOf vs a := by
      intro h
      have e : T.Lt t (C.G.y t v + Iso3.wOf vs a) *ᵥ h = 0 ↔
          h ∈ LinearMap.ker (T.Lt t (C.G.y t v + Iso3.wOf vs a)).mulVecLin := Iff.rfl
      rw [e, heq, Submodule.mem_sup]
      constructor
      · rintro ⟨h₀, h₀H, u, hu, rfl⟩
        obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hu
        exact ⟨h₀, h₀H, c, rfl⟩
      · rintro ⟨h₀, h₀H, c, rfl⟩
        exact ⟨h₀, h₀H, c • Iso3.wOf vs a, Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _), rfl⟩
    have hinvA := hinv_of_kerA PF CF hwa (Iso3.represents_wOf CF a) hkerA
    have hlt : finrank ℂ (ptKer T (Complex.exp t) (scl T t (C.G.y t v + Iso3.wOf vs a))) <
        finrank ℂ ((Ksub C.G T t v).map
          (sclE T t : (Idx m₁ m₂ m₃ → ℂ) →ₗ[ℂ] (Idx m₁ m₂ m₃ → ℂ))) := by
      rw [hfin, heq, finrank_sup_span hνa, LinearEquiv.finrank_map_eq, finrank_K PF]
      exact Nat.add_lt_add_left (by norm_num : 1 < 3) _
    have hsum : ∑ s, finrank ℂ (ptJoint T (Complex.exp t) (scl T t (C.G.y t v + Iso3.wOf vs a))
          (C.Sp.lamPt hq (ED.lam s) (C.D.hlam s))) +
        finrank ℂ (ptKer T (Complex.exp t) (scl T t (C.G.y t v + Iso3.wOf vs a))) =
        finrank ℂ (Idx m₁ m₂ m₃ → ℂ) + Fintype.card (Fin ED.n) *
          finrank ℂ (ptKer T (Complex.exp t) (scl T t (C.G.y t v + Iso3.wOf vs a))) := by
      have h1 : ∀ s, finrank ℂ (ptJoint T (Complex.exp t) (scl T t (C.G.y t v + Iso3.wOf vs a))
          (C.Sp.lamPt hq (ED.lam s) (C.D.hlam s))) = C.D.rt s := fun s => by
        rw [← hfa.2.1 s, hfa.2.2.2.2.2.1 s]; rfl
      have h2 : finrank ℂ (ptKer T (Complex.exp t) (scl T t (C.G.y t v + Iso3.wOf vs a))) = C.D.r₀ :=
        hfa.2.2.1
      rw [Finset.sum_congr rfl fun s _ => h1 s, h2, finrank_fintype_fun_eq_card, Fintype.card_fin]
      exact hfa.2.2.2.2.2.2
    obtain ⟨-, -, -, -, -, ⟨s, hs⟩, -, -, -⟩ := ptJoint_typesJ PF CF hwa hνa (Iso3.represents_wOf CF a) hinvA
      (fun s => C.Sp.lamPt hq (ED.lam s) (C.D.hlam s)) hfa.2.2.2.2.1 hlt hsum
    refine ⟨⟨s, klabel PF hwa hfa.1 _ hs hlt⟩, fun s s' h1 h2 => hfa.2.2.2.1 s s' fun h hh => ?_⟩
    have hh' : h ∈ ptKer T (Complex.exp t) (scl T t (C.G.y t v + Iso3.wOf vs a)) := hh
    rw [ptKer_scl, Submodule.mem_map] at hh'
    obtain ⟨k, hk, rfl⟩ := hh'
    obtain ⟨h₀, h₀H, c, rfl⟩ := (hkerA k).1 hk
    rw [h1 h₀ h₀H c, h2 h₀ h₀H c]
  -- (7) the values as functions of `a`, and the label at `a⁰` (`ℓ ∈ Δ` at `p`: `ChartOpen.hval`)
  set Lf : (Fin 3 → ℂ) → Fin ED.n → Idx m₁ m₂ m₃ → ℂ := fun a s i =>
    C.Sp.fn (ED.lam s (fun b => if i = b then 1 else 0)) (C.D.hlam s i) (Pt a) with hLf_def
  have hLf : ∀ a (hq : Pt a ∈ C.Sp.V) s i, Lf a s i = C.Sp.val hq _ (C.D.hlam s i) := by
    intro a hq s i; simp only [hLf_def, Spec.fn, dif_pos hq]
  have hlamLf : ∀ a (hq : Pt a ∈ C.Sp.V) s d,
      C.Sp.lamPt hq (ED.lam s) (C.D.hlam s) d = ∑ i, Lf a s i * d i := by
    intro a hq s d
    show ∑ i, d i * C.Sp.val hq _ (C.D.hlam s i) = _
    exact Finset.sum_congr rfl fun i _ => by rw [hLf a hq s i, mul_comm]
  set Lg : (Fin 3 → ℂ) → Fin ED.n → Prop := fun a s => ∀ h₀ ∈ C.G.H0 T t v, ∀ c : ℂ,
    ∑ i, Lf a s i * S3.G16.Zt T t (h₀ + c • Iso3.wOf vs a) i = c with hLg_def
  have hLgLp : ∀ a (hq : Pt a ∈ C.Sp.V) s, Lg a s ↔ Lp a hq s := by
    intro a hq s
    constructor
    · intro H h₀ hh c; rw [hlamLf a hq s]; exact H h₀ hh c
    · intro H h₀ hh c; have h := H h₀ hh c; rw [hlamLf a hq s] at h; exact h
  have hBV : ∀ a (hq : Pt a ∈ C.Sp.V), S3.G16.BranchVal ED (Pt a) (Lf a) := by
    intro a hq
    have e : Lf a = fun s i => C.Sp.val hq _ (C.D.hlam s i) := funext fun s => funext fun i => hLf a hq s i
    rw [e]
    exact Spec.branchVal (ED := ED) C.Sp C.D.hlam hq
  obtain ⟨s₀, hs₀, hv0⟩ := C.C.hval p hpU _ (Spec.branchVal (ED := ED) C.Sp C.D.hlam hp)
  have hLg0 : Lg a0 s₀ := by
    intro h₀ hh c
    refine Eq.trans ?_ (hv0 h₀ hh c)
    rw [hw0]
    refine Finset.sum_congr rfl fun i _ => ?_
    have e : Lf a0 s₀ i = C.Sp.val hp _ (C.D.hlam s₀ i) := by
      simp only [hLf_def]; rw [hPt0]; simp only [Spec.fn, dif_pos hp]
    rw [e]; rfl
  -- (8) the label is constant on the ball (`index_const` along segments)
  have hLgN : ∀ a ∈ N, Lg a s₀ := by
    intro a ha
    set γ : ℝ → Fin 3 → ℂ := fun τ => a0 + τ • (a - a0) with hγ
    have hγN : ∀ τ ∈ Set.Icc (0 : ℝ) 1, γ τ ∈ N := fun τ hτ =>
      (convex_ball a0 ε).add_smul_sub_mem (Metric.mem_ball_self hε) ha hτ
    have hγc : Continuous γ := continuous_const.add (continuous_id.smul continuous_const)
    have hγc' : Continuous fun τ : Set.Icc (0 : ℝ) 1 => γ τ := hγc.comp continuous_subtype_val
    have hfc : ∀ s i, Continuous fun τ : Set.Icc (0 : ℝ) 1 => Lf (γ τ) s i := fun s i =>
      ((C.Sp.differentiableOn_fn _ (C.D.hlam s i)).continuousOn).comp_continuous (hPc.comp hγc')
        (fun τ => hNq _ (hγN τ τ.2))
    have hzc : ∀ (h₀ : Idx m₁ m₂ m₃ → ℂ) (c : ℂ) (i : Idx m₁ m₂ m₃),
        Continuous fun τ : Set.Icc (0 : ℝ) 1 => S3.G16.Zt T t (h₀ + c • Iso3.wOf vs (γ τ)) i := by
      intro h₀ c i
      simp only [S3.G16.Zt, Iso3.wOf, Pi.add_apply, Pi.smul_apply, Finset.sum_apply, smul_eq_mul]
      exact continuous_const.mul (continuous_const.add (continuous_const.mul (continuous_finsetSum _
        fun m _ => ((continuous_apply m).comp hγc').mul continuous_const)))
    let S : Fin ED.n → Set (Set.Icc (0 : ℝ) 1) := fun s => {τ | Lg (γ τ) s}
    have hcl : ∀ s, IsClosed (S s) := by
      intro s
      have e : S s = ⋂ (h₀ : Idx m₁ m₂ m₃ → ℂ) (_ : h₀ ∈ C.G.H0 T t v) (c : ℂ),
          {τ : Set.Icc (0 : ℝ) 1 | ∑ i, Lf (γ τ) s i * S3.G16.Zt T t (h₀ + c • Iso3.wOf vs (γ τ)) i = c} := by
        ext τ; simp only [Set.mem_iInter]; exact Iff.rfl
      rw [e]
      exact isClosed_iInter fun h₀ => isClosed_iInter fun _ => isClosed_iInter fun c =>
        isClosed_eq (continuous_finsetSum _ fun i _ => (hfc s i).mul (hzc h₀ c i)) continuous_const
    have hdis : ∀ s s', s ≠ s' → ∀ τ, τ ∈ S s → τ ∉ S s' := fun s s' hne τ h1 h2 =>
      hne ((perA _ (hγN τ τ.2) (hNq _ (hγN τ τ.2))).2 s s' ((hLgLp _ _ s).1 h1) ((hLgLp _ _ s').1 h2))
    have hcov : ∀ τ, ∃ s, τ ∈ S s := fun τ =>
      let ⟨s, hs⟩ := (perA _ (hγN τ τ.2) (hNq _ (hγN τ τ.2))).1
      ⟨s, (hLgLp _ _ s).2 hs⟩
    have h0 : (⟨0, by simp⟩ : Set.Icc (0 : ℝ) 1) ∈ S s₀ := by
      show Lg (γ 0) s₀
      have e : γ 0 = a0 := by simp [hγ]
      rw [e]; exact hLg0
    have h1 := Iso3.index_const S hcl hdis hcov h0 ⟨1, by simp⟩
    have e : γ 1 = a := by simp [hγ]
    show Lg a s₀
    rw [← e]; exact h1
  -- (9) the open set `Ω`
  obtain ⟨P, hP, hP0⟩ := Iso3.exists_goodPoly CF (cZ C.G C.sℓ')
  have hS : Iso3.SliceOff C.G T t v vs (cZ C.G C.sℓ') :=
    ⟨a0, by show MvPolynomial.eval (Pt a0) _ ≠ 0; rw [hPt0]; exact C.hoff p hp⟩
  obtain ⟨a1, ha1N, ha1⟩ := exists_loop_near (hP0 hS) Metric.isOpen_ball (Metric.nonempty_ball.2 hε)
  exact ⟨ρ', vs, A, PF, CF, Iso3.loopSet P ∩ N, (Iso3.loopSet_isOpen P).inter Metric.isOpen_ball,
    ⟨a1, ha1, ha1N⟩, fun a ha θ hθ => (hP _).2 (ha.1 θ hθ), fun a ha => hNq a ha.2,
    fun a ha => ⟨Lf a, hBV a (hNq a ha.2), s₀, hs₀, hLgN a ha.2⟩⟩


end ActCover

section Inputs

set_option maxHeartbeats 1600000 in
/-- **`ChartActive` at chart points carrying an `Ω`**, from the pointwise plane hypotheses on `Ω` and (A5) -/
theorem chartActive_of_omegaPtT {T : Trio m₁ m₂ m₃} {ED : EigenData T} {Δ : Finset (Fin ED.n)}
    (hA5 : ∀ s ∈ Δ, Iso3.OrbitFieldsPt ED s) (sℓ : Fin ED.n)
    (hsΔ : sℓ ∈ Δ) (G : FocalChart m₁ m₂ m₃) :
    ∃ cZ : MvPolynomial (ZX m₁ m₂ m₃) ℂ, cZ ≠ 0 ∧
      ∀ (t : ℂ) (v : Idx m₁ m₂ m₃ → ℂ) (ρ : ℂ) (vs : Fin 3 → Idx m₁ m₂ m₃ → ℂ)
        (A : Fin 3 → Module.End ℂ (Idx m₁ m₂ m₃ → ℂ)) (F : ChartTriFacts G T t v ρ vs A),
        PtFacts G T t v ρ → G.Pt t v → ∀ Ω : Set (Fin 3 → ℂ), IsOpen Ω → Ω.Nonempty →
        (∀ a ∈ Ω, ∀ θ ∈ Set.Icc (0 : ℝ) 1, Iso3.GoodA F cZ (Iso3.rot θ a)) →
        (∀ a ∈ Ω, PlanePtAt ED sℓ F a) →
        (∀ a ∈ Ω, ∃ Lam, S3.G16.BranchVal ED (Iso3.chartPt G T t v vs a) Lam ∧
          ∃ s₀ ∈ _root_.S3.O15.orbitSet ED sℓ, ∀ h₀ ∈ G.H0 T t v, ∀ β : ℂ,
            ∑ i, Lam s₀ i * S3.G16.Zt T t (h₀ + β • Iso3.wOf vs a) i = β) →
        ChartActive F := by
  obtain ⟨cO, hcO, N, Y, hY, hO⟩ := hA5 sℓ hsΔ
  obtain ⟨cC, hcC, hC⟩ := Iso3.ptComplete ED G
  obtain ⟨cL, hcL, hloop⟩ := Iso3.loop_of sℓ (pathBranch m₁ m₂ m₃) (Iso3.ptDistinct ED) (Iso3.ptComplete ED G)
  refine ⟨cL * (cO * cC), mul_ne_zero hcL (mul_ne_zero hcO hcC),
    fun t v ρ vs A F PF hPt Ω hΩ hne hgood hpl hgr => ⟨Ω, hΩ, hne, fun a ha => ?_, fun a ha => ?_⟩⟩
  · have h := (hgood a ha 0 (by simp)).1
    rwa [Iso3.rot_zero] at h
  have hA : Iso3.GoodA F (cL * (cO * cC)) a := by
    have h := hgood a ha 0 (by simp)
    rwa [Iso3.rot_zero] at h
  have hGP := Iso3.goodPt_of_goodA F PF hPt hA
  obtain ⟨Lam, hLam, hGr⟩ := hgr a ha
  have hAO := hA.mul_right.mul_left
  have hAC := hA.mul_right.mul_right
  refine ⟨Iso3.Act ED sℓ F a, fun μ ψ hAct => Iso3.plane_at F a (hpl a ha).1 (hpl a ha).2 μ ψ hAct, ?_,
    hloop t v ρ vs A F PF hPt (cO * cC) a (hgood a ha)⟩
  exact Iso3.two_at F a hGP hY Lam hLam (hC t v ρ vs A F PF a hGP hAC.2.1 Lam hLam)
    (hO _ hAO.2.1 Lam hLam).1 (hO _ hAO.2.1 Lam hLam).2 hGr

set_option maxHeartbeats 1600000 in
/-- **the chart inputs at the distinguished eigenform from `IsPositiveActive` and the trio form of (A4)** -/
theorem chartInputs_trio {T : Trio m₁ m₂ m₃} (hT : ChartTrio T) (S3d : S3Data T) (hb4 : bDs T = bEs T)
    (ED : EigenData T) (hd : ∀ s, 1 ≤ ED.d s)
    (Dx : Idx m₁ m₂ m₃ → Derivation ℂ (Kbar m₁ m₂ m₃) (Kbar m₁ m₂ m₃)) (hDx : PdExt Dx)
    {Δ : Finset (Fin ED.n)} (hA5 : ∀ s ∈ Δ, Iso3.OrbitFieldsPt ED s)
    (hd1 : ∀ s ∈ Δ, ED.d s = 1) (h4 : PlanePtTrio)
    (horb : ED.IsOrbit ↑Δ)
    (hsubΔ : ∀ s', _root_.S3.O15.GraphPolar T S3d.Rsp ED s' → _root_.S3.O15.orbitSet ED s' ⊆ ↑Δ)
    {sℓ : Fin ED.n} (hℓ : sℓ ∈ Δ) :
    ∃ N : DistNormal ED sℓ, DistConst ED Dx sℓ ∧ DistLog N Dx ∧ DistSub N Dx := by
  classical
  have key : ∀ (G : FocalChart m₁ m₂ m₃) (s : Fin ED.n), ∃ c : MvPolynomial (ZX m₁ m₂ m₃) ℂ, c ≠ 0 ∧
      (s ∈ Δ → ∀ (t : ℂ) (v : Idx m₁ m₂ m₃ → ℂ) (ρ : ℂ) (vs : Fin 3 → Idx m₁ m₂ m₃ → ℂ)
        (A : Fin 3 → Module.End ℂ (Idx m₁ m₂ m₃ → ℂ)) (F : ChartTriFacts G T t v ρ vs A),
        PtFacts G T t v ρ → G.Pt t v → ∀ Ω : Set (Fin 3 → ℂ), IsOpen Ω → Ω.Nonempty →
        (∀ a ∈ Ω, ∀ θ ∈ Set.Icc (0 : ℝ) 1, Iso3.GoodA F c (Iso3.rot θ a)) →
        (∀ a ∈ Ω, PlanePtAt ED s F a) →
        (∀ a ∈ Ω, ∃ Lam, S3.G16.BranchVal ED (Iso3.chartPt G T t v vs a) Lam ∧
          ∃ s₀ ∈ _root_.S3.O15.orbitSet ED s, ∀ h₀ ∈ G.H0 T t v, ∀ β : ℂ,
            ∑ i, Lam s₀ i * S3.G16.Zt T t (h₀ + β • Iso3.wOf vs a) i = β) →
        ChartActive F) := by
    intro G s
    by_cases h : s ∈ Δ
    · obtain ⟨c, hc, H⟩ := chartActive_of_omegaPtT hA5 s h G
      exact ⟨c, hc, fun _ => H⟩
    · exact ⟨1, one_ne_zero, fun h' => absurd h' h⟩
  choose cZ hcZ hact using key
  obtain ⟨C⟩ := exists_coverSpecT hT S3d hb4 ED hd Dx hDx cZ hcZ
  set CC := C.C.toCover (fun t v h => h.1.1) C.hV C.hKW with hCC
  have hsℓ : C.sℓ' ∈ Δ := hsubΔ _ C.hP (_root_.S3.O15.mem_orbitSet_self ED C.sℓ')
  have hAct : ∀ p ∈ C.Sp.V, ∃ (ρ' : ℂ) (vs : Fin 3 → Idx m₁ m₂ m₃ → ℂ)
      (A : Fin 3 → Module.End ℂ (Idx m₁ m₂ m₃ → ℂ)) (CF : ChartTriFacts C.G T (CC.tt p) (CC.vv p) ρ' vs A),
      ChartActive CF := by
    intro p hp
    obtain ⟨ρ, vs, A, PF, F, Ω, hΩ, hne, hgood, hin, hgr⟩ := actCover_trio T S3d ED cZ hcZ Dx C p hp
    have hPt := C.C.hPt p (C.hV hp)
    refine ⟨ρ, vs, A, F, hact C.G C.sℓ' hsℓ _ _ ρ vs A F PF hPt Ω hΩ hne hgood (fun a ha => ?_) hgr⟩
    have hA : Iso3.GoodA F (cZ C.G C.sℓ') a := by
      have h := hgood a ha 0 (by simp)
      rwa [Iso3.rot_zero] at h
    exact h4 T hT ED C.sℓ' (fun s hs => hd1 s (hsubΔ _ C.hP hs)) C.Sp C.D C.G _ _ ρ vs A
      PF F a (Iso3.goodPt_of_goodA F PF hPt hA) (hin a ha) (hgr a ha)
  have HC := HC_of_cover_active C.Sp C.D.rt C.D.b C.D.hb C.s₀ C.J CC (fun p hp => C.C.hwK p (C.hV hp))
    (fun p hp => C.C.hker p (C.hV hp)) hAct
  have h₀ := chartInputs_of_spec C.Sp C.hcl C.hSD C.e C.he C.D.rt C.D.b C.D.hb C.D.hbK C.D.hbsp C.D.hzi C.s₀ C.hci
    (HN_of_cover C.Sp (C.D.b C.s₀) (C.D.hb C.s₀) CC) C.HSub C.HLog HC
  exact chartInputs_conj hDx horb (hsubΔ _ C.hP C.hs₀) hℓ h₀


end Inputs

end S45

end Circle
