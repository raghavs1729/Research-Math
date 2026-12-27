import P.S45.CIActDefs
import P.S45.CIChartInputs
import P.S45.Iso3Main
import P.S45.Iso3Two
import P.S45.Iso3PtComplete
import P.S45.Iso3PtDistinct
import P.S45.BranchLibPath
import P.S3.Mult17Point

/-!
# S45/CIActGlue — gap_Act from its frozen pieces

* `chartTriG_generic`: `ChartTriFacts` on generic sub-charts (`chartTriFacts_generic'`), the `Ψ` of the cover.
* `exists_coverSpec`: `chartSpec_circle` with `Ψ = ChartTriG` and the specialization off a polynomial `cZ G sℓ'`
  chosen as a function of the chart and the graph eigenform, bundled with the chart as a `CoverSpec`.
* `chartActive_of_omega`: the reduction (`Iso3.chartActiveReductionAt`) with `GraphPt` replaced by the
  distinguished form on `Ω` (pointwise, `Iso3.two_at`), from (A4) and (A5): `∃ cZ ≠ 0`, `ChartActive F` at every
  chart point with `PtFacts` and a nonempty open `Ω` of `GoodA` circles carrying the distinguished form. The loop
  is `loop_of` with `pathBranch`, `ptDistinct`, `ptComplete`.
* `chartInputs_circle_act`: `chartInputs_circle` with `hAct` replaced by `ActPieces MM S3d ED Δ`.
-/

open Matrix Module MvPolynomial

noncomputable section

namespace Circle

namespace S45

variable {m₁ m₂ m₃ : ℕ}

/-- `ChartTriFacts` holds on generic sub-charts of every separated focal chart -/
theorem chartTriG_generic (hU : UnitaryRankBound) (hstrip : StripTheorem) (MM : MatchedMinimum m₁ m₂ m₃)
    (S3d : S3Data MM.T) (hb4 : bDs MM.T = bEs MM.T) :
    ∀ G, IsFocalChart MM.T S3d.Rsp G → S3.Sep G → BranchLib.OnGenericSub G (ChartTriG G MM.T) := by
  intro G hG hsep
  obtain ⟨c, hc, H⟩ := chartTriFacts_generic' hU hstrip MM S3d.Rsp G hG hsep hb4
  refine ⟨c, hc, fun x hx hxρ => ?_⟩
  obtain ⟨δ, hδ, -, ρ, H'⟩ := H x hx hxρ
  refine ⟨δ, hδ, fun t v hp => ?_⟩
  obtain ⟨vs, A, CF⟩ := H' t v hp
  exact ⟨ρ t v, vs, A, ⟨CF.hν, CF.hθ, CF.hrad, CF.hrep, CF.hsa, CF.hvs, CF.hνvs, CF.hA, CF.h2, CF.h3⟩⟩

set_option maxHeartbeats 4000000 in
/-- **`chartSpec_circle` off a chosen polynomial, bundled** -/
theorem exists_coverSpec (hHol : S3.HolFDeriv) (hU : UnitaryRankBound) (hstrip : StripTheorem)
    (MM : MatchedMinimum m₁ m₂ m₃) (S3d : S3Data MM.T) (hb4 : bDs MM.T = bEs MM.T)
    (ED : EigenData MM.T) (hd : ∀ s, 1 ≤ ED.d s)
    (Dx : Idx m₁ m₂ m₃ → Derivation ℂ (Kbar m₁ m₂ m₃) (Kbar m₁ m₂ m₃)) (hDx : PdExt Dx)
    (cZ : FocalChart m₁ m₂ m₃ → Fin ED.n → MvPolynomial (ZX m₁ m₂ m₃) ℂ) (hcZ : ∀ G sℓ, cZ G sℓ ≠ 0) :
    Nonempty (CoverSpec MM S3d ED cZ Dx) := by
  classical
  have hn := _root_.S3.nonempty3_of_MM MM
  set e : Fin 3 → Idx m₁ m₂ m₃ := _root_.S3.rep hn with he_def
  have he : ∀ i, listOf (e i) = i := _root_.S3.listOf_rep hn
  obtain ⟨G, sℓ', hG, hsep, hP, C, htt, hsec, hls, hSL⟩ := chartOpen_circle hHol hU hstrip MM S3d hb4 ED hd he
    (fun G => ChartTriG G MM.T) (chartTriG_generic hU hstrip MM S3d hb4)
  obtain ⟨L, rt, b, r₀, Y, A, hbL, hbK, hbsp, hbm, hY, hksp, hkmin, hAL, hArep, hω, hdist⟩ := exists_ptData ED
  set lamL : List (Kbar m₁ m₂ m₃) := (Finset.univ.image fun p : Fin ED.n × Idx m₁ m₂ m₃ =>
    ED.lam p.1 (fun b => if p.2 = b then 1 else 0)).toList with hlamL
  set tauL : List (Kbar m₁ m₂ m₃) := (Finset.univ.image fun p : (Σ t : Fin ED.n, Fin 3 × Fin (rt t) × Fin (rt t)) =>
    (tauF (Kbar m₁ m₂ m₃) MM.T (b p.1 p.2.2.1) (b p.1 p.2.2.2) (Pi.single (e p.2.1) 1))⁻¹).toList with htauL
  set L₀ : List (Kbar m₁ m₂ m₃) := L ++ ((zF (Kbar m₁ m₂ m₃) MM.T)⁻¹ :: (lamL ++ tauL)) with hL₀
  obtain ⟨k, f, hle, hcl, hSpec⟩ := BranchLib.branchDerivP Dx hDx _ (listFam L₀)
  have hm : ∀ x ∈ L₀, x ∈ specAlg f := fun x hx => hle (mem_specAlg_listFam hx)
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

variable {MM : MatchedMinimum m₁ m₂ m₃} {S3d : S3Data MM.T} {ED : EigenData MM.T}

set_option maxHeartbeats 1600000 in
/-- **`ChartActive` at chart points carrying an `Ω`** (`chartActiveReductionAt` with `GraphPt` replaced by the
distinguished form on `Ω`), from (A4) and (A5) -/
theorem chartActive_of_omega {Δ : Finset (Fin ED.n)} (hA4 : ActPlanePiece MM S3d ED) (hA5 : ActTwoPiece MM ED Δ)
    (sℓ : Fin ED.n) (hP : _root_.S3.O15.GraphPolar MM.T S3d.Rsp ED sℓ) (hsΔ : sℓ ∈ Δ) (G : FocalChart m₁ m₂ m₃) (hG : IsFocalChart MM.T S3d.Rsp G)
    (hsep : _root_.S3.G16.ChartSep G) :
    ∃ cZ : MvPolynomial (ZX m₁ m₂ m₃) ℂ, cZ ≠ 0 ∧
      ∀ (t : ℂ) (v : Idx m₁ m₂ m₃ → ℂ) (ρ : ℂ) (vs : Fin 3 → Idx m₁ m₂ m₃ → ℂ)
        (A : Fin 3 → Module.End ℂ (Idx m₁ m₂ m₃ → ℂ)) (F : ChartTriFacts G MM.T t v ρ vs A),
        PtFacts G MM.T t v ρ → G.Pt t v → ∀ Ω : Set (Fin 3 → ℂ), IsOpen Ω → Ω.Nonempty →
        (∀ a ∈ Ω, ∀ θ ∈ Set.Icc (0 : ℝ) 1, Iso3.GoodA F cZ (Iso3.rot θ a)) →
        (∀ a ∈ Ω, ∃ Lam, S3.G16.BranchVal ED (Iso3.chartPt G MM.T t v vs a) Lam ∧
          ∃ s₀ ∈ _root_.S3.O15.orbitSet ED sℓ, ∀ h₀ ∈ G.H0 MM.T t v, ∀ β : ℂ,
            ∑ i, Lam s₀ i * S3.G16.Zt MM.T t (h₀ + β • Iso3.wOf vs a) i = β) →
        ChartActive F := by
  obtain ⟨hS, hL⟩ := hA4 sℓ hP G hG hsep
  obtain ⟨cP, hcP, hplane⟩ := Iso3.plane_of hS hL
  obtain ⟨cO, hcO, N, Y, hY, hO⟩ := hA5 sℓ hsΔ
  obtain ⟨cC, hcC, hC⟩ := Iso3.ptComplete ED G
  obtain ⟨cL, hcL, hloop⟩ := Iso3.loop_of sℓ (pathBranch m₁ m₂ m₃) (Iso3.ptDistinct ED) (Iso3.ptComplete ED G)
  refine ⟨cL * (cP * (cO * cC)), mul_ne_zero hcL (mul_ne_zero hcP (mul_ne_zero hcO hcC)),
    fun t v ρ vs A F PF hPt Ω hΩ hne hgood hgr => ⟨Ω, hΩ, hne, fun a ha => ?_, fun a ha => ?_⟩⟩
  · have h := (hgood a ha 0 (by simp)).1
    rwa [Iso3.rot_zero] at h
  have hA : Iso3.GoodA F (cL * (cP * (cO * cC))) a := by
    have h := hgood a ha 0 (by simp)
    rwa [Iso3.rot_zero] at h
  have hGP := Iso3.goodPt_of_goodA F PF hPt hA
  obtain ⟨Lam, hLam, hGr⟩ := hgr a ha
  have hAO := hA.mul_right.mul_right.mul_left
  have hAC := hA.mul_right.mul_right.mul_right
  refine ⟨Iso3.Act ED sℓ F a, fun μ ψ hAct => hplane t v ρ vs A F PF hPt a hA.mul_right.mul_left μ ψ hAct, ?_,
    hloop t v ρ vs A F PF hPt (cP * (cO * cC)) a (hgood a ha)⟩
  exact Iso3.two_at F a hGP hY Lam hLam (hC t v ρ vs A F PF a hGP hAC.2.1 Lam hLam)
    (hO _ hAO.2.1 Lam hLam).1 (hO _ hAO.2.1 Lam hLam).2 hGr

set_option maxHeartbeats 1600000 in
/-- **the chart inputs (N), (C), (L), (Sub) at the distinguished eigenform**, from gap_Act's pieces at the cover
points (replaces `chartInputs_circle`'s open input `hAct`) -/
theorem chartInputs_circle_act (hHol : S3.HolFDeriv) (hU : UnitaryRankBound) (hstrip : StripTheorem)
    (MM : MatchedMinimum m₁ m₂ m₃) (S3d : S3Data MM.T) (hb4 : bDs MM.T = bEs MM.T)
    (ED : EigenData MM.T) (hd : ∀ s, 1 ≤ ED.d s)
    (Dx : Idx m₁ m₂ m₃ → Derivation ℂ (Kbar m₁ m₂ m₃) (Kbar m₁ m₂ m₃)) (hDx : PdExt Dx)
    {Δ : Finset (Fin ED.n)} (hP : ActPieces MM S3d ED Δ) (horb : ED.IsOrbit ↑Δ)
    (hsubΔ : ∀ s', _root_.S3.O15.GraphPolar MM.T S3d.Rsp ED s' → _root_.S3.O15.orbitSet ED s' ⊆ ↑Δ)
    {sℓ : Fin ED.n} (hℓ : sℓ ∈ Δ) :
    ∃ N : DistNormal ED sℓ, DistConst ED Dx sℓ ∧ DistLog N Dx ∧ DistSub N Dx := by
  classical
  obtain ⟨hA4, hA5, hv⟩ := hP
  have key : ∀ (G : FocalChart m₁ m₂ m₃) (s : Fin ED.n), ∃ c : MvPolynomial (ZX m₁ m₂ m₃) ℂ, c ≠ 0 ∧
      (_root_.S3.O15.GraphPolar MM.T S3d.Rsp ED s → s ∈ Δ → IsFocalChart MM.T S3d.Rsp G →
      _root_.S3.G16.ChartSep G →
      ∀ (t : ℂ) (v : Idx m₁ m₂ m₃ → ℂ) (ρ : ℂ) (vs : Fin 3 → Idx m₁ m₂ m₃ → ℂ)
        (A : Fin 3 → Module.End ℂ (Idx m₁ m₂ m₃ → ℂ)) (F : ChartTriFacts G MM.T t v ρ vs A),
        PtFacts G MM.T t v ρ → G.Pt t v → ∀ Ω : Set (Fin 3 → ℂ), IsOpen Ω → Ω.Nonempty →
        (∀ a ∈ Ω, ∀ θ ∈ Set.Icc (0 : ℝ) 1, Iso3.GoodA F c (Iso3.rot θ a)) →
        (∀ a ∈ Ω, ∃ Lam, S3.G16.BranchVal ED (Iso3.chartPt G MM.T t v vs a) Lam ∧
          ∃ s₀ ∈ _root_.S3.O15.orbitSet ED s, ∀ h₀ ∈ G.H0 MM.T t v, ∀ β : ℂ,
            ∑ i, Lam s₀ i * S3.G16.Zt MM.T t (h₀ + β • Iso3.wOf vs a) i = β) →
        ChartActive F) := by
    intro G s
    by_cases h : _root_.S3.O15.GraphPolar MM.T S3d.Rsp ED s ∧ s ∈ Δ ∧ IsFocalChart MM.T S3d.Rsp G ∧
      _root_.S3.G16.ChartSep G
    · obtain ⟨c, hc, H⟩ := chartActive_of_omega hA4 hA5 s h.1 h.2.1 G h.2.2.1 h.2.2.2
      exact ⟨c, hc, fun _ _ _ _ => H⟩
    · exact ⟨1, one_ne_zero, fun h1 h2 h3 h4 => absurd ⟨h1, h2, h3, h4⟩ h⟩
  choose cZ hcZ hact using key
  obtain ⟨C⟩ := exists_coverSpec hHol hU hstrip MM S3d hb4 ED hd Dx hDx cZ hcZ
  set CC := C.C.toCover (fun t v h => h.1.1) C.hV C.hKW with hCC
  have hs₀ : C.s₀ ∈ Δ := hsubΔ _ C.hP C.hs₀
  have hAct : ∀ p ∈ C.Sp.V, ∃ (ρ' : ℂ) (vs : Fin 3 → Idx m₁ m₂ m₃ → ℂ)
      (A : Fin 3 → Module.End ℂ (Idx m₁ m₂ m₃ → ℂ)) (CF : ChartTriFacts C.G MM.T (CC.tt p) (CC.vv p) ρ' vs A),
      ChartActive CF := by
    intro p hp
    obtain ⟨ρ, vs, A, PF, F, Ω, hΩ, hne, hgood, hgr⟩ := hv cZ hcZ Dx C p hp
    exact ⟨ρ, vs, A, F, hact C.G C.sℓ' C.hP (hsubΔ _ C.hP (_root_.S3.O15.mem_orbitSet_self ED C.sℓ')) C.hG C.hsep
      _ _ ρ vs A F PF (C.C.hPt p (C.hV hp)) Ω hΩ hne hgood hgr⟩
  have HC := HC_of_cover_active C.Sp C.D.rt C.D.b C.D.hb C.s₀ C.J CC (fun p hp => C.C.hwK p (C.hV hp))
    (fun p hp => C.C.hker p (C.hV hp)) hAct
  have h₀ := chartInputs_of_spec C.Sp C.hcl C.hSD C.e C.he C.D.rt C.D.b C.D.hb C.D.hbK C.D.hbsp C.D.hzi C.s₀ C.hci
    (HN_of_cover C.Sp (C.D.b C.s₀) (C.D.hb C.s₀) CC) C.HSub C.HLog HC
  exact chartInputs_conj hDx horb (hsubΔ _ C.hP C.hs₀) hℓ h₀

end S45

end Circle
