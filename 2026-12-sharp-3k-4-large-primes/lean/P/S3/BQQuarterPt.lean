import P.S3.BQTrioGraph16
import P.QD.BQMult
import P.S45.AlgBranchGauss

/-!
# S3/BQQuarterPt — the pointwise form at the quarter (`GraphPolar` index), no named inputs

Port of the circle chain (`P/S3/BQGraphJoin.lean` in lean-plan/lean: `exists_goodChart`, `GraphChartInputGPC`,
the join) to a trio with the trio packages (`S3.generic_package_trio`, `S3.normalMaps_generic_trio`,
`S3.focalProduct_proof_trio`), `ptVanish_spreadT` (BQTrioVanish), `ptEigenRoot_of_rootAllT` (BQTrioRoot) and
`graphChartAtRSC_atT'` (BQTrioGraph16); at the quarter with the proved `RootAllT` (`q_rootSeedB_proved`), the unitary
bound, `bD = bE` (Q16), `holFDeriv`, `gaussLinearFibre` (word for word).

* `pointwiseAt_trio`: `BQM.PointwiseAt T S3.f ED sℓ l` from `RootAllT` and the trio hypotheses;
* **`quarterPointwiseG`**: at every quarter model with all `d ≥ 1`, for every `sℓ` with `GraphPolar`, every list:
  `BQM.PointwiseAt QM.T SD.f ED sℓ l` — no named inputs;
* **`quarterMultOneG`**: every product formula has exponent `1` on the Galois orbit of the `GraphPolar` index
  (`QC2.QuarterMultOne` with `GraphPolar sℓ` in place of `IsPolarOn ED (Hgen) i₀`; the bridge between the two polar
  notions is NOT here).
-/

open Matrix Circle Filter Topology

noncomputable section

set_option linter.unusedSectionVars false

namespace S3.M17

open S3.O15 S3.GPt

variable {m₁ m₂ m₃ : ℕ}

/-- **a separated focal chart with `CentralInput` on which the projected equations vanish and are transversal** -/
theorem exists_goodChartT (hHol : HolFDeriv) (T : Trio m₁ m₂ m₃) (hUT : twoR T ≤ twoK T + 2)
    (hn3 : Nonempty3 m₁ m₂ m₃) (S3 : S3Data T) (hb4 : bDs T = bEs T) :
    ∃ G : FocalChart m₁ m₂ m₃, IsFocalChart T S3.Rsp G ∧ Sep G ∧ _root_.S3.G16.CentralInput G T ∧
      (∀ (l : Fin 3) t v, G.Pt t v → Fev T t (S3.f l) (G.y t v) = 0) ∧
      ∀ l : Fin 3, Circle.S45.BranchLib.ProjTransversal G T (S3.f l) l := by
  classical
  have hn := hn3
  have hε := listSum_eVec_one hn
  have hprod := _root_.S3.focalProduct_proof_trio T hUT hn3 S3.Rsp hb4.le S3.G S3.hG
  set G' := _root_.S3.CZ.sepChart S3.G with hG'def
  have hG' : IsFocalChart T S3.Rsp G' := _root_.S3.CZ.isFocalChart_sepChart S3.hG hprod
  have hsep' : _root_.S3.G16.ChartSep G' := _root_.S3.CZ.chartSep_sepChart S3.G
  have hgr : G'.graphPoints T = S3.G.graphPoints T := by
    have hv₀ := S3.hG.1
    ext pt
    constructor
    · rintro ⟨t, v, h1, h2, hv, hvρ, rfl⟩
      exact ⟨t, v, h1, h2, hv, hvρ, by rw [_root_.S3.CZ.sepChart_y hprod hv₀ h2 hv hvρ]⟩
    · rintro ⟨t, v, h1, h2, hv, hvρ, rfl⟩
      exact ⟨t, v, h1, h2, hv, hvρ, by rw [_root_.S3.CZ.sepChart_y hprod hv₀ h2 hv hvρ]⟩
  have hf : ∀ l, IsProjEq (G'.graphPoints T) l (S3.f l) := fun l => hgr ▸ (S3.hf l).1
  have hvan' : ∀ l, ∀ pt ∈ G'.graphPoints T, evalZX pt (S3.f l) = 0 := fun l =>
    ((hf l).2 _ (hf l).1).2 dvd_rfl
  have hPT' : ∀ l, Circle.S45.BranchLib.ProjTransversal G' T (S3.f l) l := fun l =>
    Circle.S45.PTrans.projTransversal hG' (hf l) (S3.hf l).2.1
  obtain ⟨cN, hcN, HN⟩ := _root_.S3.normalMaps_generic_trio hHol T hUT hn3 S3.Rsp G' hG' hsep'
  obtain ⟨δ0, hδ0, hloc⟩ := hG'.2.2.2.2.2.2
  have hρ0 : 0 < G'.ρ := hG'.2.2.1
  have hε0 : 0 < G'.ε := hG'.2.1
  set r := min G'.ρ δ0 with hr
  have hr0 : 0 < r := lt_min hρ0 hδ0
  -- a generic base point near `v₀`
  obtain ⟨x, hxr, hx⟩ : ∃ x, ‖projE' x - G'.v₀‖ < r / 2 ∧ MvPolynomial.eval x cN ≠ 0 := by
    set V : Set (Idx m₁ m₂ m₃ → ℂ) := {x | ‖projE' x - G'.v₀‖ < r / 2} with hV
    have hVo : IsOpen V := isOpen_lt ((continuous_projE'.sub continuous_const).norm) continuous_const
    have hVne : V.Nonempty := ⟨G'.v₀, by
      show ‖projE' G'.v₀ - G'.v₀‖ < r / 2
      rw [_root_.S3.projE'_of_mem hG'.1, sub_self, norm_zero]; exact half_pos hr0⟩
    by_contra hcon
    push Not at hcon
    exact hcN (Circle.S45.AlgBranch.eq_zero_of_open hVo hVne fun x hx => hcon x hx)
  set v₁ := projE' x with hv₁
  have hv₁ρ : ‖v₁ - G'.v₀‖ < G'.ρ := lt_of_lt_of_le hxr (by linarith [min_le_left G'.ρ δ0])
  obtain ⟨δ, hδ, hsubPt, ρf, -, -, Hρ⟩ := HN x hx hv₁ρ
  set δ₁ := min δ (min G'.ε (r / 2)) with hδ₁
  have hδ₁0 : 0 < δ₁ := lt_min hδ (lt_min hε0 (half_pos hr0))
  have hδ₁δ : δ₁ ≤ δ := min_le_left _ _
  have hδ₁ε : δ₁ ≤ G'.ε := (min_le_right _ _).trans (min_le_left _ _)
  have hδ₁r : δ₁ ≤ r / 2 := (min_le_right _ _).trans (min_le_right _ _)
  have hball : ∀ w : Idx m₁ m₂ m₃ → ℂ, ‖w - v₁‖ < δ₁ → ‖w - G'.v₀‖ < G'.ρ := fun w hw => by
    calc ‖w - G'.v₀‖ = ‖(w - v₁) + (v₁ - G'.v₀)‖ := by congr 1; abel
      _ ≤ ‖w - v₁‖ + ‖v₁ - G'.v₀‖ := norm_add_le _ _
      _ < G'.ρ := by linarith [min_le_left G'.ρ δ0]
  have hPtG' : ∀ t v, (G'.sub v₁ δ₁).Pt t v → G'.Pt t v := fun t v h =>
    ⟨h.1, lt_of_lt_of_le h.2.1 hδ₁ε, h.2.2.1, hball v h.2.2.2⟩
  refine ⟨G'.sub v₁ δ₁, ?_, fun t v v' l h1 h2 h3 => hsep' t v v' l h1 h2 h3, ?_, ?_, ?_⟩
  · exact isFocalChart_sub hG' hε hloc (_root_.S3.projE'_mem x) (lt_of_lt_of_le hxr (by linarith [min_le_right G'.ρ δ0]))
      hδ₁0 hδ₁ε (by linarith [min_le_left G'.ρ δ0])
  · refine _root_.S3.G16.centralInput_of_normal ⟨ρf, fun t v hpt => ?_⟩
    have hpt' : (G'.sub v₁ δ).Pt t v := Circle.S45.BranchLib.sub_Pt_mono hδ₁δ hpt
    obtain ⟨-, h1, h2, -⟩ := Hρ t v hpt'
    exact ⟨h1, h2⟩
  · intro l t v hpt
    have hp := hPtG' t v hpt
    exact hvan' l _ ⟨t, v, hp.1, hp.2.1, hp.2.2.1, hp.2.2.2, rfl⟩
  · intro l
    obtain ⟨c, hc, H⟩ := hPT' l
    refine ⟨c, hc, fun x' hx' hρx => ?_⟩
    obtain ⟨δ', hδ', H'⟩ := H x' hx' (hball _ hρx)
    exact ⟨δ', hδ', fun t v h => H' t v h⟩

/-- the corrected chart data over a trio (body of `GraphChartInputGPC`) -/
theorem chartData_trio (hHol : HolFDeriv) (T : Trio m₁ m₂ m₃) (hUT : twoR T ≤ twoK T + 2)
    (hn3 : Nonempty3 m₁ m₂ m₃) (hb4 : bDs T = bEs T) (S3 : S3Data T) (ED : EigenData T) (hd : ∀ s, 1 ≤ ED.d s) :
    ∃ (G : FocalChart m₁ m₂ m₃) (Δ : Set (Fin ED.n)), IsFocalChart T S3.Rsp G ∧ Sep G ∧
      _root_.S3.G16.GraphChartAtRSC T G ED Δ ∧
      (∀ (l : Fin 3) t v, G.Pt t v → Fev T t (S3.f l) (G.y t v) = 0) ∧
      ∀ l : Fin 3, Circle.S45.BranchLib.ProjTransversal G T (S3.f l) l := by
  obtain ⟨G, hG, hsep, hCI, hvan, hPT⟩ := exists_goodChartT hHol T hUT hn3 S3 hb4
  obtain ⟨sℓ', -, hchart⟩ := _root_.S3.G16.graphChartAtRSC_atT' T hUT hn3 S3 ED hd
  exact ⟨G, O15.orbitSet ED sℓ', hG, hsep, hchart G hG hsep hCI, hvan, hPT⟩

set_option maxHeartbeats 4000000 in
/-- **the chart data of `GraphPointwise` over a trio** (the join, over a trio) -/
theorem graphChartPt_trio (hHol : HolFDeriv) (hGauss : GaussLinearFibre) (T : Trio m₁ m₂ m₃)
    (hUT : twoR T ≤ twoK T + 2) (hn3 : Nonempty3 m₁ m₂ m₃) (hb4 : bDs T = bEs T) (S3 : S3Data T)
    (ED : EigenData T) (hd : ∀ s, 1 ≤ ED.d s) (sℓ : Fin ED.n) (hR : RootAllT S3 ED sℓ) (l : Fin 3) :
    ∃ (U : Set (ℂ × (Idx m₁ m₂ m₃ → ℂ))) (H₀ : ℂ × (Idx m₁ m₂ m₃ → ℂ) → Submodule ℂ (Idx m₁ m₂ m₃ → ℂ))
      (y w Lv : ℂ × (Idx m₁ m₂ m₃ → ℂ) → Idx m₁ m₂ m₃ → ℂ), IsOpen U ∧ U.Nonempty ∧
      PtSplit T U H₀ y w ∧ PtEigenCont U H₀ w Lv ∧ PtVanish (S3.f l) U H₀ ∧ PtTransversal (S3.f l) U y w ∧
      PtEigenRoot T ED sℓ U w Lv := by
  classical
  have hn := hn3
  obtain ⟨G, Δ, hG, hsep, hGC, hvanG, hPT⟩ := chartData_trio hHol T hUT hn3 hb4 S3 ED hd
  -- the property of the chart points
  set Φ : ℂ → (Idx m₁ m₂ m₃ → ℂ) → Prop := fun t v =>
    (G.Pt t v ∧ Nonempty (_root_.S3.GoodPt G T t v)) ∧ Circle.S45.BranchLib.TransAt G T (S3.f l) l t v
  have hΦ : Circle.S45.BranchLib.OnGenericSub G Φ := by
    refine Circle.S45.BranchLib.generic_and ?_ (hPT l)
    obtain ⟨c, hc, hpkT⟩ := _root_.S3.generic_package_trio hHol T hUT hn3 S3.Rsp G hG hsep hb4
    refine ⟨c, hc, fun x hx hxρ => ?_⟩
    obtain ⟨δ, hδ, hpk⟩ := hpkT x hx hxρ
    exact ⟨δ, hδ, fun t v h => ⟨(hpk t v h).1, (hpk t v h).2.elim fun Q _ => ⟨Q⟩⟩⟩
  obtain ⟨C⟩ := Circle.S45.exists_chartOpenC hG (listSum_eVec_one hn) (listOf_eIdx hn) hGC hΦ
  have hy : ∀ t v, Φ t v → G.y t v ∈ G.H0 T t v := fun t v h =>
    h.1.2.elim fun Q => ⟨Q.y_mem_K, Q.νy⟩
  have hsplit := Circle.S45.BranchLib.ptSplit_chart C hy
  have hcont := Circle.S45.BranchLib.ptEigenCont_chart hG C 0
  refine ⟨C.U', C.H0Sp, C.ySp, C.wSp, C.LvSp 0, C.isOpen_U', C.nonempty_U', hsplit, hcont, ?_, ?_, ?_⟩
  · -- (b)
    intro p hp q hq
    have hq' : Circle.S45.BranchLib.ptOf p ∈ C.U := hp
    set t := C.tt (Circle.S45.BranchLib.ptOf p)
    set v := C.vv (Circle.S45.BranchLib.ptOf p)
    obtain ⟨⟨hPt, ⟨Q⟩⟩, -⟩ := C.hΦ _ hq'
    obtain ⟨q', ⟨hq'K, hq'ν⟩, rfl⟩ := Submodule.mem_map.1 hq
    have hz : p.1 = Complex.exp t := C.hz _ hq'
    obtain ⟨k, hkK, hkν⟩ := Q.hi (fun _ => 1)
    have hv := _root_.S3.VC.ptVanish_spreadT hHol hGauss hUT hn3 hb4 hG hsep l (S3.hf l).1.1 (hvanG l) t v
      hPt ⟨Q.y_mem_K, Q.νy⟩ ⟨k, hkK, by rw [hkν]; exact one_ne_zero⟩ q'
      ⟨(by have := LinearMap.mem_ker.1 hq'K; rwa [Matrix.mulVecLin_apply] at this),
        (by have := LinearMap.mem_ker.1 hq'ν; rwa [nuL_apply] at this)⟩
    rw [hz]
    exact hv
  · -- (c)
    exact Circle.S45.BranchLib.ptTransversal_chart C (S3.f l) l (fun t v h => h.2)
  · -- (i)
    refine ptEigenRoot_of_rootAllT hd hR hG hsep ?_
    intro P hP
    have hP' : Circle.S45.BranchLib.ptOf P ∈ C.U := hP
    set t := C.tt (Circle.S45.BranchLib.ptOf P)
    set v := C.vv (Circle.S45.BranchLib.ptOf P)
    set wc := C.ww (Circle.S45.BranchLib.ptOf P)
    have hx := C.hx _ hP'
    refine ⟨t, v, wc, C.hPt _ hP', C.hwK _ hP', C.hν _ hP', C.hker _ hP', C.hz _ hP', ?_, ?_, ?_,
      (hcont.2.2 P hP).1⟩
    · funext a
      have := congrFun hx a
      rw [Circle.S45.scl_apply] at this
      exact this
    · funext a
      show Circle.S45.scl T t wc a = _
      rw [Circle.S45.scl_apply]; rfl
    · intro h hh
      refine (hcont.2.2 P hP).2 _ (Submodule.mem_map.2 ⟨h, ⟨?_, ?_⟩, ?_⟩)
      · rw [SetLike.mem_coe, LinearMap.mem_ker, Matrix.mulVecLin_apply]; exact hh.1
      · rw [SetLike.mem_coe, LinearMap.mem_ker, nuL_apply]; exact hh.2
      · funext a; rw [Circle.S45.scl_apply]; rfl
/-- **the pointwise form over a trio** (`graphPointwise_of_chart`, one datum) -/
theorem pointwiseAt_trio (hHol : HolFDeriv) (hGauss : GaussLinearFibre) (T : Trio m₁ m₂ m₃)
    (hUT : twoR T ≤ twoK T + 2) (hn3 : Nonempty3 m₁ m₂ m₃) (hb4 : bDs T = bEs T) (S3 : S3Data T)
    (ED : EigenData T) (hd : ∀ s, 1 ≤ ED.d s) (sℓ : Fin ED.n) (hR : RootAllT S3 ED sℓ) (l : Fin 3) :
    Circle.BQM.PointwiseAt T S3.f ED sℓ l := by
  obtain ⟨U, H₀, y, w, Lv, hU, hne, ha, hcont, hb, hc, hi⟩ :=
    graphChartPt_trio hHol hGauss T hUT hn3 hb4 S3 ED hd sℓ hR l
  obtain ⟨h₀, hh₀, hsep, U', hU', hne', hU'U, hii⟩ := glue_ii T ED (S3.f l) hU hne ha hcont hb hc
  obtain ⟨D, hD, hDi⟩ := hi h₀ hh₀ hsep
  obtain ⟨p₁, hp₁, hp₁D⟩ := exists_eval_ne_zero_of_open D hD U' hU' hne'
  exact ⟨h₀, hh₀, hsep, U' ∩ {p | MvPolynomial.eval p D ≠ 0}, ellv w Lv h₀,
    hU'.inter (isOpen_ne_fun (MvPolynomial.continuous_eval _) continuous_const), ⟨p₁, hp₁, hp₁D⟩,
    fun p hp Qp hQp => hDi p (hU'U p hp.1) hp.2 Qp hQp, fun p hp Pp hPp => hii p hp.1 Pp hPp⟩

/-- **the pointwise form at the quarter, `GraphPolar` index** (no named inputs) -/
theorem quarterPointwiseG {m₁ m₂ m₃ : ℕ} (QM : QuarterModel m₁ m₂ m₃) (SD : S3Data QM.T) (ED : EigenData QM.T)
    (hd : ∀ s, 1 ≤ ED.d s) (sℓ : Fin ED.n) (hG : GraphPolar QM.T SD.Rsp ED sℓ) (l : Fin 3) :
    Circle.BQM.PointwiseAt QM.T SD.f ED sℓ l := by
  have hn := Circle.QD.quarter_nonempty3 QM
  have hRS := _root_.S3.GPt.q_rootSeedB_proved Circle.S45.AlgBranch.holFDeriv Circle.QD.gpt_branchValExists QM SD ED hd
    (Circle.QD.quarter_twoK_lt_rank QM) sℓ hG fun _ hG' _ => _root_.S3.CZ.chartNearZero_of hn hG'
  have hR := q_rootAll_of_rootAllB (_root_.S3.GPt.q_rootAllB_of_rootSeedB Circle.S45.AlgBranch.holFDeriv QM SD ED sℓ hRS)
  exact pointwiseAt_trio Circle.S45.AlgBranch.holFDeriv Circle.S45.AlgBranch.gaussLinearFibre QM.T
    (QA.quarterUnitaryRankBound QM) hn
    (QA.quarter_bD_eq_bE_proved QA.quarterUnitaryRankBound QM) SD ED hd sℓ hR l

/-- **multiplicity one on the orbit of the `GraphPolar` index, at the quarter** (no named inputs) -/
theorem quarterMultOneG {m₁ m₂ m₃ : ℕ} (QM : QuarterModel m₁ m₂ m₃) (SD : S3Data QM.T) (ED : EigenData QM.T)
    (hd : ∀ s, 1 ≤ ED.d s) (sℓ : Fin ED.n) (hG : GraphPolar QM.T SD.Rsp ED sℓ)
    (mult : Fin 3 → Fin ED.n → ℕ) (hprod : Circle.BQM.ProdF QM.T SD.f ED mult) (l : Fin 3) (s : Fin ED.n)
    (hs : ∃ σ : Kbar m₁ m₂ m₃ ≃ₐ[Kzx m₁ m₂ m₃] Kbar m₁ m₂ m₃,
      ∀ g ∈ Hgen QM.T, ED.lam s (toBar g) = σ (ED.lam sℓ (toBar g))) : mult l s = 1 :=
  Circle.BQM.mult_one_orbit QM.T SD.f (fun l => (SD.hf l).2.1.ne_zero) ED mult hprod l sℓ s
    (quarterPointwiseG QM SD ED hd sℓ hG l) hs

end S3.M17
