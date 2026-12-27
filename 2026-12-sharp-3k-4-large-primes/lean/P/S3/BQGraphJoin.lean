import P.S3.Mult17GJoin
import P.S45.BQChartOpen
import P.S3.BQGraph16At
import P.S3.ChartNormalGen
import P.S3.Chart2Sep
import P.S45.PTransGen

/-!
# S3/BQGraphJoin — `GraphPointwise` from `RootAll` and the tangency named inputs (no chart input left)

**Statement finding.** the chart input `S3.M17.GraphChartInputGP` (`P/S3/Mult17GJoin.lean`)
asks for `G16.GraphChartAt`, which contains the clause `vc (baseQ vt) = projE' v` shown false by the spectral graph
(`P/S3/Graph16At.lean` l.8–16: continuity forces `vc (baseQ vt) = wOf vt`) and an unconditional kernel clause (needs
w2-a6 l.993, not proved). Corrected input: `GraphChartInputGPC`, the same conjuncts with the corrected
`S3.G16.GraphChartAtRSC` in place of `GraphChartAt` (exact difference: that one conjunct).

* `isFocalChart_sub`: a small sub-chart (same `p`, base `v₁ ∈ E` near `v₀`) of a focal chart is a focal chart (locality:
  a graph point `y = v + tΣ p_l e_l`, `v ∈ E`, determines `v = y − Σ_l listSum_l(y) e_l`);
* `exists_goodChart`: one separated focal chart with `CentralInput` on which the projected equations vanish and are
  transversal: a generic sub-chart (`normalMaps_generic`, `centralInput_of_normal`) of the spectral graph's
  separated chart `exists_sepChart` of `S3.G` (same graph; `ProjTransversal` by `projTransversal`);
* **`graphChartInputGPC_proof (HolFDeriv) (UnitaryRankBound) (StripTheorem) (hb4)`**: `GraphChartInputGPC`, with
  `graphChartAtRSC_at` (B3.16 at that one chart: `CentralInput` only there);
* `graphPointwise_of_rootAll_chartC`: the join (copied) with `exists_chartOpenC` (BQChartOpen) and
  `GraphChartInputGPC`; **`graphPointwise_of_rootAll`**: `GraphPointwise` from `RootAllInput` and the tangency named
  inputs only; `multOneDelta_of_rootAll`: B3.17(b) in the consumer form.
-/

open Matrix Circle Filter Topology

noncomputable section

set_option linter.unusedSectionVars false

namespace S3.M17

open S3.O15 S3.GPt

variable {m₁ m₂ m₃ : ℕ}

/-- the list sums of a graph point -/
theorem listSum_y {G : FocalChart m₁ m₂ m₃} (hε : ∀ l : Fin 3, listSum l (eVec l : Idx m₁ m₂ m₃ → ℂ) = 1)
    {t : ℂ} {v : Idx m₁ m₂ m₃ → ℂ} (hv : v ∈ (zeroSum : Submodule ℂ (Idx m₁ m₂ m₃ → ℂ))) (k : Fin 3) :
    listSum k (G.y t v) = t * G.p t v k := by
  have hv0 : listSum k v = 0 := by
    simp only [zeroSum, Submodule.mem_iInf, LinearMap.mem_ker] at hv
    exact hv k
  have hoff : ∀ l, l ≠ k → listSum k (eVec l : Idx m₁ m₂ m₃ → ℂ) = 0 := by
    intro l hl
    show ∑ a ∈ Finset.univ.filter (fun a : Idx m₁ m₂ m₃ => listOf a = k), eVec l a = 0
    refine Finset.sum_eq_zero fun a ha => ?_
    have hak := (Finset.mem_filter.1 ha).2
    exact _root_.S3.eVec_onList l a (by rw [hak]; exact fun h => hl h.symm)
  simp only [FocalChart.y, map_add, map_smul, map_sum, hv0, smul_eq_mul, zero_add]
  rw [Finset.sum_eq_single k (fun l _ hl => by rw [hoff l hl, mul_zero]) (by simp), hε k, mul_one]

/-- **a small sub-chart of a focal chart is a focal chart** -/
theorem isFocalChart_sub {T : Trio m₁ m₂ m₃} {Rsp : SeparatedResponse m₁ m₂ m₃} {G : FocalChart m₁ m₂ m₃}
    (hG : IsFocalChart T Rsp G) (hε : ∀ l : Fin 3, listSum l (eVec l : Idx m₁ m₂ m₃ → ℂ) = 1) {δ0 : ℝ}
    (hloc : ∀ t y', 0 < ‖t‖ → ‖t‖ < G.ε → ‖y' - G.v₀‖ < δ0 → (T.Lt t y').rank ≤ twoK T →
      ∃ v ∈ (zeroSum : Submodule ℂ (Idx m₁ m₂ m₃ → ℂ)), ‖v - G.v₀‖ < G.ρ ∧ y' = G.y t v)
    {v₁ : Idx m₁ m₂ m₃ → ℂ} (hv₁ : v₁ ∈ (zeroSum : Submodule ℂ (Idx m₁ m₂ m₃ → ℂ))) (h1 : ‖v₁ - G.v₀‖ < δ0)
    {δ : ℝ} (hδ : 0 < δ) (hδε : δ ≤ G.ε) (hδρ : ‖v₁ - G.v₀‖ + δ ≤ G.ρ) : IsFocalChart T Rsp (G.sub v₁ δ) := by
  obtain ⟨-, -, -, hdiff, hp0, hrank, -⟩ := hG
  have hball : ∀ v : Idx m₁ m₂ m₃ → ℂ, ‖v - v₁‖ < δ → ‖v - G.v₀‖ < G.ρ := fun v hv => by
    calc ‖v - G.v₀‖ = ‖(v - v₁) + (v₁ - G.v₀)‖ := by congr 1; abel
      _ ≤ ‖v - v₁‖ + ‖v₁ - G.v₀‖ := norm_add_le _ _
      _ < G.ρ := by linarith
  refine ⟨hv₁, hδ, hδ, ?_, ?_, ?_, ?_⟩
  · show DifferentiableOn ℂ (fun tv : ℂ × (Idx m₁ m₂ m₃ → ℂ) => G.p tv.1 tv.2)
      (Metric.ball 0 δ ×ˢ Metric.ball v₁ δ)
    refine hdiff.mono ?_
    rintro ⟨t, v⟩ ⟨ht, hv⟩
    refine ⟨?_, ?_⟩
    · rw [Metric.mem_ball] at ht ⊢; exact lt_of_lt_of_le ht hδε
    · rw [Metric.mem_ball, dist_eq_norm] at hv ⊢; exact hball v hv
  · intro v hv l
    exact hp0 v (hball v hv) l
  · intro t v ht0 ht hv hvρ
    exact hrank t v ht0 (lt_of_lt_of_le ht hδε) hv (hball v hvρ)
  · let π : (Idx m₁ m₂ m₃ → ℂ) → (Idx m₁ m₂ m₃ → ℂ) := fun y => y - ∑ l, listSum l y • eVec l
    have hπc : Continuous π := continuous_id.sub (continuous_finsetSum _ fun l _ =>
      ((listSum l : (Idx m₁ m₂ m₃ → ℂ) →ₗ[ℂ] ℂ).continuous_of_finiteDimensional).smul continuous_const)
    have hπv₁ : π v₁ = v₁ := by
      have h0 : ∀ l, listSum l v₁ = 0 := by
        simp only [zeroSum, Submodule.mem_iInf, LinearMap.mem_ker] at hv₁
        exact hv₁
      simp [π, h0]
    obtain ⟨η, hη, hηπ⟩ := Metric.continuous_iff.1 hπc v₁ δ hδ
    refine ⟨min η (δ0 - ‖v₁ - G.v₀‖), lt_min hη (by linarith), fun t y' ht0 ht hy' hrk => ?_⟩
    have hy'1 : ‖y' - v₁‖ < η := lt_of_lt_of_le hy' (min_le_left _ _)
    have hy'0 : ‖y' - G.v₀‖ < δ0 := by
      have h2 : ‖y' - v₁‖ < δ0 - ‖v₁ - G.v₀‖ := lt_of_lt_of_le hy' (min_le_right _ _)
      calc ‖y' - G.v₀‖ = ‖(y' - v₁) + (v₁ - G.v₀)‖ := by congr 1; abel
        _ ≤ ‖y' - v₁‖ + ‖v₁ - G.v₀‖ := norm_add_le _ _
        _ < δ0 := by linarith
    obtain ⟨v, hv, -, rfl⟩ := hloc t y' ht0 (lt_of_lt_of_le ht hδε) hy'0 hrk
    have hπy : π (G.y t v) = v := by
      have e : ∑ l, (t * G.p t v l) • (eVec l : Idx m₁ m₂ m₃ → ℂ) = t • ∑ l, G.p t v l • eVec l := by
        rw [Finset.smul_sum]; simp [smul_smul]
      show G.y t v - ∑ l, listSum l (G.y t v) • eVec l = v
      simp only [listSum_y hε hv]
      rw [e]
      simp [FocalChart.y]
    refine ⟨v, hv, ?_, rfl⟩
    have := hηπ (G.y t v) (by rw [dist_eq_norm]; exact hy'1)
    rw [hπy, hπv₁, dist_eq_norm] at this
    exact this

theorem continuous_projE' : Continuous (projE' (m₁ := m₁) (m₂ := m₂) (m₃ := m₃)) := by
  refine continuous_pi fun v => ?_
  unfold projE'
  fun_prop

/-- **a separated focal chart with `CentralInput` on which the projected equations vanish and are transversal** -/
theorem exists_goodChart (hHol : HolFDeriv) (hU : UnitaryRankBound) (hstrip : StripTheorem)
    (MM : MatchedMinimum m₁ m₂ m₃) (S3 : S3Data MM.T) (hb4 : bDs MM.T ≤ bEs MM.T) :
    ∃ G : FocalChart m₁ m₂ m₃, IsFocalChart MM.T S3.Rsp G ∧ Sep G ∧ _root_.S3.G16.CentralInput G MM.T ∧
      (∀ (l : Fin 3) t v, G.Pt t v → Fev MM.T t (S3.f l) (G.y t v) = 0) ∧
      ∀ l : Fin 3, Circle.S45.BranchLib.ProjTransversal G MM.T (S3.f l) l := by
  classical
  have hn := nonempty3_of_MM MM
  have hε := listSum_eVec_one hn
  obtain ⟨G', hG', hsep', -, -, -, -, hgr⟩ := _root_.S3.CZ.exists_sepChart MM hb4 S3.G S3.hG
  have hf : ∀ l, IsProjEq (G'.graphPoints MM.T) l (S3.f l) := fun l => hgr ▸ (S3.hf l).1
  have hvan' : ∀ l, ∀ pt ∈ G'.graphPoints MM.T, evalZX pt (S3.f l) = 0 := fun l =>
    ((hf l).2 _ (hf l).1).2 dvd_rfl
  have hPT' : ∀ l, Circle.S45.BranchLib.ProjTransversal G' MM.T (S3.f l) l := fun l =>
    Circle.S45.PTrans.projTransversal hG' (hf l) (S3.hf l).2.1
  obtain ⟨cN, hcN, HN⟩ := _root_.S3.normalMaps_generic hHol hU hstrip MM S3.Rsp G' hG' hsep'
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

/-- **the chart input, corrected** (`GraphChartAt` replaced by `GraphChartAtRSC`) -/
def GraphChartInputGPC : Prop :=
  ∀ {m₁ m₂ m₃ : ℕ} (MM : MatchedMinimum m₁ m₂ m₃) (S3 : S3Data MM.T) (ED : EigenData MM.T),
    (∀ s, 1 ≤ ED.d s) → ∀ sℓ, GraphPolar MM.T S3.Rsp ED sℓ →
      ∃ (G : FocalChart m₁ m₂ m₃) (Δ : Set (Fin ED.n)), IsFocalChart MM.T S3.Rsp G ∧ Sep G ∧
        _root_.S3.G16.GraphChartAtRSC MM.T G ED Δ ∧
        (∀ (l : Fin 3) t v, G.Pt t v → Fev MM.T t (S3.f l) (G.y t v) = 0) ∧
        ∀ l : Fin 3, Circle.S45.BranchLib.ProjTransversal G MM.T (S3.f l) l

/-- **`GraphChartInputGPC`, proved** from `HolFDeriv`, `UnitaryRankBound`, `StripTheorem`, claim (4) -/
theorem graphChartInputGPC_proof (hHol : HolFDeriv) (hU : UnitaryRankBound) (hstrip : StripTheorem)
    (hb4 : ∀ {m₁ m₂ m₃ : ℕ} (MM : MatchedMinimum m₁ m₂ m₃), bDs MM.T = bEs MM.T) : GraphChartInputGPC := by
  intro m₁ m₂ m₃ MM S3 ED hd _ _
  obtain ⟨G, hG, hsep, hCI, hvan, hPT⟩ := exists_goodChart hHol hU hstrip MM S3 (hb4 MM).le
  obtain ⟨sℓ', -, hchart⟩ := _root_.S3.G16.graphChartAtRSC_at hU MM S3 ED hd
  exact ⟨G, O15.orbitSet ED sℓ', hG, hsep, hchart G hG hsep hCI, hvan, hPT⟩

set_option maxHeartbeats 4000000 in
/-- **the final join**: `GraphPointwise` from `RootAll`, the chart input and the tangency named inputs -/
theorem graphPointwise_of_rootAll_chartC (hHol : HolFDeriv) (hGauss : GaussLinearFibre) (hU : UnitaryRankBound)
    (hstrip : StripTheorem) (hb4 : ∀ {m₁ m₂ m₃ : ℕ} (MM : MatchedMinimum m₁ m₂ m₃), bDs MM.T = bEs MM.T)
    (hR : RootAllInput) (hC : GraphChartInputGPC) : GraphPointwise := by
  refine graphPointwise_of_chart ?_
  intro m₁ m₂ m₃ MM S3 ED hd sℓ hsℓ l
  classical
  have hn := nonempty3_of_MM MM
  obtain ⟨G, Δ, hG, hsep, hGC, hvanG, hPT⟩ := hC MM S3 ED hd sℓ hsℓ
  -- the property of the chart points
  set Φ : ℂ → (Idx m₁ m₂ m₃ → ℂ) → Prop := fun t v =>
    (G.Pt t v ∧ Nonempty (_root_.S3.GoodPt G MM.T t v)) ∧ Circle.S45.BranchLib.TransAt G MM.T (S3.f l) l t v
  have hΦ : Circle.S45.BranchLib.OnGenericSub G Φ := by
    refine Circle.S45.BranchLib.generic_and ?_ (hPT l)
    obtain ⟨c, hc, hpkT⟩ := generic_package_T hHol hU hstrip MM (hb4 MM)
    refine ⟨c, hc, fun x hx hxρ => ?_⟩
    obtain ⟨δ, hδ, hpk⟩ := hpkT S3.Rsp G hG hsep x hx hxρ
    exact ⟨δ, hδ, fun t v h => ⟨(hpk t v h).1, (hpk t v h).2.elim fun Q _ => ⟨Q⟩⟩⟩
  obtain ⟨C⟩ := Circle.S45.exists_chartOpenC hG (listSum_eVec_one hn) (listOf_eIdx hn) hGC hΦ
  have hy : ∀ t v, Φ t v → G.y t v ∈ G.H0 MM.T t v := fun t v h =>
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
    have hv := _root_.S3.VC.ptVanish_spread hHol hGauss hU hstrip MM (hb4 MM) hG hsep l (S3.hf l).1.1 (hvanG l) t v
      hPt ⟨Q.y_mem_K, Q.νy⟩ ⟨k, hkK, by rw [hkν]; exact one_ne_zero⟩ q'
      ⟨(by have := LinearMap.mem_ker.1 hq'K; rwa [Matrix.mulVecLin_apply] at this),
        (by have := LinearMap.mem_ker.1 hq'ν; rwa [nuL_apply] at this)⟩
    rw [hz]
    exact hv
  · -- (c)
    exact Circle.S45.BranchLib.ptTransversal_chart C (S3.f l) l (fun t v h => h.2)
  · -- (i)
    refine ptEigenRoot_of_rootAll hd (hR MM S3 ED hd sℓ hsℓ) hG hsep ?_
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
      show Circle.S45.scl MM.T t wc a = _
      rw [Circle.S45.scl_apply]; rfl
    · intro h hh
      refine (hcont.2.2 P hP).2 _ (Submodule.mem_map.2 ⟨h, ⟨?_, ?_⟩, ?_⟩)
      · rw [SetLike.mem_coe, LinearMap.mem_ker, Matrix.mulVecLin_apply]; exact hh.1
      · rw [SetLike.mem_coe, LinearMap.mem_ker, nuL_apply]; exact hh.2
      · funext a; rw [Circle.S45.scl_apply]; rfl

/-- **`GraphPointwise` from `RootAll` and the tangency named inputs only** (no chart input) -/
theorem graphPointwise_of_rootAll (hHol : HolFDeriv) (hGauss : GaussLinearFibre) (hU : UnitaryRankBound)
    (hstrip : StripTheorem) (hb4 : ∀ {m₁ m₂ m₃ : ℕ} (MM : MatchedMinimum m₁ m₂ m₃), bDs MM.T = bEs MM.T)
    (hR : RootAllInput) : GraphPointwise :=
  graphPointwise_of_rootAll_chartC hHol hGauss hU hstrip hb4 hR (graphChartInputGPC_proof hHol hU hstrip hb4)

/-- **B3.17(b)** (consumer form) from `RootAll` and the tangency named inputs -/
theorem multOneDelta_of_rootAll (hHol : HolFDeriv) (hGauss : GaussLinearFibre) (hU : UnitaryRankBound)
    (hstrip : StripTheorem) (hb4 : ∀ {m₁ m₂ m₃ : ℕ} (MM : MatchedMinimum m₁ m₂ m₃), bDs MM.T = bEs MM.T)
    (hR : RootAllInput) :
    ∀ {m₁ m₂ m₃ : ℕ} (MM : MatchedMinimum m₁ m₂ m₃) (S3 : S3Data MM.T) (ED : EigenData MM.T),
      (∀ s, 1 ≤ ED.d s) → ∀ sℓ, GraphPolar MM.T S3.Rsp ED sℓ → Orb.MultOneDelta MM S3 ED (orbitFinset ED sℓ) :=
  multOneDelta_of_pointwise (graphPointwise_of_rootAll hHol hGauss hU hstrip hb4 hR)

end S3.M17
