import P.S45.ChartOne
import P.QD.QGChartSpec

/-!
# QD/QGChartOne — `ChartAtOne` at the quarter from `ChartCurveBranch`

the chart (files `ChartOneDefs`, `ChartOneCont`, `ChartOneEnd`, `ChartOneUniq`,
`ChartOneVal`, `ChartOnePt`, `ChartOne` copied; one rename: `sval_unique` → `sval_unique_c1` in `ChartOneUniq`, `ChartOnePt`, clash with `S45/Canon`) proves `ChartAtOne N` from `ChartCurveBranch` (branches
along the chart curve to `t = 0`, stated for any trio) and the section 3 chart (`normalMaps_generic`,
`chartCont_generic`, matched minimum used only through `MM.T` and nonempty lists). Here: `S45.chartCont_generic_trio`,
`S45.chartAtOne_of_branch_trio` (script substitution, with `QGChart`'s `normalMaps_generic_trio`), and at the quarter
`QD.quarter_chartAtOne_of_branch` for the canonical family `chartFam N b`.

`SpecChartData2` replaces the clause `ChartAtOne N` of `SpecChartData` by `Sep S3.G` (B3.4 on `E`, the chart's
list-separation, as in every section 3 chart theorem) and `ChartCurveBranch` for the canonical family;
`QuarterChartSpecInput2` is `QuarterChartSpecInput` with it; `quarterChartSpec_of2` derives the former.
-/

open MvPolynomial Filter Topology Matrix

noncomputable section

namespace Circle

namespace S45

open S3

variable {m₁ m₂ m₃ : ℕ}

local notation "𝕂" => Kbar m₁ m₂ m₃

/-- **`ChartCont` on generic sub-charts** -/
theorem chartCont_generic_trio (T : Trio m₁ m₂ m₃) (hUT : twoR T ≤ twoK T + 2) (hn3 : Nonempty3 m₁ m₂ m₃) (Rsp : SeparatedResponse m₁ m₂ m₃)
    (G : FocalChart m₁ m₂ m₃) (hG : IsFocalChart T Rsp G) :
    ∃ c : MvPolynomial (Idx m₁ m₂ m₃) ℂ, c ≠ 0 ∧ ∀ x, MvPolynomial.eval x c ≠ 0 →
      ‖projE' x - G.v₀‖ < G.ρ → ∃ δ w, ChartCont T G (projE' x) δ w ∧
        ∀ t v, (G.sub (projE' x) δ).Pt t v → G.Pt t v := by
  classical
  have hn := hn3
  obtain ⟨J, c, hJ, hcard, hc, hcA⟩ := generic_block T hn
  refine ⟨c, hc, fun x hx hxρ => ?_⟩
  set v₁ := projE' x
  set z₀ : ℂ × (Idx m₁ m₂ m₃ → ℂ) := ((0 : ℂ), v₁) with hz₀def
  have hz₀ : z₀ ∈ box G := (mem_box_iff G z₀).2 ⟨by show ‖(0 : ℂ)‖ < G.ε; simpa using hG.2.1, hxρ⟩
  have hΔ0 : blkF T hn J G z₀ ≠ 0 := by
    show ((Mt T hn z₀ (pu G z₀)).submatrix (jv J) (jv J)).det ≠ 0
    rw [Mt_zero_sub T hn hJ]; exact hcA x hx
  have cΔ : ContinuousAt (blkF T hn J G) z₀ := (differentiableAt_blkF hn J hG hz₀).continuousAt
  have hbox : ∀ᶠ z in 𝓝 z₀, z ∈ box G := (isOpen_box G).mem_nhds hz₀
  have hev := (local_nondeg hn hG hJ hcard hxρ (hcA x hx)).and (hbox.and (cΔ.eventually_ne hΔ0))
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1 hev
  have hmem : ∀ z ∈ Metric.ball (0 : ℂ) δ ×ˢ Metric.ball v₁ δ, dist z z₀ < δ := by
    rintro ⟨t, v⟩ ⟨ht, hv⟩
    rw [Prod.dist_eq, max_lt_iff]; exact ⟨ht, hv⟩
  set w : ℂ × (Idx m₁ m₂ m₃ → ℂ) → Fin 3 → Idx m₁ m₂ m₃ → ℂ := fun z l =>
    (blkF T hn J G z)⁻¹ • uz T hn J (pu G) z l with hw
  have hPt : ∀ t v, (G.sub v₁ δ).Pt t v → G.Pt t v := fun t v hpt =>
    ((hball (FocalChart.sub_dist hpt)).1 (norm_pos_iff.1 hpt.1) hpt.2.2.1).1
  refine ⟨δ, w, ⟨hδ, fun l => ?_, fun t v hpt l => ?_, fun v hv l => ?_⟩, hPt⟩
  · intro z hz
    have hz' := hball (hmem z hz)
    exact (((differentiableAt_blkF hn J hG hz'.2.1).inv hz'.2.2).smul
      (differentiableAt_uz hn J hG hz'.2.1 l)).differentiableWithinAt
  · have hz := hball (FocalChart.sub_dist hpt)
    obtain ⟨-, -, hUK, -, -⟩ := hz.1 (norm_pos_iff.1 hpt.1) hpt.2.2.1
    rw [mem_Kker_iff]
    show tri (T.tauExp t) (G.y t v) ((blkF T hn J G (t, v))⁻¹ • uz T hn J (pu G) (t, v) l) = 0
    rw [map_smul]
    have h := hUK l
    simp only at h
    rw [h, smul_zero]
  · have hz := hball (hmem (0, v) ⟨by simpa using hδ, by simpa [dist_eq_norm] using hv⟩)
    rw [lsums_eq_us]
    show us ((blkF T hn J G (0, v))⁻¹ • uz T hn J (pu G) (0, v) l) = _
    have e : us ((blkF T hn J G (0, v))⁻¹ • uz T hn J (pu G) (0, v) l) =
        (blkF T hn J G (0, v))⁻¹ • us (uz T hn J (pu G) (0, v) l) := by
      funext i; simp [us, map_smul]
    rw [e, us_uz T hn hJ]
    show (blkF T hn J G (0, v))⁻¹ • (blkF T hn J G (0, v) • Pi.single l 1) = _
    rw [smul_smul, inv_mul_cancel₀ hz.2.2, one_smul]

set_option maxHeartbeats 4000000 in
/-- **`ChartAtOne N` from `ChartCurveBranch`** -/
theorem chartAtOne_of_branch_trio (hHol : HolFDeriv)
    (T : Trio m₁ m₂ m₃) (hUT : twoR T ≤ twoK T + 2) (hn3 : Nonempty3 m₁ m₂ m₃) (Rsp : SeparatedResponse m₁ m₂ m₃) (G : FocalChart m₁ m₂ m₃)
    (hG : IsFocalChart T Rsp G)
    (hsep : ∀ t v v' (l : Fin 3), v ∈ (zeroSum : Submodule ℂ (Idx m₁ m₂ m₃ → ℂ)) →
      v' ∈ (zeroSum : Submodule ℂ (Idx m₁ m₂ m₃ → ℂ)) →
      (∀ a, listOf a = l → v a = v' a) → G.p t v l = G.p t v' l)
    {ED : EigenData T} {s₀ : Fin ED.n} (N : DistNormal ED s₀) {k : ℕ} (f : Fin k → 𝕂)
    (hzi : (zF 𝕂 T)⁻¹ ∈ specAlg f) (hρ : N.ρ ∈ specAlg f) (hν : ∀ i a, N.ν i a ∈ specAlg f)
    (hUi : (uProd m₁ m₂ m₃)⁻¹ ∈ specAlg f) {r : ℕ} (b : Fin r → Idx m₁ m₂ m₃ → 𝕂)
    (hb : ∀ j a, b j a ∈ specAlg f) (hbK : ∀ j, b j ∈ jointSpace 𝕂 T (ED.lam s₀))
    (hB : ChartCurveBranch T G f b hb) : ChartAtOne N := by
  classical
  have hn := hn3
  have hpos : 0 < m₁ ∧ 0 < m₂ ∧ 0 < m₃ := ⟨hn.h₁, hn.h₂, hn.h₃⟩
  obtain ⟨cN, hcN, HN⟩ := normalMaps_generic_trio hHol T hUT hn3 Rsp G hG hsep
  obtain ⟨cC, hcC, HC⟩ := chartCont_generic_trio T hUT hn3 Rsp G hG
  obtain ⟨c₁, hc₁, HB⟩ := hB
  have hS : Sval 𝕂 T N.ρ N.ν / uProd m₁ m₂ m₃ ∈ specAlg f := by
    rw [div_eq_mul_inv]; exact mul_mem (sval_mem N hρ hν) hUi
  refine ⟨k, f, hS, fun c hc => ?_⟩
  -- a generic base point
  obtain ⟨x, hxO, hxc⟩ : ∃ x, ‖projE' x - G.v₀‖ < G.ρ ∧ MvPolynomial.eval x (cN * cC) ≠ 0 := by
    have hO : IsOpen {x : Idx m₁ m₂ m₃ → ℂ | ‖projE' x - G.v₀‖ < G.ρ} :=
      isOpen_lt ((continuous_projE'.sub continuous_const).norm) continuous_const
    have hv₀ : G.v₀ ∈ {x : Idx m₁ m₂ m₃ → ℂ | ‖projE' x - G.v₀‖ < G.ρ} := by
      show ‖projE' G.v₀ - G.v₀‖ < G.ρ
      rw [projE'_of_mem hG.1, sub_self, norm_zero]; exact hG.2.2.1
    obtain ⟨x, hx1, hx2⟩ := (dense_eval_ne_zero (mul_ne_zero hcN hcC)).inter_open_nonempty _ hO ⟨_, hv₀⟩
    exact ⟨x, hx1, hx2⟩
  rw [map_mul] at hxc
  obtain ⟨δN, hδN, hPtN, ρf, hρd, hρ1, hpts⟩ := HN x (left_ne_zero_of_mul hxc) hxO
  obtain ⟨δC, w, ⟨hδC, hwd, hwK, hws⟩, hPtC⟩ := HC x (right_ne_zero_of_mul hxc) hxO
  set v₁ := projE' x
  have hv₁E : v₁ ∈ (zeroSum : Submodule ℂ (Idx m₁ m₂ m₃ → ℂ)) := projE'_mem x
  set δ := min δN δC
  have hδ : 0 < δ := lt_min hδN hδC
  -- the lifts at `t = 0`
  set W : Fin 3 → (Idx m₁ m₂ m₃ → ℂ) → Idx m₁ m₂ m₃ → ℂ := fun l v => w ((0 : ℂ), v) l
  have hWd : ∀ l, DifferentiableOn ℂ (W l) (Metric.ball v₁ δC) := fun l => by
    have hm : Set.MapsTo (fun v : Idx m₁ m₂ m₃ → ℂ => ((0 : ℂ), v)) (Metric.ball v₁ δC)
        (Metric.ball 0 δC ×ˢ Metric.ball v₁ δC) := fun v hv => ⟨by simpa using hδC, hv⟩
    exact (hwd l).comp ((differentiableOn_const _).prodMk differentiableOn_id) hm
  have hWs : ∀ l, lsums (W l v₁) = Pi.single l 1 := fun l => hws v₁ (by simpa using hδC) l
  -- the end point
  set ctot := c * c₁ * uPoly m₁ m₂ m₃
  have hctot : ctot ≠ 0 := mul_ne_zero (mul_ne_zero hc hc₁) (uPoly_ne hn)
  obtain ⟨v, hvE, hvδ, a, hva⟩ := exists_endpoint hHol hn hv₁E hδC W hWd hWs hctot hδ
  set x₀ := v + ∑ l, a l • W l v
  rw [map_mul, map_mul] at hva
  have hx₀c : MvPolynomial.eval x₀ c ≠ 0 := left_ne_zero_of_mul (left_ne_zero_of_mul hva)
  have hx₀c₁ : MvPolynomial.eval x₀ c₁ ≠ 0 := right_ne_zero_of_mul (left_ne_zero_of_mul hva)
  have hx₀U : ∏ i, listSum i x₀ ≠ 0 := by rw [← eval_uPoly]; exact right_ne_zero_of_mul hva
  -- the curve
  set kc : ℝ → Idx m₁ m₂ m₃ → ℂ := fun s => ∑ l, a l • w ((s : ℂ), v) l
  have hvδN : ‖v - v₁‖ < δN := lt_of_lt_of_le hvδ (min_le_left _ _)
  have hvδC : ‖v - v₁‖ < δC := lt_of_lt_of_le hvδ (min_le_right _ _)
  have hmemW : ∀ s : ℝ, 0 ≤ s → s < δ → ((s : ℂ), v) ∈ Metric.ball (0 : ℂ) δC ×ˢ Metric.ball v₁ δC :=
    fun s hs0 hsδ => ⟨by
      rw [Metric.mem_ball, dist_zero_right, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hs0]
      exact lt_of_lt_of_le hsδ (min_le_right _ _), by rw [Metric.mem_ball, dist_eq_norm]; exact hvδC⟩
  have hkc : ContinuousOn kc (Set.Ico 0 δ) := by
    intro s hs
    have hcw : ∀ l, ContinuousWithinAt (fun s : ℝ => w ((s : ℂ), v) l) (Set.Ico 0 δ) s := fun l => by
      have h1 : ContinuousAt (fun z => w z l) ((s : ℂ), v) :=
        ((hwd l _ (hmemW s hs.1 hs.2)).differentiableAt
          ((Metric.isOpen_ball.prod Metric.isOpen_ball).mem_nhds (hmemW s hs.1 hs.2))).continuousAt
      exact (ContinuousAt.comp (g := fun z => w z l) (f := fun s : ℝ => ((s : ℂ), v)) h1
        (Complex.continuous_ofReal.prodMk continuous_const).continuousAt).continuousWithinAt
    exact tendsto_finsetSum _ fun l _ => (hcw l).const_smul (a l)
  have hsubPt : ∀ s ∈ Set.Ioo (0 : ℝ) δ, (G.sub v₁ δ).Pt (s : ℂ) v := fun s hs =>
    ⟨by rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hs.1]; exact hs.1,
      by rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hs.1]; exact hs.2, hvE, hvδ⟩
  have hcurve : ∀ s ∈ Set.Ioo (0 : ℝ) δ, G.Pt (s : ℂ) v ∧ kc s ∈ G.Kker T s v := by
    intro s hs
    have hpC := sub_pt_mono (min_le_right δN δC) (hsubPt s hs)
    refine ⟨hPtC _ _ hpC, ?_⟩
    have hK := fun l => hwK _ _ hpC l
    show Matrix.mulVec (T.Lt s (G.y s v)) (kc s) = 0
    simp only [kc, Matrix.mulVec_sum, Matrix.mulVec_smul]
    refine Finset.sum_eq_zero fun l _ => ?_
    rw [show Matrix.mulVec (T.Lt s (G.y s v)) (w ((s : ℂ), v) l) = 0 from hK l, smul_zero]
  have hkc0 : v + kc 0 = x₀ := by simp [kc, x₀, W]
  obtain ⟨ε, ⟨hε0, hεδ⟩, H, hspan⟩ := HB v kc δ hδ hkc hcurve (by rw [hkc0]; exact hx₀c₁)
  -- continuity facts at `0`
  have hv0box : ((0 : ℂ), v) ∈ box G := (mem_box_iff G _).2
    ⟨by simpa using hG.2.1, by
      -- `G.Pt` at a point of the sub-chart over `v`
      have hp := hPtN _ _ (sub_pt_mono (min_le_left δN δC) (hsubPt (δ / 2) ⟨half_pos hδ, half_lt_self hδ⟩))
      exact hp.2.2.2⟩
  have hkcw : ContinuousWithinAt kc (Set.Ioi 0) 0 :=
    (hkc 0 ⟨le_rfl, hδ⟩).mono_of_mem_nhdsWithin
      (Filter.mem_of_superset (Ioo_mem_nhdsGT hδ) Set.Ioo_subset_Ico_self)
  have hXw : ContinuousWithinAt (fun s : ℝ => shiftV T s (G.y s v + kc s)) (Set.Ioi 0) 0 :=
    cwa_shiftV ((cwa_y hG hv0box).add hkcw)
  have hX0 : shiftV T (0 : ℝ) (G.y (0 : ℝ) v + kc 0) = x₀ := by
    rw [← hkc0]; funext a; simp [shiftV, FocalChart.y]
  -- the curve spec
  have hlim : Tendsto (chartCurve T G v kc) (𝓝[>] 0) (𝓝 fun o => Option.elim o 1 x₀) := by
    refine tendsto_pi_nhds.2 fun o => ?_
    cases o with
    | none =>
      show Tendsto (fun s : ℝ => Complex.exp s) (𝓝[>] 0) (𝓝 1)
      have h : Tendsto (fun s : ℝ => Complex.exp s) (𝓝 0) (𝓝 (Complex.exp ((0 : ℝ) : ℂ))) :=
        (Complex.continuous_exp.comp Complex.continuous_ofReal).tendsto 0
      rw [Complex.ofReal_zero, Complex.exp_zero] at h
      exact h.mono_left nhdsWithin_le_nhds
    | some a =>
      show Tendsto (fun s : ℝ => shiftV T s (G.y s v + kc s) a) (𝓝[>] 0) (𝓝 (x₀ a))
      have h := hXw.tendsto
      rw [hX0] at h
      exact (continuous_apply a).continuousAt.tendsto.comp h
  refine ⟨⟨ε, hε0, chartCurve T G v kc, H.hom, H.coord, H.cont, x₀, hlim⟩, hx₀c, ?_⟩
  -- the value of `S/U` along the curve
  set Q : ℝ → ℂ := fun s => ρf s v * (∏ i, G.nu s v (kc s) i) *
    (∏ i, listSum i (shiftV T s (G.y s v + kc s)))⁻¹
  have hval : ∀ s ∈ Set.Ioo 0 ε, H.hom s ⟨_, hS⟩ = Q s := by
    intro s hs
    have hsδ : s ∈ Set.Ioo (0 : ℝ) δ := ⟨hs.1, lt_of_lt_of_le hs.2 hεδ⟩
    have hpN := sub_pt_mono (min_le_left δN δC) (hsubPt s hsδ)
    obtain ⟨hρ0, hi, hii, -, hiv, -⟩ := hpts _ _ hpN
    set φ := H.hom s
    have hφ : ∀ o, φ ⟨gco o, gco_mem f o⟩ = chartCurve T G v kc s o := H.coord s hs
    set Kc : Submodule ℂ (Idx m₁ m₂ m₃ → ℂ) := LinearMap.ker (T.Lt s (G.y s v)).mulVecLin
    have hKc : ∀ h, h ∈ Kc ↔ h ∈ G.Kker T s v := fun h => Iff.rfl
    have hS1 := sval_pv_eq N φ hφ hρ hν hzi b hb hbK Kc (shiftL T s)
      (fun i q hq a ha => by simp [shiftL_apply, shiftV, hq a ha])
      (fun h hh => hspan s hs h ((hKc h).1 hh))
      (nuL G s v) hρ0
      (fun i q hq => nu_support i q hq)
      (fun j => by
        obtain ⟨h, hh, hνh⟩ := hi (Pi.single j 1)
        exact ⟨h, (hKc h).2 hh, hνh⟩)
      (fun h hh l hl q => tau_chart hii ((hKc h).1 hh) ((hKc l).1 hl) q)
      (G.y s v + kc s) rfl
    -- `ν(y) = 0`
    have hy0 : G.nu s v (G.y s v) = 0 := hiv.2
    have hnu : ∀ i, G.nu s v (G.y s v + kc s) i = G.nu s v (kc s) i := fun i => by
      rw [← nuL_apply, map_add, nuL_apply, nuL_apply, hy0, zero_add]
    have hUval := pv_uProd φ hφ
    have e1 : (⟨Sval 𝕂 T N.ρ N.ν / uProd m₁ m₂ m₃, hS⟩ : specAlg f) =
        ⟨Sval 𝕂 T N.ρ N.ν, sval_mem N hρ hν⟩ * ⟨(uProd m₁ m₂ m₃)⁻¹, hUi⟩ := by
      apply Subtype.ext; simp [div_eq_mul_inv]
    rw [e1, map_mul]
    have e2 : φ ⟨Sval 𝕂 T N.ρ N.ν, sval_mem N hρ hν⟩ = ρf s v * ∏ i, G.nu s v (kc s) i := by
      have := hS1; simp only [nuL_apply, hnu] at this; exact this
    have e3 : φ ⟨(uProd m₁ m₂ m₃)⁻¹, hUi⟩ = (∏ i, listSum i (shiftV T s (G.y s v + kc s)))⁻¹ := by
      have := pv_inv φ _ uProd_mem (uProd_ne hpos) hUi
      rw [hUval] at this
      exact this
    rw [e2, e3]
  -- the limit of `Q`
  have hρw : ContinuousWithinAt (fun s : ℝ => ρf s v) (Set.Ioi 0) 0 := by
    have hz : ((0 : ℂ), v) ∈ Metric.ball (0 : ℂ) δN ×ˢ Metric.ball v₁ δN :=
      ⟨by simpa using hδN, by rw [Metric.mem_ball, dist_eq_norm]; exact hvδN⟩
    have h1 : ContinuousAt (fun z : ℂ × (Idx m₁ m₂ m₃ → ℂ) => ρf z.1 z.2) ((0 : ℂ), v) :=
      ((hρd _ hz).differentiableAt ((Metric.isOpen_ball.prod Metric.isOpen_ball).mem_nhds hz)).continuousAt
    exact ContinuousAt.comp_continuousWithinAt (g := fun z : ℂ × (Idx m₁ m₂ m₃ → ℂ) => ρf z.1 z.2)
      (f := fun s : ℝ => ((s : ℂ), v)) h1 (cwa_ofReal.prodMk continuousWithinAt_const)
  have hP1 : ContinuousWithinAt (fun s : ℝ => ∏ i, G.nu s v (kc s) i) (Set.Ioi 0) 0 :=
    tendsto_finsetProd _ fun i _ => cwa_nu hHol hG hv0box hkcw i
  have hP2 : ContinuousWithinAt (fun s : ℝ => ∏ i, listSum i (shiftV T s (G.y s v + kc s))) (Set.Ioi 0) 0 :=
    tendsto_finsetProd _ fun i _ => (continuous_listSum i).continuousAt.comp_continuousWithinAt hXw
  have hP20 : ∏ i, listSum i (shiftV T ((0 : ℝ) : ℂ) (G.y ((0 : ℝ) : ℂ) v + kc 0)) ≠ 0 := by
    rw [hX0]; exact hx₀U
  have hQw : ContinuousWithinAt Q (Set.Ioi 0) 0 := (hρw.mul hP1).mul (hP2.inv₀ hP20)
  have hQ0 : Q 0 = 1 := by
    show ρf ((0 : ℝ) : ℂ) v * (∏ i, G.nu ((0 : ℝ) : ℂ) v (kc 0) i) *
      (∏ i, listSum i (shiftV T ((0 : ℝ) : ℂ) (G.y ((0 : ℝ) : ℂ) v + kc 0)))⁻¹ = 1
    rw [hX0, Complex.ofReal_zero, hρ1 v (by simpa [FocalChart.sub] using hvδN)]
    have hnu0 : ∀ i, G.nu 0 v (kc 0) i = listSum i x₀ := fun i => by
      rw [← hkc0, map_add]
      have : listSum i v = 0 := (Submodule.mem_iInf _).mp hvE i
      simp [FocalChart.nu, this]
    simp only [hnu0, one_mul]
    exact mul_inv_cancel₀ hx₀U
  have hlimQ : Tendsto Q (𝓝[>] 0) (𝓝 1) := by rw [← hQ0]; exact hQw.tendsto
  refine hlimQ.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT hε0] with s hs
  exact (hval s hs).symm

end S45

namespace QD

open S45

variable {m₁ m₂ m₃ : ℕ}

/-- **`ChartAtOne N` at the quarter** from `ChartCurveBranch` for the canonical family -/
theorem quarter_chartAtOne_of_branch (QM : QuarterModel m₁ m₂ m₃) (S3 : S3Data QM.T) (hsep : _root_.S3.Sep S3.G)
    {ED : EigenData QM.T} {s₀ : Fin ED.n} (N : DistNormal ED s₀) {r : ℕ}
    (b : Fin r → Idx m₁ m₂ m₃ → Kbar m₁ m₂ m₃) (hbK : ∀ j, b j ∈ jointSpace (Kbar m₁ m₂ m₃) QM.T (ED.lam s₀))
    (hB : ChartCurveBranch QM.T S3.G (fun i : Fin (chartFam N b).length => (chartFam N b).get i) b
      (fun j a => mem_chartFam (b_mem_chartFam N b j a))) : ChartAtOne N :=
  chartAtOne_of_branch_trio AlgBranch.holFDeriv QM.T (QA.quarterUnitaryRankBound QM) (quarter_nonempty3 QM)
    S3.Rsp S3.G S3.hG hsep N _ (mem_chartFam (head_mem_chartFam N b (by simp)))
    (mem_chartFam (head_mem_chartFam N b (by simp))) (fun i a => mem_chartFam (nu_mem_chartFam N b i a))
    (mem_chartFam (head_mem_chartFam N b (by simp))) b _ hbK hB

end QD

end Circle
