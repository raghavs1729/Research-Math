import P.S45.ChartOnePt
import P.S45.AlgBranchHol

/-!
# S45/ChartOne — `ChartAtOne N` from the curve input `ChartCurveBranch`

`chartAtOne_of_branch`: for a `DistNormal N` of the distinguished eigenform, a finite family `f` whose subalgebra
contains `ρ`, `ν`, `z⁻¹`, `U⁻¹` and a spanning family `b` of `K_{s₀}`, the input `ChartCurveBranch` (branch
homomorphisms along the chart curves, identified with the chart) implies `ChartAtOne N`.

Proof. Given `c ≠ 0`: choose a generic base point `v₁` of a sub-chart carrying the normal maps
(`S3.normalMaps_generic`) and the continued lifts (`chartCont_generic`); by `exists_endpoint` choose `v ∈ E` near
`v₁` and `a ∈ ℂ³` with `c · c₁ · U` nonzero at `x₀ = v + Σ a_l w_l(0, v)`; take the curve with
`k(s) = Σ a_l w_l(s, v) ∈ K(s, v)` and its branch homomorphisms from `ChartCurveBranch`. At each curve point the
value of `S/U` is `ρ(s, v) ∏ ν_i(s, v)(k(s)) / ∏ u_i(e^{sb}(y + k(s)))` (`sval_pv_eq`, with `ν(y) = 0`), which tends
to `1 · ∏ u_i(k(0)) / ∏ u_i(x₀) = 1` (`ρ(0, v) = 1`, `ν(0, ·) = u`, `u(v) = 0`).
-/

open MvPolynomial Filter Topology

noncomputable section

namespace Circle

namespace S45

open S3

variable {m₁ m₂ m₃ : ℕ}

local notation "𝕂" => Kbar m₁ m₂ m₃

/-! ### small facts -/

theorem sub_pt_mono {G : FocalChart m₁ m₂ m₃} {v₁ : Idx m₁ m₂ m₃ → ℂ} {δ δ' : ℝ} (h : δ ≤ δ') {t : ℂ}
    {v : Idx m₁ m₂ m₃ → ℂ} (hpt : (G.sub v₁ δ).Pt t v) : (G.sub v₁ δ').Pt t v :=
  ⟨hpt.1, lt_of_lt_of_le hpt.2.1 h, hpt.2.2.1, lt_of_lt_of_le hpt.2.2.2 h⟩

theorem continuous_projE' : Continuous (projE' : (Idx m₁ m₂ m₃ → ℂ) → Idx m₁ m₂ m₃ → ℂ) := by
  have : (projE' : (Idx m₁ m₂ m₃ → ℂ) → Idx m₁ m₂ m₃ → ℂ) = fun x => Matrix.mulVec (Fuchs.projZ ℂ) x :=
    funext projE'_eq_projZ
  rw [this]; exact continuous_const.matrix_mulVec continuous_id

theorem continuous_listSum (i : Fin 3) : Continuous (fun x : Idx m₁ m₂ m₃ → ℂ => listSum i x) :=
  (lsumL i).continuous

theorem continuous_projL (i : Fin 3) : Continuous (FocalChart.projL (m₁ := m₁) (m₂ := m₂) (m₃ := m₃) i) := by
  refine continuous_pi fun a => ?_
  simp only [FocalChart.projL]
  split_ifs
  · exact (continuous_apply a).sub (continuous_const.mul (continuous_listSum i))
  · exact continuous_const

theorem continuous_eOf : Continuous (eOf : (Fin 3 → ℂ) → Idx m₁ m₂ m₃ → ℂ) := by
  unfold eOf
  exact continuous_finsetSum _ fun l _ => (continuous_apply l).smul continuous_const

/-- the `U` polynomial -/
def uPoly (m₁ m₂ m₃ : ℕ) : MvPolynomial (Idx m₁ m₂ m₃) ℂ :=
  ∏ i : Fin 3, ∑ a ∈ Finset.univ.filter (fun a : Idx m₁ m₂ m₃ => listOf a = i), X a

theorem eval_uPoly (x : Idx m₁ m₂ m₃ → ℂ) : MvPolynomial.eval x (uPoly m₁ m₂ m₃) = ∏ i, listSum i x := by
  simp [uPoly, listSum]

theorem uPoly_ne (hn : Nonempty3 m₁ m₂ m₃) : uPoly m₁ m₂ m₃ ≠ 0 := by
  intro h
  have := eval_uPoly (eOf (fun _ => (1 : ℂ)) : Idx m₁ m₂ m₃ → ℂ)
  rw [h, map_zero] at this
  simp [listSum_eOf hn] at this

theorem uProd_mem {k : ℕ} {f : Fin k → 𝕂} : uProd m₁ m₂ m₃ ∈ specAlg f :=
  Subalgebra.prod_mem _ fun _ _ => Subalgebra.sum_mem _ fun a _ => gco_mem f (some a)

theorem pv_uProd {k : ℕ} {f : Fin k → 𝕂} (φ : specAlg f →ₐ[ℂ] ℂ) {p : ZX m₁ m₂ m₃ → ℂ}
    (hφ : ∀ o, φ ⟨gco o, gco_mem f o⟩ = p o) :
    pv φ (uProd m₁ m₂ m₃) uProd_mem = ∏ i, listSum i (fun a => p (some a)) := by
  have e : uProd m₁ m₂ m₃ = ∏ i : Fin 3, ∑ a ∈ Finset.univ.filter (fun a : Idx m₁ m₂ m₃ => listOf a = i),
      gco (some a) := rfl
  rw [pv_congr φ e _ (Subalgebra.prod_mem _ fun i _ => Subalgebra.sum_mem _ fun a _ => gco_mem f (some a)),
    pv_prod φ _ _ (fun i => Subalgebra.sum_mem _ fun a _ => gco_mem f (some a))]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [pv_sum φ _ _ (fun a => gco_mem f (some a))]
  exact Finset.sum_congr rfl fun a _ => hφ (some a)

/-! ### the limits along the curve -/

section Lim

variable {T : Trio m₁ m₂ m₃} {Rsp : SeparatedResponse m₁ m₂ m₃} {G : FocalChart m₁ m₂ m₃}

theorem cwa_ofReal : ContinuousWithinAt (fun s : ℝ => (s : ℂ)) (Set.Ioi 0) 0 :=
  Complex.continuous_ofReal.continuousWithinAt

theorem cwa_p (hG : IsFocalChart T Rsp G) {v : Idx m₁ m₂ m₃ → ℂ} (hv : ((0 : ℂ), v) ∈ box G) :
    ContinuousWithinAt (fun s : ℝ => G.p s v) (Set.Ioi 0) 0 := by
  have h1 : ContinuousAt (pu G) ((0 : ℂ), v) := (differentiableAt_pu hG hv).continuousAt
  have h2 : ContinuousWithinAt (fun s : ℝ => ((s : ℂ), v)) (Set.Ioi 0) 0 :=
    cwa_ofReal.prodMk continuousWithinAt_const
  exact ContinuousAt.comp_continuousWithinAt (g := pu G) (by simpa using h1) h2

theorem cwa_y (hG : IsFocalChart T Rsp G) {v : Idx m₁ m₂ m₃ → ℂ} (hv : ((0 : ℂ), v) ∈ box G) :
    ContinuousWithinAt (fun s : ℝ => G.y s v) (Set.Ioi 0) 0 := by
  unfold FocalChart.y
  have h := (continuous_eOf (m₁ := m₁) (m₂ := m₂) (m₃ := m₃)).continuousAt.comp_continuousWithinAt (cwa_p hG hv)
  have : (fun s : ℝ => v + (s : ℂ) • ∑ l, G.p s v l • eVec l) = fun s : ℝ => v + (s : ℂ) • eOf (G.p s v) := rfl
  rw [this]
  exact continuousWithinAt_const.add (cwa_ofReal.smul h)

theorem cwa_shiftV {w : ℝ → Idx m₁ m₂ m₃ → ℂ} (hw : ContinuousWithinAt w (Set.Ioi 0) 0) :
    ContinuousWithinAt (fun s : ℝ => shiftV T s (w s)) (Set.Ioi 0) 0 := by
  refine continuousWithinAt_pi.2 fun a => ?_
  simp only [shiftV]
  exact ((Complex.continuous_exp.comp (Complex.continuous_ofReal.mul continuous_const)).continuousWithinAt).mul
    ((continuous_apply a).continuousAt.comp_continuousWithinAt hw)

theorem cwa_nu (hHol : HolFDeriv) (hG : IsFocalChart T Rsp G) {v : Idx m₁ m₂ m₃ → ℂ}
    (hv : ((0 : ℂ), v) ∈ box G) {w : ℝ → Idx m₁ m₂ m₃ → ℂ} (hw : ContinuousWithinAt w (Set.Ioi 0) 0)
    (i : Fin 3) : ContinuousWithinAt (fun s : ℝ => G.nu s v (w s) i) (Set.Ioi 0) 0 := by
  set F : ℂ × (Idx m₁ m₂ m₃ → ℂ) → ℂ := fun z => G.p z.1 z.2 i
  have hFd : DifferentiableOn ℂ F (box G) := fun z hz =>
    ((differentiableAt_pi.1 (differentiableAt_pu hG hz)) i).differentiableWithinAt
  have hF' := differentiableOn_fderiv hHol (isOpen_box G) hFd
  have hcF : ContinuousAt (fderiv ℂ F) ((0 : ℂ), v) :=
    ((hF' _ hv).differentiableAt ((isOpen_box G).mem_nhds hv)).continuousAt
  -- `dG` through the full derivative near `t = 0`
  have hev : ∀ᶠ s : ℝ in 𝓝[Set.Ioi 0] 0, G.nu s v (w s) i =
      listSum i (w s) + (s : ℂ) * -((fderiv ℂ F ((s : ℂ), v)) (0, FocalChart.projL i (w s))) := by
    have hball : ∀ᶠ s : ℝ in 𝓝 0, ((s : ℂ), v) ∈ box G := by
      have hc : ContinuousAt (fun s : ℝ => ((s : ℂ), v)) 0 :=
        (Complex.continuous_ofReal.prodMk continuous_const).continuousAt
      exact hc.preimage_mem_nhds (by simpa using (isOpen_box G).mem_nhds hv)
    filter_upwards [nhdsWithin_le_nhds hball] with s hs
    have hd : DifferentiableAt ℂ F ((s : ℂ), v) := (hFd _ hs).differentiableAt ((isOpen_box G).mem_nhds hs)
    simp only [FocalChart.nu, FocalChart.dG]
    rw [show (fun v' => G.p s v' i) = fun v' => F ((s : ℂ), v') from rfl, fderiv_partial hd]
    rfl
  refine ContinuousWithinAt.congr_of_eventuallyEq ?_ hev ?_
  · have h1 : ContinuousWithinAt (fun s : ℝ => fderiv ℂ F ((s : ℂ), v)) (Set.Ioi 0) 0 := by
      have h2 : ContinuousWithinAt (fun s : ℝ => ((s : ℂ), v)) (Set.Ioi 0) 0 :=
        cwa_ofReal.prodMk continuousWithinAt_const
      exact ContinuousAt.comp_continuousWithinAt (g := fderiv ℂ F) (by simpa using hcF) h2
    have h3 : ContinuousWithinAt (fun s : ℝ => ((0 : ℂ), FocalChart.projL i (w s))) (Set.Ioi 0) 0 :=
      continuousWithinAt_const.prodMk ((continuous_projL i).continuousAt.comp_continuousWithinAt hw)
    exact ((continuous_listSum i).continuousAt.comp_continuousWithinAt hw).add
      (cwa_ofReal.mul (h1.clm_apply h3).neg)
  · simp [FocalChart.nu, FocalChart.dG]

end Lim

/-- the chart identity in shifted form -/
theorem tau_chart {T : Trio m₁ m₂ m₃} {G : FocalChart m₁ m₂ m₃} {t : ℂ} {v : Idx m₁ m₂ m₃ → ℂ} {ρ : ℂ}
    (hii : ∀ p, ∀ h ∈ G.Kker T t v, ∀ l ∈ G.Kker T t v,
      tau3 T t p h l = ρ * FocalChart.det3 (G.nu t v p) (G.nu t v h) (G.nu t v l))
    {h l : Idx m₁ m₂ m₃ → ℂ} (hh : h ∈ G.Kker T t v) (hl : l ∈ G.Kker T t v) (q : Idx m₁ m₂ m₃ → ℂ) :
    tauPt T (Complex.exp t) (shiftV T t h) (shiftV T t l) (shiftV T t q) =
      ρ * trip (nuL G t v h) (nuL G t v l) (nuL G t v q) := by
  rw [← tri_shift, ← (alt3_tauExp T t).cyc' h l q, ← tau3_eq_tri, hii q h hh l hl, det3_eq]
  simp only [nuL_apply, det3, trip]
  ring

theorem nu_support {G : FocalChart m₁ m₂ m₃} {t : ℂ} {v : Idx m₁ m₂ m₃ → ℂ} (i : Fin 3)
    (q : Idx m₁ m₂ m₃ → ℂ) (hq : ∀ a, listOf a = i → q a = 0) : nuL G t v q i = 0 := by
  have hl : listSum i q = 0 := by
    show (∑ a ∈ Finset.univ.filter (fun a : Idx m₁ m₂ m₃ => listOf a = i), q a) = 0
    exact Finset.sum_eq_zero fun a ha => hq a (Finset.mem_filter.1 ha).2
  have hp : FocalChart.projL i q = 0 := by
    funext a; simp only [FocalChart.projL]; split_ifs with h
    · rw [hq a h, hl]; simp
    · rfl
  show G.nu t v q i = 0
  simp [FocalChart.nu, hl, hp]

/-! ### the main theorem -/

variable {T : Trio m₁ m₂ m₃} {ED : EigenData T}

set_option maxHeartbeats 4000000 in
/-- **`ChartAtOne N` from `ChartCurveBranch`** -/
theorem chartAtOne_of_branch (hHol : HolFDeriv) (hU : UnitaryRankBound) (hstrip : StripTheorem)
    (MM : MatchedMinimum m₁ m₂ m₃) (Rsp : SeparatedResponse m₁ m₂ m₃) (G : FocalChart m₁ m₂ m₃)
    (hG : IsFocalChart MM.T Rsp G)
    (hsep : ∀ t v v' (l : Fin 3), v ∈ (zeroSum : Submodule ℂ (Idx m₁ m₂ m₃ → ℂ)) →
      v' ∈ (zeroSum : Submodule ℂ (Idx m₁ m₂ m₃ → ℂ)) →
      (∀ a, listOf a = l → v a = v' a) → G.p t v l = G.p t v' l)
    {ED : EigenData MM.T} {s₀ : Fin ED.n} (N : DistNormal ED s₀) {k : ℕ} (f : Fin k → 𝕂)
    (hzi : (zF 𝕂 MM.T)⁻¹ ∈ specAlg f) (hρ : N.ρ ∈ specAlg f) (hν : ∀ i a, N.ν i a ∈ specAlg f)
    (hUi : (uProd m₁ m₂ m₃)⁻¹ ∈ specAlg f) {r : ℕ} (b : Fin r → Idx m₁ m₂ m₃ → 𝕂)
    (hb : ∀ j a, b j a ∈ specAlg f) (hbK : ∀ j, b j ∈ jointSpace 𝕂 MM.T (ED.lam s₀))
    (hB : ChartCurveBranch MM.T G f b hb) : ChartAtOne N := by
  classical
  have hn := nonempty3_of_MM MM
  have hpos : 0 < m₁ ∧ 0 < m₂ ∧ 0 < m₃ := ⟨hn.h₁, hn.h₂, hn.h₃⟩
  obtain ⟨cN, hcN, HN⟩ := normalMaps_generic hHol hU hstrip MM Rsp G hG hsep
  obtain ⟨cC, hcC, HC⟩ := chartCont_generic MM Rsp G hG
  obtain ⟨c₁, hc₁, HB⟩ := hB
  have hS : Sval 𝕂 MM.T N.ρ N.ν / uProd m₁ m₂ m₃ ∈ specAlg f := by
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
  have hcurve : ∀ s ∈ Set.Ioo (0 : ℝ) δ, G.Pt (s : ℂ) v ∧ kc s ∈ G.Kker MM.T s v := by
    intro s hs
    have hpC := sub_pt_mono (min_le_right δN δC) (hsubPt s hs)
    refine ⟨hPtC _ _ hpC, ?_⟩
    have hK := fun l => hwK _ _ hpC l
    show Matrix.mulVec (MM.T.Lt s (G.y s v)) (kc s) = 0
    simp only [kc, Matrix.mulVec_sum, Matrix.mulVec_smul]
    refine Finset.sum_eq_zero fun l _ => ?_
    rw [show Matrix.mulVec (MM.T.Lt s (G.y s v)) (w ((s : ℂ), v) l) = 0 from hK l, smul_zero]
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
  have hXw : ContinuousWithinAt (fun s : ℝ => shiftV MM.T s (G.y s v + kc s)) (Set.Ioi 0) 0 :=
    cwa_shiftV ((cwa_y hG hv0box).add hkcw)
  have hX0 : shiftV MM.T (0 : ℝ) (G.y (0 : ℝ) v + kc 0) = x₀ := by
    rw [← hkc0]; funext a; simp [shiftV, FocalChart.y]
  -- the curve spec
  have hlim : Tendsto (chartCurve MM.T G v kc) (𝓝[>] 0) (𝓝 fun o => Option.elim o 1 x₀) := by
    refine tendsto_pi_nhds.2 fun o => ?_
    cases o with
    | none =>
      show Tendsto (fun s : ℝ => Complex.exp s) (𝓝[>] 0) (𝓝 1)
      have h : Tendsto (fun s : ℝ => Complex.exp s) (𝓝 0) (𝓝 (Complex.exp ((0 : ℝ) : ℂ))) :=
        (Complex.continuous_exp.comp Complex.continuous_ofReal).tendsto 0
      rw [Complex.ofReal_zero, Complex.exp_zero] at h
      exact h.mono_left nhdsWithin_le_nhds
    | some a =>
      show Tendsto (fun s : ℝ => shiftV MM.T s (G.y s v + kc s) a) (𝓝[>] 0) (𝓝 (x₀ a))
      have h := hXw.tendsto
      rw [hX0] at h
      exact (continuous_apply a).continuousAt.tendsto.comp h
  refine ⟨⟨ε, hε0, chartCurve MM.T G v kc, H.hom, H.coord, H.cont, x₀, hlim⟩, hx₀c, ?_⟩
  -- the value of `S/U` along the curve
  set Q : ℝ → ℂ := fun s => ρf s v * (∏ i, G.nu s v (kc s) i) *
    (∏ i, listSum i (shiftV MM.T s (G.y s v + kc s)))⁻¹
  have hval : ∀ s ∈ Set.Ioo 0 ε, H.hom s ⟨_, hS⟩ = Q s := by
    intro s hs
    have hsδ : s ∈ Set.Ioo (0 : ℝ) δ := ⟨hs.1, lt_of_lt_of_le hs.2 hεδ⟩
    have hpN := sub_pt_mono (min_le_left δN δC) (hsubPt s hsδ)
    obtain ⟨hρ0, hi, hii, -, hiv, -⟩ := hpts _ _ hpN
    set φ := H.hom s
    have hφ : ∀ o, φ ⟨gco o, gco_mem f o⟩ = chartCurve MM.T G v kc s o := H.coord s hs
    set Kc : Submodule ℂ (Idx m₁ m₂ m₃ → ℂ) := LinearMap.ker (MM.T.Lt s (G.y s v)).mulVecLin
    have hKc : ∀ h, h ∈ Kc ↔ h ∈ G.Kker MM.T s v := fun h => Iff.rfl
    have hS1 := sval_pv_eq N φ hφ hρ hν hzi b hb hbK Kc (shiftL MM.T s)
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
    have e1 : (⟨Sval 𝕂 MM.T N.ρ N.ν / uProd m₁ m₂ m₃, hS⟩ : specAlg f) =
        ⟨Sval 𝕂 MM.T N.ρ N.ν, sval_mem N hρ hν⟩ * ⟨(uProd m₁ m₂ m₃)⁻¹, hUi⟩ := by
      apply Subtype.ext; simp [div_eq_mul_inv]
    rw [e1, map_mul]
    have e2 : φ ⟨Sval 𝕂 MM.T N.ρ N.ν, sval_mem N hρ hν⟩ = ρf s v * ∏ i, G.nu s v (kc s) i := by
      have := hS1; simp only [nuL_apply, hnu] at this; exact this
    have e3 : φ ⟨(uProd m₁ m₂ m₃)⁻¹, hUi⟩ = (∏ i, listSum i (shiftV MM.T s (G.y s v + kc s)))⁻¹ := by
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
  have hP2 : ContinuousWithinAt (fun s : ℝ => ∏ i, listSum i (shiftV MM.T s (G.y s v + kc s))) (Set.Ioi 0) 0 :=
    tendsto_finsetProd _ fun i _ => (continuous_listSum i).continuousAt.comp_continuousWithinAt hXw
  have hP20 : ∏ i, listSum i (shiftV MM.T ((0 : ℝ) : ℂ) (G.y ((0 : ℝ) : ℂ) v + kc 0)) ≠ 0 := by
    rw [hX0]; exact hx₀U
  have hQw : ContinuousWithinAt Q (Set.Ioi 0) 0 := (hρw.mul hP1).mul (hP2.inv₀ hP20)
  have hQ0 : Q 0 = 1 := by
    show ρf ((0 : ℝ) : ℂ) v * (∏ i, G.nu ((0 : ℝ) : ℂ) v (kc 0) i) *
      (∏ i, listSum i (shiftV MM.T ((0 : ℝ) : ℂ) (G.y ((0 : ℝ) : ℂ) v + kc 0)))⁻¹ = 1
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

set_option maxHeartbeats 4000000 in
/-- **the chart curves with their branch homomorphisms, `S/U → 1`** from `ChartCurveBranchG` (curves inside generic
sub-charts); the family `f`, the curves, the identification with the chart (span condition) and the end point are
exposed (used for the root of the power cover, `RootChart*`) -/
theorem chartCurves_of_branchG_phi {Φ : ℂ → (Idx m₁ m₂ m₃ → ℂ) → Prop} (hHol : HolFDeriv) (hU : UnitaryRankBound) (hstrip : StripTheorem)
    (MM : MatchedMinimum m₁ m₂ m₃) (Rsp : SeparatedResponse m₁ m₂ m₃) (G : FocalChart m₁ m₂ m₃)
    (hG : IsFocalChart MM.T Rsp G)
    (hsep : ∀ t v v' (l : Fin 3), v ∈ (zeroSum : Submodule ℂ (Idx m₁ m₂ m₃ → ℂ)) →
      v' ∈ (zeroSum : Submodule ℂ (Idx m₁ m₂ m₃ → ℂ)) →
      (∀ a, listOf a = l → v a = v' a) → G.p t v l = G.p t v' l)
    {ED : EigenData MM.T} {s₀ : Fin ED.n} (N : DistNormal ED s₀) {k : ℕ} (f : Fin k → 𝕂)
    (hzi : (zF 𝕂 MM.T)⁻¹ ∈ specAlg f) (hρ : N.ρ ∈ specAlg f) (hν : ∀ i a, N.ν i a ∈ specAlg f)
    (hUi : (uProd m₁ m₂ m₃)⁻¹ ∈ specAlg f) {r : ℕ} (b : Fin r → Idx m₁ m₂ m₃ → 𝕂)
    (hb : ∀ j a, b j a ∈ specAlg f) (hbK : ∀ j, b j ∈ jointSpace 𝕂 MM.T (ED.lam s₀))
    (hΦG : OnGenSub G Φ) (hB : ChartCurveBranchG Φ MM.T G f b hb) :
    ∃ hS : Sval 𝕂 MM.T N.ρ N.ν / uProd m₁ m₂ m₃ ∈ specAlg f,
      ∀ c : MvPolynomial (Idx m₁ m₂ m₃) ℂ, c ≠ 0 → ∃ (v : Idx m₁ m₂ m₃ → ℂ) (kc : ℝ → Idx m₁ m₂ m₃ → ℂ) (ε : ℝ)
        (H : CurveHom f (chartCurve MM.T G v kc) ε), 0 < ε ∧ ContinuousOn kc (Set.Ico 0 ε) ∧
        (∀ s ∈ Set.Ioo 0 ε, G.Pt (s : ℂ) v ∧ kc s ∈ G.Kker MM.T s v) ∧
        (∀ s ∈ Set.Ioo (0 : ℝ) ε, Φ (s : ℂ) v) ∧
        MvPolynomial.eval (v + kc 0) c ≠ 0 ∧
        Tendsto (chartCurve MM.T G v kc) (𝓝[>] 0) (𝓝 fun o => Option.elim o 1 (v + kc 0)) ∧
        (∀ s ∈ Set.Ioo 0 ε, ∀ h ∈ G.Kker MM.T s v, shiftV MM.T s h ∈
          Submodule.span ℂ (Set.range fun j => fun a => H.hom s ⟨b j a, hb j a⟩)) ∧
        Tendsto (fun s => H.hom s ⟨_, hS⟩) (𝓝[>] 0) (𝓝 1) := by
  classical
  have hn := nonempty3_of_MM MM
  have hpos : 0 < m₁ ∧ 0 < m₂ ∧ 0 < m₃ := ⟨hn.h₁, hn.h₂, hn.h₃⟩
  obtain ⟨cN, hcN, HN⟩ := normalMaps_generic hHol hU hstrip MM Rsp G hG hsep
  obtain ⟨cC, hcC, HC⟩ := chartCont_generic MM Rsp G hG
  obtain ⟨c₁, hc₁, HB⟩ := hB
  obtain ⟨cΦ, hcΦ, HΦ⟩ := hΦG
  have hS : Sval 𝕂 MM.T N.ρ N.ν / uProd m₁ m₂ m₃ ∈ specAlg f := by
    rw [div_eq_mul_inv]; exact mul_mem (sval_mem N hρ hν) hUi
  refine ⟨hS, fun c hc => ?_⟩
  -- a generic base point
  obtain ⟨x, hxO, hxc⟩ : ∃ x, ‖projE' x - G.v₀‖ < G.ρ ∧ MvPolynomial.eval x (cN * cC * cΦ) ≠ 0 := by
    have hO : IsOpen {x : Idx m₁ m₂ m₃ → ℂ | ‖projE' x - G.v₀‖ < G.ρ} :=
      isOpen_lt ((continuous_projE'.sub continuous_const).norm) continuous_const
    have hv₀ : G.v₀ ∈ {x : Idx m₁ m₂ m₃ → ℂ | ‖projE' x - G.v₀‖ < G.ρ} := by
      show ‖projE' G.v₀ - G.v₀‖ < G.ρ
      rw [projE'_of_mem hG.1, sub_self, norm_zero]; exact hG.2.2.1
    obtain ⟨x, hx1, hx2⟩ := (dense_eval_ne_zero (mul_ne_zero (mul_ne_zero hcN hcC) hcΦ)).inter_open_nonempty _ hO ⟨_, hv₀⟩
    exact ⟨x, hx1, hx2⟩
  rw [map_mul, map_mul] at hxc
  obtain ⟨δN, hδN, hPtN, ρf, hρd, hρ1, hpts⟩ := HN x (left_ne_zero_of_mul (left_ne_zero_of_mul hxc)) hxO
  obtain ⟨δC0, w, ⟨hδC0, hwd0, hwK0, hws0⟩, hPtC0⟩ := HC x (right_ne_zero_of_mul (left_ne_zero_of_mul hxc)) hxO
  obtain ⟨δΦ, hδΦ, hΦ⟩ := HΦ x (right_ne_zero_of_mul hxc) hxO
  set δC := min δC0 δΦ with hδCdef
  have hδC : 0 < δC := lt_min hδC0 hδΦ
  have hwd : ∀ l, DifferentiableOn ℂ (fun z => w z l) (Metric.ball 0 δC ×ˢ Metric.ball (projE' x) δC) :=
    fun l => (hwd0 l).mono (Set.prod_mono (Metric.ball_subset_ball (min_le_left _ _))
      (Metric.ball_subset_ball (min_le_left _ _)))
  have hwK : ∀ t v, (G.sub (projE' x) δC).Pt t v → ∀ l, w (t, v) l ∈ G.Kker MM.T t v :=
    fun t v h => hwK0 t v (sub_pt_mono (min_le_left _ _) h)
  have hws : ∀ v, ‖v - projE' x‖ < δC → ∀ l, lsums (w (0, v) l) = Pi.single l 1 :=
    fun v h => hws0 v (lt_of_lt_of_le h (min_le_left _ _))
  have hPtC : ∀ t v, (G.sub (projE' x) δC).Pt t v → G.Pt t v :=
    fun t v h => hPtC0 t v (sub_pt_mono (min_le_left _ _) h)
  have hΦδ : ∀ t v, (G.sub (projE' x) δC).Pt t v → Φ t v :=
    fun t v h => hΦ t v (sub_pt_mono (min_le_right _ _) h)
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
  have hcurve : ∀ s ∈ Set.Ioo (0 : ℝ) δ, G.Pt (s : ℂ) v ∧ kc s ∈ G.Kker MM.T s v := by
    intro s hs
    have hpC := sub_pt_mono (min_le_right δN δC) (hsubPt s hs)
    refine ⟨hPtC _ _ hpC, ?_⟩
    have hK := fun l => hwK _ _ hpC l
    show Matrix.mulVec (MM.T.Lt s (G.y s v)) (kc s) = 0
    simp only [kc, Matrix.mulVec_sum, Matrix.mulVec_smul]
    refine Finset.sum_eq_zero fun l _ => ?_
    rw [show Matrix.mulVec (MM.T.Lt s (G.y s v)) (w ((s : ℂ), v) l) = 0 from hK l, smul_zero]
  have hkc0 : v + kc 0 = x₀ := by simp [kc, x₀, W]
  obtain ⟨ε, ⟨hε0, hεδ⟩, H, hspan⟩ := HB v kc δ hδ hkc hcurve
    (fun s hs => hΦδ _ _ (sub_pt_mono (min_le_right δN δC) (hsubPt s hs))) (by rw [hkc0]; exact hx₀c₁)
  -- continuity facts at `0`
  have hv0box : ((0 : ℂ), v) ∈ box G := (mem_box_iff G _).2
    ⟨by simpa using hG.2.1, by
      -- `G.Pt` at a point of the sub-chart over `v`
      have hp := hPtN _ _ (sub_pt_mono (min_le_left δN δC) (hsubPt (δ / 2) ⟨half_pos hδ, half_lt_self hδ⟩))
      exact hp.2.2.2⟩
  have hkcw : ContinuousWithinAt kc (Set.Ioi 0) 0 :=
    (hkc 0 ⟨le_rfl, hδ⟩).mono_of_mem_nhdsWithin
      (Filter.mem_of_superset (Ioo_mem_nhdsGT hδ) Set.Ioo_subset_Ico_self)
  have hXw : ContinuousWithinAt (fun s : ℝ => shiftV MM.T s (G.y s v + kc s)) (Set.Ioi 0) 0 :=
    cwa_shiftV ((cwa_y hG hv0box).add hkcw)
  have hX0 : shiftV MM.T (0 : ℝ) (G.y (0 : ℝ) v + kc 0) = x₀ := by
    rw [← hkc0]; funext a; simp [shiftV, FocalChart.y]
  -- the curve spec
  have hlim : Tendsto (chartCurve MM.T G v kc) (𝓝[>] 0) (𝓝 fun o => Option.elim o 1 x₀) := by
    refine tendsto_pi_nhds.2 fun o => ?_
    cases o with
    | none =>
      show Tendsto (fun s : ℝ => Complex.exp s) (𝓝[>] 0) (𝓝 1)
      have h : Tendsto (fun s : ℝ => Complex.exp s) (𝓝 0) (𝓝 (Complex.exp ((0 : ℝ) : ℂ))) :=
        (Complex.continuous_exp.comp Complex.continuous_ofReal).tendsto 0
      rw [Complex.ofReal_zero, Complex.exp_zero] at h
      exact h.mono_left nhdsWithin_le_nhds
    | some a =>
      show Tendsto (fun s : ℝ => shiftV MM.T s (G.y s v + kc s) a) (𝓝[>] 0) (𝓝 (x₀ a))
      have h := hXw.tendsto
      rw [hX0] at h
      exact (continuous_apply a).continuousAt.tendsto.comp h
  refine ⟨v, kc, ε, H, hε0, hkc.mono (Set.Ico_subset_Ico_right hεδ),
    fun s hs => hcurve s ⟨hs.1, lt_of_lt_of_le hs.2 hεδ⟩,
    fun s hs => hΦδ _ _ (sub_pt_mono (min_le_right δN δC) (hsubPt s ⟨hs.1, lt_of_lt_of_le hs.2 hεδ⟩)),
    by rw [hkc0]; exact hx₀c, by rw [hkc0]; exact hlim,
    hspan, ?_⟩
  -- the value of `S/U` along the curve
  set Q : ℝ → ℂ := fun s => ρf s v * (∏ i, G.nu s v (kc s) i) *
    (∏ i, listSum i (shiftV MM.T s (G.y s v + kc s)))⁻¹
  have hval : ∀ s ∈ Set.Ioo 0 ε, H.hom s ⟨_, hS⟩ = Q s := by
    intro s hs
    have hsδ : s ∈ Set.Ioo (0 : ℝ) δ := ⟨hs.1, lt_of_lt_of_le hs.2 hεδ⟩
    have hpN := sub_pt_mono (min_le_left δN δC) (hsubPt s hsδ)
    obtain ⟨hρ0, hi, hii, -, hiv, -⟩ := hpts _ _ hpN
    set φ := H.hom s
    have hφ : ∀ o, φ ⟨gco o, gco_mem f o⟩ = chartCurve MM.T G v kc s o := H.coord s hs
    set Kc : Submodule ℂ (Idx m₁ m₂ m₃ → ℂ) := LinearMap.ker (MM.T.Lt s (G.y s v)).mulVecLin
    have hKc : ∀ h, h ∈ Kc ↔ h ∈ G.Kker MM.T s v := fun h => Iff.rfl
    have hS1 := sval_pv_eq N φ hφ hρ hν hzi b hb hbK Kc (shiftL MM.T s)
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
    have e1 : (⟨Sval 𝕂 MM.T N.ρ N.ν / uProd m₁ m₂ m₃, hS⟩ : specAlg f) =
        ⟨Sval 𝕂 MM.T N.ρ N.ν, sval_mem N hρ hν⟩ * ⟨(uProd m₁ m₂ m₃)⁻¹, hUi⟩ := by
      apply Subtype.ext; simp [div_eq_mul_inv]
    rw [e1, map_mul]
    have e2 : φ ⟨Sval 𝕂 MM.T N.ρ N.ν, sval_mem N hρ hν⟩ = ρf s v * ∏ i, G.nu s v (kc s) i := by
      have := hS1; simp only [nuL_apply, hnu] at this; exact this
    have e3 : φ ⟨(uProd m₁ m₂ m₃)⁻¹, hUi⟩ = (∏ i, listSum i (shiftV MM.T s (G.y s v + kc s)))⁻¹ := by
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
  have hP2 : ContinuousWithinAt (fun s : ℝ => ∏ i, listSum i (shiftV MM.T s (G.y s v + kc s))) (Set.Ioi 0) 0 :=
    tendsto_finsetProd _ fun i _ => (continuous_listSum i).continuousAt.comp_continuousWithinAt hXw
  have hP20 : ∏ i, listSum i (shiftV MM.T ((0 : ℝ) : ℂ) (G.y ((0 : ℝ) : ℂ) v + kc 0)) ≠ 0 := by
    rw [hX0]; exact hx₀U
  have hQw : ContinuousWithinAt Q (Set.Ioi 0) 0 := (hρw.mul hP1).mul (hP2.inv₀ hP20)
  have hQ0 : Q 0 = 1 := by
    show ρf ((0 : ℝ) : ℂ) v * (∏ i, G.nu ((0 : ℝ) : ℂ) v (kc 0) i) *
      (∏ i, listSum i (shiftV MM.T ((0 : ℝ) : ℂ) (G.y ((0 : ℝ) : ℂ) v + kc 0)))⁻¹ = 1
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


/-- `chartCurves_of_branchG_phi` without the clause `Φ` along the curve (the form used by `RootChart*`) -/
theorem chartCurves_of_branchG {Φ : ℂ → (Idx m₁ m₂ m₃ → ℂ) → Prop} (hHol : HolFDeriv) (hU : UnitaryRankBound) (hstrip : StripTheorem)
    (MM : MatchedMinimum m₁ m₂ m₃) (Rsp : SeparatedResponse m₁ m₂ m₃) (G : FocalChart m₁ m₂ m₃)
    (hG : IsFocalChart MM.T Rsp G)
    (hsep : ∀ t v v' (l : Fin 3), v ∈ (zeroSum : Submodule ℂ (Idx m₁ m₂ m₃ → ℂ)) →
      v' ∈ (zeroSum : Submodule ℂ (Idx m₁ m₂ m₃ → ℂ)) →
      (∀ a, listOf a = l → v a = v' a) → G.p t v l = G.p t v' l)
    {ED : EigenData MM.T} {s₀ : Fin ED.n} (N : DistNormal ED s₀) {k : ℕ} (f : Fin k → 𝕂)
    (hzi : (zF 𝕂 MM.T)⁻¹ ∈ specAlg f) (hρ : N.ρ ∈ specAlg f) (hν : ∀ i a, N.ν i a ∈ specAlg f)
    (hUi : (uProd m₁ m₂ m₃)⁻¹ ∈ specAlg f) {r : ℕ} (b : Fin r → Idx m₁ m₂ m₃ → 𝕂)
    (hb : ∀ j a, b j a ∈ specAlg f) (hbK : ∀ j, b j ∈ jointSpace 𝕂 MM.T (ED.lam s₀))
    (hΦG : OnGenSub G Φ) (hB : ChartCurveBranchG Φ MM.T G f b hb) :
    ∃ hS : Sval 𝕂 MM.T N.ρ N.ν / uProd m₁ m₂ m₃ ∈ specAlg f,
      ∀ c : MvPolynomial (Idx m₁ m₂ m₃) ℂ, c ≠ 0 → ∃ (v : Idx m₁ m₂ m₃ → ℂ) (kc : ℝ → Idx m₁ m₂ m₃ → ℂ) (ε : ℝ)
        (H : CurveHom f (chartCurve MM.T G v kc) ε), 0 < ε ∧ ContinuousOn kc (Set.Ico 0 ε) ∧
        (∀ s ∈ Set.Ioo 0 ε, G.Pt (s : ℂ) v ∧ kc s ∈ G.Kker MM.T s v) ∧
        MvPolynomial.eval (v + kc 0) c ≠ 0 ∧
        Tendsto (chartCurve MM.T G v kc) (𝓝[>] 0) (𝓝 fun o => Option.elim o 1 (v + kc 0)) ∧
        (∀ s ∈ Set.Ioo 0 ε, ∀ h ∈ G.Kker MM.T s v, shiftV MM.T s h ∈
          Submodule.span ℂ (Set.range fun j => fun a => H.hom s ⟨b j a, hb j a⟩)) ∧
        Tendsto (fun s => H.hom s ⟨_, hS⟩) (𝓝[>] 0) (𝓝 1) := by
  obtain ⟨hS, h⟩ := chartCurves_of_branchG_phi hHol hU hstrip MM Rsp G hG hsep N f hzi hρ hν hUi b hb hbK hΦG hB
  refine ⟨hS, fun c hc => ?_⟩
  obtain ⟨v, kc, ε, H, h1, h2, h3, -, h4, h5, h6, h7⟩ := h c hc
  exact ⟨v, kc, ε, H, h1, h2, h3, h4, h5, h6, h7⟩

/-- **`ChartAtOne N` from `ChartCurveBranchG`** (curves inside generic sub-charts) -/
theorem chartAtOne_of_branchG {Φ : ℂ → (Idx m₁ m₂ m₃ → ℂ) → Prop} (hHol : HolFDeriv) (hU : UnitaryRankBound) (hstrip : StripTheorem)
    (MM : MatchedMinimum m₁ m₂ m₃) (Rsp : SeparatedResponse m₁ m₂ m₃) (G : FocalChart m₁ m₂ m₃)
    (hG : IsFocalChart MM.T Rsp G)
    (hsep : ∀ t v v' (l : Fin 3), v ∈ (zeroSum : Submodule ℂ (Idx m₁ m₂ m₃ → ℂ)) →
      v' ∈ (zeroSum : Submodule ℂ (Idx m₁ m₂ m₃ → ℂ)) →
      (∀ a, listOf a = l → v a = v' a) → G.p t v l = G.p t v' l)
    {ED : EigenData MM.T} {s₀ : Fin ED.n} (N : DistNormal ED s₀) {k : ℕ} (f : Fin k → 𝕂)
    (hzi : (zF 𝕂 MM.T)⁻¹ ∈ specAlg f) (hρ : N.ρ ∈ specAlg f) (hν : ∀ i a, N.ν i a ∈ specAlg f)
    (hUi : (uProd m₁ m₂ m₃)⁻¹ ∈ specAlg f) {r : ℕ} (b : Fin r → Idx m₁ m₂ m₃ → 𝕂)
    (hb : ∀ j a, b j a ∈ specAlg f) (hbK : ∀ j, b j ∈ jointSpace 𝕂 MM.T (ED.lam s₀))
    (hΦG : OnGenSub G Φ) (hB : ChartCurveBranchG Φ MM.T G f b hb) : ChartAtOne N := by
  obtain ⟨hS, h⟩ := chartCurves_of_branchG hHol hU hstrip MM Rsp G hG hsep N f hzi hρ hν hUi b hb hbK hΦG hB
  refine ⟨k, f, hS, fun c hc => ?_⟩
  obtain ⟨v, kc, ε, H, hε, -, -, hx, hlim, -, hl⟩ := h c hc
  exact ⟨⟨ε, hε, _, H.hom, H.coord, H.cont, _, hlim⟩, hx, hl⟩

/-- **`ChartAtOne N` from `ChartCurveBranch`**, with `S3.HolFDeriv` discharged (`AlgBranch.holFDeriv`) -/
theorem chartAtOne_of_branch' (hU : UnitaryRankBound) (hstrip : StripTheorem)
    (MM : MatchedMinimum m₁ m₂ m₃) (Rsp : SeparatedResponse m₁ m₂ m₃) (G : FocalChart m₁ m₂ m₃)
    (hG : IsFocalChart MM.T Rsp G)
    (hsep : ∀ t v v' (l : Fin 3), v ∈ (zeroSum : Submodule ℂ (Idx m₁ m₂ m₃ → ℂ)) →
      v' ∈ (zeroSum : Submodule ℂ (Idx m₁ m₂ m₃ → ℂ)) →
      (∀ a, listOf a = l → v a = v' a) → G.p t v l = G.p t v' l)
    {ED : EigenData MM.T} {s₀ : Fin ED.n} (N : DistNormal ED s₀) {k : ℕ} (f : Fin k → 𝕂)
    (hzi : (zF 𝕂 MM.T)⁻¹ ∈ specAlg f) (hρ : N.ρ ∈ specAlg f) (hν : ∀ i a, N.ν i a ∈ specAlg f)
    (hUi : (uProd m₁ m₂ m₃)⁻¹ ∈ specAlg f) {r : ℕ} (b : Fin r → Idx m₁ m₂ m₃ → 𝕂)
    (hb : ∀ j a, b j a ∈ specAlg f) (hbK : ∀ j, b j ∈ jointSpace 𝕂 MM.T (ED.lam s₀))
    (hB : ChartCurveBranch MM.T G f b hb) : ChartAtOne N :=
  chartAtOne_of_branch AlgBranch.holFDeriv hU hstrip MM Rsp G hG hsep N f hzi hρ hν hUi b hb hbK hB

end S45

end Circle

namespace Circle

namespace S45

variable {m₁ m₂ m₃ : ℕ} {T : Trio m₁ m₂ m₃}

/-- the canonical finite family: `ρ`, `z⁻¹`, `U⁻¹`, the entries of `ν` and of `b` -/
def chartFam {ED : EigenData T} {s₀ : Fin ED.n} (N : DistNormal ED s₀) {r : ℕ}
    (b : Fin r → Idx m₁ m₂ m₃ → Kbar m₁ m₂ m₃) : List (Kbar m₁ m₂ m₃) :=
  [N.ρ, (zF (Kbar m₁ m₂ m₃) T)⁻¹, (uProd m₁ m₂ m₃)⁻¹] ++
    ((Finset.univ : Finset (Fin 3 × Idx m₁ m₂ m₃)).toList.map fun ia => N.ν ia.1 ia.2) ++
    ((Finset.univ : Finset (Fin r × Idx m₁ m₂ m₃)).toList.map fun ja => b ja.1 ja.2)

theorem mem_chartFam {L : List (Kbar m₁ m₂ m₃)} {x : Kbar m₁ m₂ m₃} (hx : x ∈ L) :
    x ∈ specAlg (fun i : Fin L.length => L.get i) := by
  obtain ⟨i, rfl⟩ := List.get_of_mem hx
  exact f_mem _ i

section FamMem

variable {ED : EigenData T} {s₀ : Fin ED.n} (N : DistNormal ED s₀) {r : ℕ}
    (b : Fin r → Idx m₁ m₂ m₃ → Kbar m₁ m₂ m₃)

theorem head_mem_chartFam {x : Kbar m₁ m₂ m₃}
    (hx : x ∈ [N.ρ, (zF (Kbar m₁ m₂ m₃) T)⁻¹, (uProd m₁ m₂ m₃)⁻¹]) : x ∈ chartFam N b :=
  List.mem_append_left _ (List.mem_append_left _ hx)

theorem nu_mem_chartFam (i : Fin 3) (a : Idx m₁ m₂ m₃) : N.ν i a ∈ chartFam N b :=
  List.mem_append_left _ (List.mem_append_right _
    (List.mem_map.2 ⟨(i, a), Finset.mem_toList.2 (Finset.mem_univ _), rfl⟩))

theorem b_mem_chartFam (j : Fin r) (a : Idx m₁ m₂ m₃) : b j a ∈ chartFam N b :=
  List.mem_append_right _ (List.mem_map.2 ⟨(j, a), Finset.mem_toList.2 (Finset.mem_univ _), rfl⟩)

end FamMem

/-- **`ChartAtOne N` from `ChartCurveBranch` for the canonical family** -/
theorem chartAtOne_of_branch_fam (hU : UnitaryRankBound) (hstrip : StripTheorem)
    (MM : MatchedMinimum m₁ m₂ m₃) (Rsp : SeparatedResponse m₁ m₂ m₃) (G : FocalChart m₁ m₂ m₃)
    (hG : IsFocalChart MM.T Rsp G)
    (hsep : ∀ t v v' (l : Fin 3), v ∈ (zeroSum : Submodule ℂ (Idx m₁ m₂ m₃ → ℂ)) →
      v' ∈ (zeroSum : Submodule ℂ (Idx m₁ m₂ m₃ → ℂ)) →
      (∀ a, listOf a = l → v a = v' a) → G.p t v l = G.p t v' l)
    {ED : EigenData MM.T} {s₀ : Fin ED.n} (N : DistNormal ED s₀) {r : ℕ}
    (b : Fin r → Idx m₁ m₂ m₃ → Kbar m₁ m₂ m₃) (hbK : ∀ j, b j ∈ jointSpace (Kbar m₁ m₂ m₃) MM.T (ED.lam s₀))
    (hB : ChartCurveBranch MM.T G (fun i : Fin (chartFam N b).length => (chartFam N b).get i) b
      (fun j a => mem_chartFam (b_mem_chartFam N b j a))) :
    ChartAtOne N :=
  chartAtOne_of_branch' hU hstrip MM Rsp G hG hsep N _ (mem_chartFam (head_mem_chartFam N b (by simp)))
    (mem_chartFam (head_mem_chartFam N b (by simp))) (fun i a => mem_chartFam (nu_mem_chartFam N b i a))
    (mem_chartFam (head_mem_chartFam N b (by simp))) b _ hbK hB

/-- **`DistOne` from `PuiseuxAtOne`, `ResidueBridge` and `ChartCurveBranch`** -/
theorem distOne_of_branch (hU : UnitaryRankBound) (hstrip : StripTheorem)
    (MM : MatchedMinimum m₁ m₂ m₃) (Rsp : SeparatedResponse m₁ m₂ m₃) (G : FocalChart m₁ m₂ m₃)
    (hG : IsFocalChart MM.T Rsp G)
    (hsep : ∀ t v v' (l : Fin 3), v ∈ (zeroSum : Submodule ℂ (Idx m₁ m₂ m₃ → ℂ)) →
      v' ∈ (zeroSum : Submodule ℂ (Idx m₁ m₂ m₃ → ℂ)) →
      (∀ a, listOf a = l → v a = v' a) → G.p t v l = G.p t v' l)
    {ED : EigenData MM.T} {s₀ : Fin ED.n} (N : DistNormal ED s₀)
    {Dx : Idx m₁ m₂ m₃ → Derivation ℂ (Kbar m₁ m₂ m₃) (Kbar m₁ m₂ m₃)} (hDx : PdExt Dx)
    (hP : PuiseuxAtOne m₁ m₂ m₃) (hR : ResidueBridge m₁ m₂ m₃) {r : ℕ}
    (b : Fin r → Idx m₁ m₂ m₃ → Kbar m₁ m₂ m₃) (hbK : ∀ j, b j ∈ jointSpace (Kbar m₁ m₂ m₃) MM.T (ED.lam s₀))
    (hB : ChartCurveBranch MM.T G (fun i : Fin (chartFam N b).length => (chartFam N b).get i) b
      (fun j a => mem_chartFam (b_mem_chartFam N b j a))) :
    Nonempty (DistOne N Dx) :=
  distOne_of_bridges N hDx hP hR (chartAtOne_of_branch_fam hU hstrip MM Rsp G hG hsep N b hbK hB)

end S45

end Circle
