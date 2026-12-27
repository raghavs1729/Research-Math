import P.S45.BQChartOpen
import P.S45.Pt3GraphR

/-!
# S45/CIChartOpen — `exists_chartOpenRSC`: `exists_chartOpenRS` on the corrected B3.16 at points

`exists_chartOpenRS` (`P/S45/Pt3GraphR.lean`) takes `G16.GraphChartAtRS`, which is unsatisfiable (the spectral graph's
statement finding, `P/S3/Graph16At.lean` l.8–16: the base point is `wOf vt`, not `projE' v`; the kernel clause holds
only under `cZ(polarPt q) ≠ 0`). Here the same conclusion (the chart on an open set, `tt` a function of `z`, a
holomorphic right inverse of `vv` at fixed `z`, zero-sum parameters: the inputs `htz`, `hinv`, `hzs` of the local chart's
`ptLog_of_chart`) from the corrected `S3.G16.GraphChartAtRSC` (which already carries `RightInvAtS`). Proof:
`exists_chartOpenC` (base point `wOf vt`, a generic `x` over it by `exists_generic_pair`, `U ⊆ {cZ ≠ 0}`) followed by
the right-inverse part of `exists_chartOpenRS` (same section `polarSec u₀`, `u₀` = list sums of the `v`-part of `vt`).
-/

open MvPolynomial Matrix Filter Topology

noncomputable section

namespace Circle

namespace S45

variable {m₁ m₂ m₃ : ℕ}

open G16

set_option maxHeartbeats 1600000 in
/-- **the chart on an open set from the corrected B3.16 at points, with `tt` a function of `z`, zero-sum
parameters and a holomorphic right inverse of `vv` at fixed `z`** -/
theorem exists_chartOpenRSC {T : Trio m₁ m₂ m₃} {Rsp : SeparatedResponse m₁ m₂ m₃} {G : FocalChart m₁ m₂ m₃}
    (hG : IsFocalChart T Rsp G) (hε : ∀ l : Fin 3, listSum l (eVec l : Idx m₁ m₂ m₃ → ℂ) = 1)
    {e : Fin 3 → Idx m₁ m₂ m₃} (he : ∀ i, listOf (e i) = i) {ED : EigenData T} {Δ : Set (Fin ED.n)}
    (hGC : S3.G16.GraphChartAtRSC T G ED Δ) {Φ : ℂ → (Idx m₁ m₂ m₃ → ℂ) → Prop}
    (hΦ : ∃ c : MvPolynomial (Idx m₁ m₂ m₃) ℂ, c ≠ 0 ∧ ∀ x, MvPolynomial.eval x c ≠ 0 →
      ‖projE' x - G.v₀‖ < G.ρ → ∃ δ > 0, ∀ t v, (G.sub (projE' x) δ).Pt t v → Φ t v) :
    ∃ C : ChartOpen T G e ED Δ Φ,
      (∀ p ∈ C.U, ∀ q ∈ C.U, p none = q none → C.tt p = C.tt q) ∧
      (∀ p ∈ C.U, ∃ ε > 0, ∃ P' : (Idx m₁ m₂ m₃ → ℂ) → (ZX m₁ m₂ m₃ → ℂ),
        DifferentiableOn ℂ P' (Metric.ball (C.vv p) ε) ∧ P' (C.vv p) = p ∧
        ∀ v' ∈ Metric.ball (C.vv p) ε, (∀ l, listSum l v' = 0) →
          P' v' ∈ C.U ∧ P' v' none = p none ∧ C.vv (P' v') = v') ∧
      (∀ p ∈ C.U, ∀ l, listSum l (C.vv p) = 0) := by
  classical
  obtain ⟨cΦ, hcΦ, HΦ⟩ := hΦ
  obtain ⟨cZ, hcZ, c, hc, HG⟩ := hGC
  have hv₀ : G.v₀ ∈ (zeroSum : Submodule ℂ (Idx m₁ m₂ m₃ → ℂ)) := hG.1
  -- a generic `vt`
  set O : Set (Idx m₁ m₂ m₃ ⊕ Fin 3 → ℂ) := {vt | ‖S3.G16.wOf vt - G.v₀‖ < G.ρ} with hO
  have hOo : IsOpen O := isOpen_lt ((continuous_wOf.sub continuous_const).norm) continuous_const
  have hOne : O.Nonempty := by
    refine ⟨Sum.elim G.v₀ 0, ?_⟩
    show ‖S3.G16.wOf (Sum.elim G.v₀ 0) - G.v₀‖ < G.ρ
    rw [wOf_elim_of_mem hv₀, sub_self, norm_zero]
    exact hG.2.2.1
  obtain ⟨vt, hvtO, κ, hvt1, hvt2⟩ := exists_generic_pair c hc cΦ hcΦ O hOo hOne
  set x₀ : Idx m₁ m₂ m₃ → ℂ := fun a => S3.G16.wOf vt a + κ (listOf a) with hx₀
  set v₁ := S3.G16.wOf vt with hv₁
  have hpx : projE' x₀ = v₁ := projE'_wOf_add vt κ
  have hv₁ρ : ‖v₁ - G.v₀‖ < G.ρ := hvtO
  obtain ⟨δ, hδ, HΦ'⟩ := HΦ x₀ hvt2 (by rw [hpx]; exact hv₁ρ)
  rw [hpx] at HΦ'
  obtain ⟨N, hN, vc, wc, hvc, hwc, hvc0, -, hRI, HN⟩ := HG vt hvt1 hv₁ρ
  set q₀ := baseQ vt with hq₀
  -- continuity at the base point
  have hvcc : ContinuousAt vc q₀ := (hvc.differentiableAt hN).continuousAt
  have hsc : ContinuousAt (fun q : SV m₁ m₂ m₃ → ℂ => q none) q₀ := (continuous_apply none).continuousAt
  have hq₀n : q₀ none = 0 := rfl
  have hlog0 : Complex.log (1 + q₀ none) = 0 := by rw [hq₀n, add_zero, Complex.log_one]
  have hlogc : ContinuousAt (fun q : SV m₁ m₂ m₃ → ℂ => Complex.log (1 + q none)) q₀ := by
    have h1 : ContinuousAt Complex.log ((fun q : SV m₁ m₂ m₃ → ℂ => 1 + q none) q₀) := by
      show ContinuousAt Complex.log (1 + q₀ none)
      rw [hq₀n, add_zero]
      exact continuousAt_clog Complex.one_mem_slitPlane
    have h2 : ContinuousAt (fun q : SV m₁ m₂ m₃ → ℂ => 1 + q none) q₀ := continuousAt_const.add hsc
    exact ContinuousAt.comp (g := Complex.log) (f := fun q : SV m₁ m₂ m₃ → ℂ => 1 + q none) (x := q₀) h1 h2
  set pr : (SV m₁ m₂ m₃ → ℂ) → ℂ × (Idx m₁ m₂ m₃ → ℂ) := fun q => (Complex.log (1 + q none), vc q) with hpr
  have hpair : ContinuousAt pr q₀ := hlogc.prodMk hvcc
  have hpr0 : pr q₀ = (0, v₁) := by
    rw [hpr]; show (Complex.log (1 + q₀ none), vc q₀) = _; rw [hlog0]; exact congrArg _ hvc0
  have hbox : pr q₀ ∈ S3.box G := by
    rw [hpr0]
    exact ⟨Metric.mem_ball_self hG.2.1, by rw [Metric.mem_ball, dist_eq_norm]; exact hv₁ρ⟩
  have hcn : ∀ i, ContinuousAt
      (fun q : SV m₁ m₂ m₃ → ℂ => cnorm G T (Complex.log (1 + q none)) (vc q) e i) q₀ := fun i => by
    have h1 : ContinuousAt (fun z : ℂ × (Idx m₁ m₂ m₃ → ℂ) => cnorm G T z.1 z.2 e i) (pr q₀) :=
      continuousAt_cnorm hG e i hbox
    exact ContinuousAt.comp (g := fun z : ℂ × (Idx m₁ m₂ m₃ → ℂ) => cnorm G T z.1 z.2 e i) (f := pr) (x := q₀)
      h1 hpair
  have hcn0 : ∀ i, cnorm G T (Complex.log (1 + q₀ none)) (vc q₀) e i ≠ 0 := fun i => by
    rw [hlog0, cnorm_zero G T _ he]; exact one_ne_zero
  have hev : ∀ᶠ q in 𝓝 q₀, q ∈ N ∧ ‖q none‖ < 1 ∧ ‖Complex.log (1 + q none)‖ < δ ∧ ‖vc q - v₁‖ < δ ∧
      ∀ i, cnorm G T (Complex.log (1 + q none)) (vc q) e i ≠ 0 := by
    have e1 : ∀ᶠ q in 𝓝 q₀, q ∈ N := hN
    have e2 : ∀ᶠ q in 𝓝 q₀, ‖q none‖ < 1 :=
      hsc.norm.eventually_lt continuousAt_const (by rw [hq₀n, norm_zero]; exact one_pos)
    have e3 : ∀ᶠ q in 𝓝 q₀, ‖Complex.log (1 + q none)‖ < δ :=
      hlogc.norm.eventually_lt continuousAt_const (by rw [hlog0, norm_zero]; exact hδ)
    have e4 : ∀ᶠ q in 𝓝 q₀, ‖vc q - v₁‖ < δ := by
      have hsub : ContinuousAt (fun q => vc q - v₁) q₀ := hvcc.sub continuousAt_const
      exact hsub.norm.eventually_lt continuousAt_const
        (by show ‖vc q₀ - v₁‖ < δ; rw [show vc q₀ = v₁ from hvc0, sub_self, norm_zero]; exact hδ)
    have e5 : ∀ᶠ q in 𝓝 q₀, ∀ i, cnorm G T (Complex.log (1 + q none)) (vc q) e i ≠ 0 :=
      eventually_all.2 fun i => (hcn i).eventually_ne (hcn0 i)
    filter_upwards [e1, e2, e3, e4, e5] with q h1 h2 h3 h4 h5 using ⟨h1, h2, h3, h4, h5⟩
  obtain ⟨O', hO'sub, hO'o, hq₀O'⟩ := eventually_nhds_iff.1 hev
  -- the section and the open set
  set u₀ : Fin 3 → ℂ := fun l => listSum l (fun a => vt (Sum.inl a)) with hu₀
  set sec := polarSec (m₁ := m₁) (m₂ := m₂) (m₃ := m₃) u₀ with hsec
  set U₀ : Set (ZX m₁ m₂ m₃ → ℂ) := {p | p none ≠ 1 ∧ sec p ∈ O'} with hU₀
  have hU₀o : IsOpen U₀ := by
    rw [isOpen_iff_mem_nhds]
    rintro p ⟨hp1, hpO⟩
    have h1 : ∀ᶠ p' in 𝓝 p, p' none ≠ 1 := (continuous_apply none).continuousAt.eventually_ne hp1
    have h2 : ∀ᶠ p' in 𝓝 p, sec p' ∈ O' :=
      (differentiableAt_polarSec u₀ hp1).continuousAt.eventually (hO'o.mem_nhds hpO)
    exact (h1.and h2).mono fun p' h => h
  have hU₀ne : U₀.Nonempty := by
    set γ : ℂ → (SV m₁ m₂ m₃ → ℂ) := fun s o => Option.elim o s vt with hγ
    have hγ0 : γ 0 = q₀ := rfl
    have hγc : Continuous γ := by
      refine continuous_pi fun o => ?_
      rcases o with _ | o
      · exact continuous_id
      · exact continuous_const
    have hpre : IsOpen (γ ⁻¹' O') := hO'o.preimage hγc
    have h0pre : (0 : ℂ) ∈ γ ⁻¹' O' := by show γ 0 ∈ O'; rw [hγ0]; exact hq₀O'
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 hpre 0 h0pre
    obtain ⟨s, hsO, hs0⟩ : ∃ s : ℂ, γ s ∈ O' ∧ s ≠ 0 := by
      refine ⟨((r / 2 : ℝ) : ℂ), hball ?_, ?_⟩
      · rw [Metric.mem_ball, dist_zero_right, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (half_pos hr)]
        exact half_lt_self hr
      · exact_mod_cast (half_pos hr).ne'
    have hback : sec (polarPt (γ s)) = γ s := polarSec_polarPt hε u₀ hs0 fun l => rfl
    refine ⟨polarPt (γ s), ?_, ?_⟩
    · rw [polarPt_none]; show (1 : ℂ) + s ≠ 1; simpa using hs0
    · show sec (polarPt (γ s)) ∈ O'
      rw [hback]; exact hsO
  set U : Set (ZX m₁ m₂ m₃ → ℂ) := U₀ ∩ {p | MvPolynomial.eval p cZ ≠ 0} with hU
  have hUo : IsOpen U := hU₀o.inter ((MvPolynomial.continuous_eval cZ).isOpen_preimage _ isOpen_ne)
  have hUne : U.Nonempty := by
    by_contra hcon
    refine hcZ (AlgBranch.eq_zero_of_open hU₀o hU₀ne fun p hp => ?_)
    by_contra hpz
    exact hcon ⟨p, hp, hpz⟩
  have hone : ∀ p ∈ U, 1 + sec p none = p none := fun p _ => by
    show (1 : ℂ) + (p none - 1) = p none; ring
  have hfacts : ∀ p ∈ U, sec p ∈ O' ∧ sec p none ≠ 0 ∧ polarPt (sec p) = p ∧ MvPolynomial.eval p cZ ≠ 0 :=
    fun p hp => ⟨hp.1.2, sub_ne_zero.2 hp.1.1, polarPt_sec hε u₀ hp.1.1, hp.2⟩
  refine ⟨{ U := U, isOpen := hUo, nonempty := hUne
            tt := fun p => Complex.log (p none), vv := fun p => vc (sec p), ww := fun p => wc (sec p)
            dtt := ?_, dvv := ?_, dww := ?_, hΦ := ?_, hPt := ?_, hz := ?_, hx := ?_, hwK := ?_, hν := ?_
            hc := ?_, hker := ?_, hval := ?_ }, ?_, ?_, ?_⟩
  · intro p hp
    obtain ⟨hO1, -, -, -⟩ := hfacts p hp
    have hlt := (hO'sub _ hO1).2.1
    have hsl : p none ∈ Complex.slitPlane := by
      rw [← hone p hp]
      left
      have h1 : -(sec p none).re ≤ ‖sec p none‖ := by
        have := Complex.abs_re_le_norm (sec p none)
        exact (neg_le_abs _).trans this
      simp only [Complex.add_re, Complex.one_re]
      linarith
    exact ((Complex.differentiableAt_log hsl).comp p (differentiableAt_apply none p)).differentiableWithinAt
  · intro p hp
    obtain ⟨hO1, -, -, -⟩ := hfacts p hp
    have h1 : DifferentiableAt ℂ vc (sec p) := hvc.differentiableAt (mem_of_superset (hO'o.mem_nhds hO1)
      fun q hq => (hO'sub q hq).1)
    exact (h1.comp p (differentiableAt_polarSec u₀ hp.1.1)).differentiableWithinAt
  · intro p hp
    obtain ⟨hO1, -, -, -⟩ := hfacts p hp
    have h1 : DifferentiableAt ℂ wc (sec p) := hwc.differentiableAt (mem_of_superset (hO'o.mem_nhds hO1)
      fun q hq => (hO'sub q hq).1)
    exact (h1.comp p (differentiableAt_polarSec u₀ hp.1.1)).differentiableWithinAt
  · intro p hp
    obtain ⟨hO1, hs, -, -⟩ := hfacts p hp
    obtain ⟨hNq, -, hlt, hvlt, -⟩ := hO'sub _ hO1
    obtain ⟨hPt, -⟩ := HN _ hNq hs
    rw [hone p hp] at hPt hlt
    exact HΦ' _ _ ⟨hPt.1, hlt, hPt.2.2.1, hvlt⟩
  · intro p hp
    obtain ⟨hO1, hs, -, -⟩ := hfacts p hp
    obtain ⟨hPt, -⟩ := HN _ (hO'sub _ hO1).1 hs
    rw [hone p hp] at hPt
    exact hPt
  · intro p hp
    obtain ⟨hO1, hs, -, -⟩ := hfacts p hp
    have hlt := (hO'sub _ hO1).2.1
    have hp0 : p none ≠ 0 := by
      rw [← hone p hp]
      intro h0
      have : sec p none = -1 := by linear_combination h0
      rw [this, norm_neg, norm_one] at hlt
      exact lt_irrefl _ hlt
    exact (Complex.exp_log hp0).symm
  · intro p hp
    obtain ⟨hO1, hs, hpp, -⟩ := hfacts p hp
    obtain ⟨-, -, hx, -⟩ := HN _ (hO'sub _ hO1).1 hs
    rw [hone p hp] at hx
    funext a
    have := hx a
    rw [show S3.G16.polarPt (sec p) = polarPt (sec p) from rfl, hpp] at this
    rw [this]
    rfl
  · intro p hp
    obtain ⟨hO1, hs, -, -⟩ := hfacts p hp
    obtain ⟨-, hw, -⟩ := HN _ (hO'sub _ hO1).1 hs
    rw [hone p hp] at hw
    exact hw
  · intro p hp
    obtain ⟨hO1, hs, -, -⟩ := hfacts p hp
    obtain ⟨-, -, -, hν, -⟩ := HN _ (hO'sub _ hO1).1 hs
    rw [hone p hp] at hν
    exact hν
  · intro p hp
    obtain ⟨hO1, hs, -, -⟩ := hfacts p hp
    have := (hO'sub _ hO1).2.2.2.2
    rw [hone p hp] at this
    exact this
  · intro p hp
    obtain ⟨hO1, hs, hpp, hcz⟩ := hfacts p hp
    obtain ⟨-, -, -, -, hk⟩ := HN _ (hO'sub _ hO1).1 hs
    rw [hone p hp] at hk
    rw [show S3.G16.polarPt (sec p) = polarPt (sec p) from rfl, hpp] at hk
    exact (hk hcz).1
  · intro p hp Lam hLam
    obtain ⟨hO1, hs, hpp, hcz⟩ := hfacts p hp
    obtain ⟨-, -, -, -, hk⟩ := HN _ (hO'sub _ hO1).1 hs
    rw [hone p hp] at hk
    rw [show S3.G16.polarPt (sec p) = polarPt (sec p) from rfl, hpp] at hk
    exact (hk hcz).2 Lam hLam

  · intro p _ q _ h
    show Complex.log (p none) = Complex.log (q none)
    rw [h]
  · intro p hp
    obtain ⟨hO1, hs, hpp, hcz⟩ := hfacts p hp
    obtain ⟨ε, hε0, q', hq'd, hq'q, hq'⟩ := hRI (sec p) (hO'sub _ hO1).1 hs
    have hq'c : ContinuousAt q' (vc (sec p)) :=
      ((hq'd _ (Metric.mem_ball_self hε0)).differentiableAt (Metric.ball_mem_nhds _ hε0)).continuousAt
    have hppc : Continuous (polarPt (m₁ := m₁) (m₂ := m₂) (m₃ := m₃)) := differentiable_polarPt.continuous
    set W : Set (SV m₁ m₂ m₃ → ℂ) := O' ∩ {q | MvPolynomial.eval (polarPt q) cZ ≠ 0} with hW
    have hWo : IsOpen W :=
      hO'o.inter ((((MvPolynomial.continuous_eval cZ).comp hppc)).isOpen_preimage _ isOpen_ne)
    have hqW : q' (vc (sec p)) ∈ W := by
      rw [hq'q]
      refine ⟨hO1, ?_⟩
      show MvPolynomial.eval (polarPt (sec p)) cZ ≠ 0
      rw [hpp]; exact hcz
    obtain ⟨ε', hε'0, hball⟩ := Metric.mem_nhds_iff.1 (hq'c.preimage_mem_nhds (hWo.mem_nhds hqW))
    have hsub1 : Metric.ball (vc (sec p)) (min ε ε') ⊆ Metric.ball (vc (sec p)) ε :=
      Metric.ball_subset_ball (min_le_left _ _)
    have hsub2 : Metric.ball (vc (sec p)) (min ε ε') ⊆ Metric.ball (vc (sec p)) ε' :=
      Metric.ball_subset_ball (min_le_right _ _)
    refine ⟨min ε ε', lt_min hε0 hε'0, fun v => polarPt (q' v), ?_, ?_, ?_⟩
    · exact (differentiable_polarPt.comp_differentiableOn hq'd).mono hsub1
    · show polarPt (q' (vc (sec p))) = p
      rw [hq'q, hpp]
    · intro v' hv' hz
      obtain ⟨-, hnone, hvc', hsum⟩ := hq' v' (hsub1 hv') hz
      have hW' : q' v' ∈ W := hball (hsub2 hv')
      have hs' : q' v' none ≠ 0 := by rw [hnone]; exact hs
      have hback : sec (polarPt (q' v')) = q' v' := by
        refine polarSec_polarPt hε u₀ hs' fun l => ?_
        have h1 := hsum l
        rw [listSum_def, listSum_def] at h1
        rw [h1]
        exact polarSec_sum hε u₀ p l
      refine ⟨⟨⟨?_, ?_⟩, hW'.2⟩, ?_, ?_⟩
      · show polarPt (q' v') none ≠ 1
        rw [polarPt_none]
        intro h
        exact hs' (by linear_combination h)
      · show sec (polarPt (q' v')) ∈ O'
        rw [hback]; exact hW'.1
      · show polarPt (q' v') none = p none
        rw [polarPt_none, hnone]
        exact hone p hp
      · show vc (sec (polarPt (q' v'))) = v'
        rw [hback]; exact hvc'
  · intro p hp l
    obtain ⟨hO1, hs, -, -⟩ := hfacts p hp
    obtain ⟨hPt, -⟩ := HN _ (hO'sub _ hO1).1 hs
    exact LinearMap.mem_ker.1 ((Submodule.mem_iInf _).1 hPt.2.2.1 l)

end S45

end Circle
