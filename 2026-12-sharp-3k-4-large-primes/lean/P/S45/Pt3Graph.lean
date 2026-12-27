import P.S45.Pt2Graph

/-!
# S45/Pt3Graph — the chart on an open set, inside a prescribed neighbourhood of a point of the base slice

`exists_chartOpen_nhd`: the statement of `exists_chartOpen` with, in addition, the chart points `(tt p, vv p)`
inside a prescribed open set `𝒩` containing a point `(0, v')` with `v'` in the zero-sum space and in the ball of
the chart. The proof is that of `exists_chartOpen`: the generic parameter is taken in a smaller open set, and the
neighbourhood of the base point is cut by one more open condition.
-/

open MvPolynomial Matrix Filter Topology

noncomputable section

namespace Circle

namespace S45

variable {m₁ m₂ m₃ : ℕ}

open G16

set_option maxHeartbeats 1600000 in
/-- `exists_chartOpen` with the chart points `(tt p, vv p)` inside a prescribed open set `𝒩` that contains a
point `(0, v')` of the base slice -/
theorem exists_chartOpen_nhd {T : Trio m₁ m₂ m₃} {Rsp : SeparatedResponse m₁ m₂ m₃} {G : FocalChart m₁ m₂ m₃}
    (hG : IsFocalChart T Rsp G) (hε : ∀ l : Fin 3, listSum l (eVec l : Idx m₁ m₂ m₃ → ℂ) = 1)
    {e : Fin 3 → Idx m₁ m₂ m₃} (he : ∀ i, listOf (e i) = i) {ED : EigenData T} {Δ : Set (Fin ED.n)}
    (hGC : GraphChartAt T G ED Δ) {Φ : ℂ → (Idx m₁ m₂ m₃ → ℂ) → Prop}
    (hΦ : ∃ c : MvPolynomial (Idx m₁ m₂ m₃) ℂ, c ≠ 0 ∧ ∀ x, MvPolynomial.eval x c ≠ 0 →
      ‖projE' x - G.v₀‖ < G.ρ → ∃ δ > 0, ∀ t v, (G.sub (projE' x) δ).Pt t v → Φ t v)
    (𝒩 : Set (ℂ × (Idx m₁ m₂ m₃ → ℂ))) (h𝒩 : IsOpen 𝒩) (v' : Idx m₁ m₂ m₃ → ℂ)
    (hv'z : v' ∈ (zeroSum : Submodule ℂ (Idx m₁ m₂ m₃ → ℂ))) (hv'ρ : ‖v' - G.v₀‖ < G.ρ) (hv'𝒩 : ((0 : ℂ), v') ∈ 𝒩) :
    ∃ C : ChartOpen T G e ED Δ Φ, ∀ p ∈ C.U, (C.tt p, C.vv p) ∈ 𝒩 := by
  classical
  obtain ⟨cΦ, hcΦ, HΦ⟩ := hΦ
  obtain ⟨cZ, hcZ, c, hc, HG⟩ := hGC
  have hv₀ : G.v₀ ∈ (zeroSum : Submodule ℂ (Idx m₁ m₂ m₃ → ℂ)) := hG.1
  -- a generic `vt`
  set O : Set (Idx m₁ m₂ m₃ ⊕ Fin 3 → ℂ) := {vt | ‖projE' (fun a => vt (Sum.inl a)) - G.v₀‖ < G.ρ ∧
      ((0 : ℂ), projE' (fun a => vt (Sum.inl a))) ∈ 𝒩} with hO
  have hOo : IsOpen O :=
    (isOpen_lt ((continuous_projE'_inl.sub continuous_const).norm) continuous_const).inter
      (h𝒩.preimage (Continuous.prodMk continuous_const continuous_projE'_inl))
  have hOne : O.Nonempty := by
    refine ⟨Sum.elim v' 0, ?_⟩
    show ‖projE' (fun a => Sum.elim v' (0 : Fin 3 → ℂ) (Sum.inl a)) - G.v₀‖ < G.ρ ∧
      ((0 : ℂ), projE' (fun a => Sum.elim v' (0 : Fin 3 → ℂ) (Sum.inl a))) ∈ 𝒩
    simp only [Sum.elim_inl]
    rw [S3.projE'_of_mem hv'z]
    exact ⟨hv'ρ, hv'𝒩⟩
  have hprod : c * rename Sum.inl cΦ ≠ 0 :=
    mul_ne_zero hc fun h => hcΦ (rename_injective _ Sum.inl_injective (by rw [h, map_zero]))
  obtain ⟨vt, hvtO, hvt⟩ : ∃ vt ∈ O, MvPolynomial.eval vt (c * rename Sum.inl cΦ) ≠ 0 := by
    by_contra hcon
    push Not at hcon
    exact hprod (AlgBranch.eq_zero_of_open hOo hOne hcon)
  rw [map_mul, eval_rename] at hvt
  have hvt1 : MvPolynomial.eval vt c ≠ 0 := left_ne_zero_of_mul hvt
  have hvt2 : MvPolynomial.eval (fun a => vt (Sum.inl a)) cΦ ≠ 0 := right_ne_zero_of_mul hvt
  set x₀ : Idx m₁ m₂ m₃ → ℂ := fun a => vt (Sum.inl a) with hx₀
  set v₁ := projE' x₀ with hv₁
  have hv₁ρ : ‖v₁ - G.v₀‖ < G.ρ := hvtO.1
  have hv₁𝒩 : ((0 : ℂ), v₁) ∈ 𝒩 := hvtO.2
  obtain ⟨δ, hδ, HΦ'⟩ := HΦ x₀ hvt2 hv₁ρ
  obtain ⟨N, hN, vc, wc, hvc, hwc, hvc0, -, HN⟩ := HG vt hvt1 hv₁ρ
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
  have hpr0 : pr q₀ = (0, v₁) := by rw [hpr]; show (Complex.log (1 + q₀ none), vc q₀) = _; rw [hlog0, hvc0]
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
      (∀ i, cnorm G T (Complex.log (1 + q none)) (vc q) e i ≠ 0) ∧ pr q ∈ 𝒩 := by
    have e6 : ∀ᶠ q in 𝓝 q₀, pr q ∈ 𝒩 := hpair (h𝒩.mem_nhds (by rw [hpr0]; exact hv₁𝒩))
    have e1 : ∀ᶠ q in 𝓝 q₀, q ∈ N := hN
    have e2 : ∀ᶠ q in 𝓝 q₀, ‖q none‖ < 1 :=
      hsc.norm.eventually_lt continuousAt_const (by rw [hq₀n, norm_zero]; exact one_pos)
    have e3 : ∀ᶠ q in 𝓝 q₀, ‖Complex.log (1 + q none)‖ < δ :=
      hlogc.norm.eventually_lt continuousAt_const (by rw [hlog0, norm_zero]; exact hδ)
    have e4 : ∀ᶠ q in 𝓝 q₀, ‖vc q - v₁‖ < δ := by
      have hsub : ContinuousAt (fun q => vc q - v₁) q₀ := hvcc.sub continuousAt_const
      exact hsub.norm.eventually_lt continuousAt_const
        (by show ‖vc q₀ - v₁‖ < δ; rw [hvc0, sub_self, norm_zero]; exact hδ)
    have e5 : ∀ᶠ q in 𝓝 q₀, ∀ i, cnorm G T (Complex.log (1 + q none)) (vc q) e i ≠ 0 :=
      eventually_all.2 fun i => (hcn i).eventually_ne (hcn0 i)
    filter_upwards [e1, e2, e3, e4, e5, e6] with q h1 h2 h3 h4 h5 h6 using ⟨h1, h2, h3, h4, h5, h6⟩
  obtain ⟨O', hO'sub, hO'o, hq₀O'⟩ := eventually_nhds_iff.1 hev
  -- the section and the open set
  set u₀ : Fin 3 → ℂ := fun l => listSum l x₀ with hu₀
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
    -- the points `q = (s, x₀, t₀)` with small `s ≠ 0`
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
  -- the facts at the points of `U`
  have hone : ∀ p ∈ U, 1 + sec p none = p none := fun p _ => by
    show (1 : ℂ) + (p none - 1) = p none; ring
  have hfacts : ∀ p ∈ U, sec p ∈ O' ∧ sec p none ≠ 0 ∧ polarPt (sec p) = p ∧ MvPolynomial.eval p cZ ≠ 0 :=
    fun p hp => ⟨hp.1.2, sub_ne_zero.2 hp.1.1, polarPt_sec hε u₀ hp.1.1, hp.2⟩
  refine ⟨{ U := U, isOpen := hUo, nonempty := hUne
            tt := fun p => Complex.log (p none), vv := fun p => vc (sec p), ww := fun p => wc (sec p)
            dtt := ?_, dvv := ?_, dww := ?_, hΦ := ?_, hPt := ?_, hz := ?_, hx := ?_, hwK := ?_, hν := ?_
            hc := ?_, hker := ?_, hval := ?_ }, ?_⟩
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
    rw [← hx a, hpp]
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
    have := (hO'sub _ hO1).2.2.2.2.1
    rw [hone p hp] at this
    exact this
  · intro p hp
    obtain ⟨hO1, hs, -, -⟩ := hfacts p hp
    obtain ⟨-, -, -, -, hk, -⟩ := HN _ (hO'sub _ hO1).1 hs
    rw [hone p hp] at hk
    exact hk
  · intro p hp Lam hLam
    obtain ⟨hO1, hs, hpp, hcz⟩ := hfacts p hp
    obtain ⟨-, -, -, -, -, hv⟩ := HN _ (hO'sub _ hO1).1 hs
    rw [hone p hp, hpp] at hv
    exact hv hcz Lam hLam
  · intro p hp
    obtain ⟨hO1, -, -, -⟩ := hfacts p hp
    have h6 : pr (sec p) ∈ 𝒩 := (hO'sub _ hO1).2.2.2.2.2
    have h7 : pr (sec p) = (Complex.log (1 + sec p none), vc (sec p)) := rfl
    rw [h7, hone p hp] at h6
    exact h6

end S45

end Circle
