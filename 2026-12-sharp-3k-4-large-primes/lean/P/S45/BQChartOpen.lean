import P.S45.Pt2Graph
import P.S3.Graph16At

/-!
# S45/BQChartOpen — the chart on an open set from the CORRECTED B3.16 at points (`GraphChartAtRSC`)

`exists_chartOpen` (`P/S45/Pt2Graph.lean`) takes `G16.GraphChartAt`, whose clause
`vc (baseQ vt) = projE' (v-part of vt)` is false (the statement finding, `P/S3/Graph16At.lean` l.8–16: by
continuity `vc (baseQ vt) = wOf vt`). Here the same conclusion `Nonempty (ChartOpen T G e ED Δ Φ)` from the spectral graph's
corrected `S3.G16.GraphChartAtRSC` (base point `wOf vt`, kernel clause under `cZ(polarPt q) ≠ 0`; proved by the spectral graph from
`UnitaryRankBound` and `CentralInput`). The open set `U` of `ChartOpen` already lies in `{cZ ≠ 0}`, so the conditional
kernel clause suffices. Proof: the local chart's, with the base point `v₁ = wOf vt` and a generic `x` with `projE' x = v₁`
(`x = wOf vt + (list-constant)`, `exists_generic_pair`).
-/

open MvPolynomial Matrix Filter Topology

noncomputable section

namespace Circle

namespace S45

variable {m₁ m₂ m₃ : ℕ}

open G16

theorem wOf_elim_of_mem {v : Idx m₁ m₂ m₃ → ℂ} (hv : v ∈ (zeroSum : Submodule ℂ (Idx m₁ m₂ m₃ → ℂ)))
    (t : Fin 3 → ℂ) : S3.G16.wOf (Sum.elim v t) = v := by
  funext a
  have hl : listSum (listOf a) v = 0 := by
    simp only [zeroSum, Submodule.mem_iInf, LinearMap.mem_ker] at hv
    exact hv _
  show MvPolynomial.eval (Sum.elim v t) (S3.PI.piV a) = v a
  have : (∑ b ∈ Finset.univ.filter (fun b : Idx m₁ m₂ m₃ => listOf b = listOf a), v b) = 0 := hl
  rw [S3.PI.piV, S3.PV.red0_polarSubE]
  simp only [map_sub, map_mul, MvPolynomial.eval_X, MvPolynomial.eval_C, map_sum, Sum.elim_inl, this,
    zero_mul, sub_zero]

theorem continuous_wOf : Continuous (S3.G16.wOf (m₁ := m₁) (m₂ := m₂) (m₃ := m₃)) :=
  continuous_pi fun a => MvPolynomial.continuous_eval _

/-- `projE'` of `wOf vt` plus a list-constant vector is `wOf vt` -/
theorem projE'_wOf_add (vt : Idx m₁ m₂ m₃ ⊕ Fin 3 → ℂ) (κ : Fin 3 → ℂ) :
    projE' (fun a => S3.G16.wOf vt a + κ (listOf a)) = S3.G16.wOf vt := by
  funext v
  have hl : ∑ w ∈ Finset.univ.filter (fun w : Idx m₁ m₂ m₃ => listOf w = listOf v), S3.G16.wOf vt w = 0 :=
    S3.G16.listSum_wOf vt (listOf v)
  have hκ : ∑ w ∈ Finset.univ.filter (fun w : Idx m₁ m₂ m₃ => listOf w = listOf v), κ (listOf w) =
      (Finset.univ.filter (fun w : Idx m₁ m₂ m₃ => listOf w = listOf v)).card * κ (listOf v) := by
    rw [Finset.sum_congr rfl fun w hw => by rw [(Finset.mem_filter.1 hw).2], Finset.sum_const, nsmul_eq_mul]
  have hc : ((Finset.univ.filter (fun w : Idx m₁ m₂ m₃ => listOf w = listOf v)).card : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.2 (Finset.card_ne_zero.2 ⟨v, by simp⟩)
  simp only [projE', Finset.sum_add_distrib, hl, hκ, zero_add]
  field_simp
  ring

theorem eq_add_projE' (y : Idx m₁ m₂ m₃ → ℂ) (a : Idx m₁ m₂ m₃) :
    y a = projE' y a + (∑ w ∈ Finset.univ.filter (fun w : Idx m₁ m₂ m₃ => listOf w = listOf a), y w) /
      ((Finset.univ.filter (fun w : Idx m₁ m₂ m₃ => listOf w = listOf a)).card : ℂ) := by
  simp [projE']

/-- **a generic `vt` and a generic `x` over `wOf vt`** -/
theorem exists_generic_pair (c : MvPolynomial (Idx m₁ m₂ m₃ ⊕ Fin 3) ℂ) (hc : c ≠ 0)
    (cΦ : MvPolynomial (Idx m₁ m₂ m₃) ℂ) (hcΦ : cΦ ≠ 0) (O : Set (Idx m₁ m₂ m₃ ⊕ Fin 3 → ℂ)) (hO : IsOpen O)
    (hOne : O.Nonempty) :
    ∃ vt ∈ O, ∃ κ : Fin 3 → ℂ, MvPolynomial.eval vt c ≠ 0 ∧
      MvPolynomial.eval (fun a => S3.G16.wOf vt a + κ (listOf a)) cΦ ≠ 0 := by
  classical
  let Ψ : Idx m₁ m₂ m₃ → MvPolynomial ((Idx m₁ m₂ m₃ ⊕ Fin 3) ⊕ Fin 3) ℂ := fun a =>
    rename Sum.inl (S3.PI.piV a) + X (Sum.inr (listOf a))
  have hΨa : ∀ z : (Idx m₁ m₂ m₃ ⊕ Fin 3) ⊕ Fin 3 → ℂ, ∀ a,
      MvPolynomial.eval z (Ψ a) = S3.G16.wOf (z ∘ Sum.inl) a + z (Sum.inr (listOf a)) := by
    intro z a
    simp only [Ψ, map_add, MvPolynomial.eval_rename, MvPolynomial.eval_X]
    rfl
  have hΨ : ∀ z : (Idx m₁ m₂ m₃ ⊕ Fin 3) ⊕ Fin 3 → ℂ, ∀ p : MvPolynomial (Idx m₁ m₂ m₃) ℂ,
      MvPolynomial.eval z (aeval Ψ p) =
        MvPolynomial.eval (fun a => S3.G16.wOf (z ∘ Sum.inl) a + z (Sum.inr (listOf a))) p := by
    intro z p
    induction p using MvPolynomial.induction_on with
    | C a => simp
    | add p q hp hq => simp only [map_add, hp, hq]
    | mul_X p n hp => simp only [map_mul, hp, aeval_X, hΨa, MvPolynomial.eval_X]
  set Q := rename Sum.inl c * aeval Ψ cΦ with hQ
  have hQ0 : Q ≠ 0 := by
    refine mul_ne_zero (fun h => hc (rename_injective _ Sum.inl_injective (by rw [h, map_zero]))) ?_
    intro h0
    apply hcΦ
    refine MvPolynomial.funext fun y => ?_
    let z : (Idx m₁ m₂ m₃ ⊕ Fin 3) ⊕ Fin 3 → ℂ := Sum.elim (Sum.elim (projE' y) 0) fun l =>
      (∑ w ∈ Finset.univ.filter (fun w : Idx m₁ m₂ m₃ => listOf w = l), y w) /
        ((Finset.univ.filter (fun w : Idx m₁ m₂ m₃ => listOf w = l)).card : ℂ)
    have e := hΨ z cΦ
    rw [h0, map_zero] at e
    have hz : z ∘ Sum.inl = Sum.elim (projE' y) 0 := rfl
    have hpt : (fun a => S3.G16.wOf (z ∘ Sum.inl) a + z (Sum.inr (listOf a))) = y := by
      funext a
      rw [hz, wOf_elim_of_mem (S3.projE'_mem y)]
      exact (eq_add_projE' y a).symm
    rw [map_zero, e, hpt]
  set O' : Set ((Idx m₁ m₂ m₃ ⊕ Fin 3) ⊕ Fin 3 → ℂ) := (fun z => z ∘ Sum.inl) ⁻¹' O with hO'
  have hO'o : IsOpen O' := hO.preimage (continuous_pi fun i => continuous_apply _)
  have hO'ne : O'.Nonempty := by
    obtain ⟨vt, hvt⟩ := hOne
    exact ⟨Sum.elim vt 0, hvt⟩
  obtain ⟨z, hzO, hz⟩ : ∃ z ∈ O', MvPolynomial.eval z Q ≠ 0 := by
    by_contra hcon
    push_neg at hcon
    exact hQ0 (AlgBranch.eq_zero_of_open hO'o hO'ne hcon)
  rw [hQ, map_mul, MvPolynomial.eval_rename, hΨ] at hz
  exact ⟨z ∘ Sum.inl, hzO, fun l => z (Sum.inr l), left_ne_zero_of_mul hz, right_ne_zero_of_mul hz⟩

set_option maxHeartbeats 1600000 in
/-- **the chart on an open set from the corrected B3.16 at points** -/
theorem exists_chartOpenC {T : Trio m₁ m₂ m₃} {Rsp : SeparatedResponse m₁ m₂ m₃} {G : FocalChart m₁ m₂ m₃}
    (hG : IsFocalChart T Rsp G) (hε : ∀ l : Fin 3, listSum l (eVec l : Idx m₁ m₂ m₃ → ℂ) = 1)
    {e : Fin 3 → Idx m₁ m₂ m₃} (he : ∀ i, listOf (e i) = i) {ED : EigenData T} {Δ : Set (Fin ED.n)}
    (hGC : S3.G16.GraphChartAtRSC T G ED Δ) {Φ : ℂ → (Idx m₁ m₂ m₃ → ℂ) → Prop}
    (hΦ : ∃ c : MvPolynomial (Idx m₁ m₂ m₃) ℂ, c ≠ 0 ∧ ∀ x, MvPolynomial.eval x c ≠ 0 →
      ‖projE' x - G.v₀‖ < G.ρ → ∃ δ > 0, ∀ t v, (G.sub (projE' x) δ).Pt t v → Φ t v) :
    Nonempty (ChartOpen T G e ED Δ Φ) := by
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
  obtain ⟨N, hN, vc, wc, hvc, hwc, hvc0, -, -, HN⟩ := HG vt hvt1 hv₁ρ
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
            hc := ?_, hker := ?_, hval := ?_ }⟩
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

end S45

end Circle
