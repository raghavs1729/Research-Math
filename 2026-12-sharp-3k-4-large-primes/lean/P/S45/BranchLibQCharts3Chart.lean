import P.S45.BranchLibQBase
import P.S45.BranchLibQFocalExists
import P.Poly.ImplicitAnalytic

/-!
# Charts3Chart — focal charts with analytic chart function (input of the field `charts`)

`focalChart_at` (FocalExists.lean) builds the chart from the C¹ implicit function. Here the same chart is shown to
have a chart function analytic at `(0, v₀)`: the fixed-point map `gfun` is analytic where the `J`-block is
nonsingular (`contDiffAt_gfun` with `n = ω`), so the analytic implicit function theorem
(`CirclePlan.Poly.analytic_implicit_function`) gives an analytic solution, which agrees with the C¹ one near
`(0, v₀)` by uniqueness (`exists_implicit_an`). `focalChart_an` is `focalChart_at` with this extra conclusion
(the proof is that of `focalChart_at`, with one more step); `focalGraph_exists_an` is B3.1 with analyticity.
-/

open Matrix MvPolynomial Circle Fuchs Filter Topology
open scoped ContDiff

noncomputable section

namespace S3Q
open S3

variable {m₁ m₂ m₃ : ℕ} (T : Trio m₁ m₂ m₃) (hn : Nonempty3 m₁ m₂ m₃)

/-- `exists_implicit` with an implicit function analytic at the base point -/
theorem exists_implicit_an {J : Finset (Idx m₁ m₂ m₃)} (hJ : AvoidsRep hn J)
    (Fv : (Idx m₁ m₂ m₃ → ℂ) → Fin 3 → ℂ) {v₀ : Idx m₁ m₂ m₃ → ℂ}
    (hv₀ : v₀ ∈ (zeroSum : Submodule ℂ (Idx m₁ m₂ m₃ → ℂ)))
    (hA₀ : (blkA J (Nm T hn 0 v₀ 0)).det ≠ 0) (hΦ₀ : Phi T hn 0 v₀ 0 hJ = Fv v₀) :
    ∃ (ψ : ℂ × (Idx m₁ m₂ m₃ → ℂ) → Fin 3 → ℂ) (U : Set ((ℂ × (Idx m₁ m₂ m₃ → ℂ)) × (Fin 3 → ℂ))),
      IsOpen U ∧ (((0 : ℂ), v₀), -Fv v₀) ∈ U ∧
      (∀ y ∈ U, (blkA J (Nm T hn y.1.1 (piE y.1.2) (y.1.1 • y.2))).det ≠ 0) ∧
      (∀ y ∈ U, ((fderiv ℂ (gfun T hn hJ) y).comp
        (ContinuousLinearMap.inr ℂ (ℂ × (Idx m₁ m₂ m₃ → ℂ)) (Fin 3 → ℂ))).IsInvertible) ∧
      (∀ y ∈ U, gfun T hn hJ y = 0 → ψ y.1 = y.2) ∧
      ψ ((0 : ℂ), v₀) = -Fv v₀ ∧
      (∀ᶠ z in 𝓝 ((0 : ℂ), v₀), (z, ψ z) ∈ U ∧ gfun T hn hJ (z, ψ z) = 0 ∧ DifferentiableAt ℂ ψ z) ∧
      AnalyticAt ℂ ψ ((0 : ℂ), v₀) := by
  obtain ⟨ψ, U, hUo, hu₀U, hU1, hU2, hU3, hψ0, hψev⟩ := exists_implicit T hn hJ Fv hv₀ hA₀ hΦ₀
  refine ⟨ψ, U, hUo, hu₀U, hU1, hU2, hU3, hψ0, hψev, ?_⟩
  set u₀ : (ℂ × (Idx m₁ m₂ m₃ → ℂ)) × (Fin 3 → ℂ) := (((0 : ℂ), v₀), -Fv v₀) with hu₀
  have hA₀' : (blkA J (Nm T hn u₀.1.1 (piE u₀.1.2) (u₀.1.1 • u₀.2))).det ≠ 0 := by
    simpa [u₀, piE_of_mem hv₀] using hA₀
  have han : AnalyticAt ℂ (gfun T hn hJ) u₀ := (contDiffAt_gfun T hn hJ ω hA₀').analyticAt
  have hg0 : gfun T hn hJ u₀ = 0 := by
    have h := hψev.self_of_nhds
    rw [hψ0] at h
    exact h.2.1
  obtain ⟨ψω, hψω0, hψωan, hψωev, -⟩ := CirclePlan.Poly.analytic_implicit_function han (hU2 u₀ hu₀U)
  have hmapU : ∀ᶠ z in 𝓝 ((0 : ℂ), v₀), (z, ψω z) ∈ U := by
    have hc : ContinuousAt (fun z => (z, ψω z)) ((0 : ℂ), v₀) :=
      continuousAt_id.prodMk hψωan.continuousAt
    have hU' : U ∈ 𝓝 (((0 : ℂ), v₀), ψω ((0 : ℂ), v₀)) := by
      rw [show ψω ((0 : ℂ), v₀) = -Fv v₀ from hψω0]; exact hUo.mem_nhds hu₀U
    exact hc.preimage_mem_nhds hU'
  refine hψωan.congr ?_
  filter_upwards [hmapU, hψωev] with z hz1 hz2
  rw [hg0] at hz2
  exact (hU3 _ hz1 hz2).symm

/-- **a focal chart at a good base point** -/
theorem focalChart_an (Rsp : SeparatedResponse m₁ m₂ m₃) (hbound : twoR T ≤ twoK T + 2)
    {J : Finset (Idx m₁ m₂ m₃)} (hJ : AvoidsRep hn J) (hcard : J.card = twoK T)
    {v₀ : Idx m₁ m₂ m₃ → ℂ} (hv₀ : v₀ ∈ (zeroSum : Submodule ℂ (Idx m₁ m₂ m₃ → ℂ)))
    (hA₀ : (blkA J (Nm T hn 0 v₀ 0)).det ≠ 0) (hden₀ : ∀ l, eval v₀ (Rsp.den l) ≠ 0)
    (hΦ : ∀ v ∈ (zeroSum : Submodule ℂ (Idx m₁ m₂ m₃ → ℂ)), (blkA J (Nm T hn 0 v 0)).det ≠ 0 →
      (∀ l, eval v (Rsp.den l) ≠ 0) → Phi T hn 0 v 0 hJ = fun l => Rsp.F l v) :
    ∃ G : FocalChart m₁ m₂ m₃, G.v₀ = v₀ ∧ IsFocalChart T Rsp G ∧
      AnalyticAt ℂ (fun q : ℂ × (Idx m₁ m₂ m₃ → ℂ) => G.p q.1 q.2) (0, G.v₀) := by
  set Fv : (Idx m₁ m₂ m₃ → ℂ) → Fin 3 → ℂ := fun w l => Rsp.F l w
  have hpv₀ : piE v₀ = v₀ := piE_of_mem hv₀
  have hΦ₀ : Phi T hn 0 v₀ 0 hJ = Fv v₀ := hΦ v₀ hv₀ hA₀ hden₀
  obtain ⟨ψ, U, hUo, hu₀U, hU1, hU2, hU3, hψ0, hψev, hψan⟩ := exists_implicit_an T hn hJ Fv hv₀ hA₀ hΦ₀
  -- conditions near `(0, v₀)`
  have hcpi : Continuous (fun z : ℂ × (Idx m₁ m₂ m₃ → ℂ) => piE z.2) := piE.continuous.comp continuous_snd
  have hE2 : ∀ᶠ z in 𝓝 ((0 : ℂ), v₀), ∀ l, eval z.2 (Rsp.den l) ≠ 0 ∧ eval (piE z.2) (Rsp.den l) ≠ 0 := by
    rw [eventually_all]
    intro l
    refine Eventually.and ?_ ?_
    · exact ((MvPolynomial.continuous_eval _).comp continuous_snd).continuousAt.eventually_ne (hden₀ l)
    · refine ((MvPolynomial.continuous_eval _).comp hcpi).continuousAt.eventually_ne ?_
      simpa [hpv₀] using hden₀ l
  have hE3 : ∀ᶠ z in 𝓝 ((0 : ℂ), v₀), (blkA J (Nm T hn 0 (piE z.2) 0)).det ≠ 0 := by
    have hc : Continuous (fun z : ℂ × (Idx m₁ m₂ m₃ → ℂ) => (blkA J (Nm T hn 0 (piE z.2) 0)).det) := by
      have h := Continuous.comp (g := fun x : ℂ × (Idx m₁ m₂ m₃ → ℂ) × (Fin 3 → ℂ) =>
        (blkA J (Nm T hn x.1 x.2.1 x.2.2)).det)
        (f := fun z : ℂ × (Idx m₁ m₂ m₃ → ℂ) => ((0 : ℂ), piE z.2, (0 : Fin 3 → ℂ)))
        (continuous_blkA_det T hn J) (continuous_const.prodMk (hcpi.prodMk continuous_const))
      exact h
    refine hc.continuousAt.eventually_ne ?_
    simpa [hpv₀] using hA₀
  -- locality data in the variables `(t, y')`
  have hLc : Continuous (fun z : ℂ × (Idx m₁ m₂ m₃ → ℂ) => (z.1, piE z.2, uL z.2)) :=
    continuous_fst.prodMk (hcpi.prodMk (continuous_uL.comp continuous_snd))
  have huv₀ : uL v₀ = 0 := funext fun l => (Submodule.mem_iInf _).mp hv₀ l
  have hE4 : ∀ᶠ z in 𝓝 ((0 : ℂ), v₀), (blkA J (Nm T hn z.1 (piE z.2) (uL z.2))).det ≠ 0 ∧
      ((z.1, piE z.2), -Phi T hn z.1 (piE z.2) (uL z.2) hJ) ∈ U := by
    refine Eventually.and ?_ ?_
    · have hc : Continuous (fun z : ℂ × (Idx m₁ m₂ m₃ → ℂ) =>
          (blkA J (Nm T hn z.1 (piE z.2) (uL z.2))).det) := by
        have h := Continuous.comp (g := fun x : ℂ × (Idx m₁ m₂ m₃ → ℂ) × (Fin 3 → ℂ) =>
          (blkA J (Nm T hn x.1 x.2.1 x.2.2)).det)
          (f := fun z : ℂ × (Idx m₁ m₂ m₃ → ℂ) => (z.1, piE z.2, uL z.2)) (continuous_blkA_det T hn J) hLc
        exact h
      refine hc.continuousAt.eventually_ne ?_
      simpa [hpv₀, huv₀] using hA₀
    · have hΦc : ContinuousAt (fun x : ℂ × (Idx m₁ m₂ m₃ → ℂ) × (Fin 3 → ℂ) =>
          Phi T hn x.1 x.2.1 x.2.2 hJ) ((0 : ℂ), v₀, (0 : Fin 3 → ℂ)) :=
        (contDiffAt_Phi T hn hJ 0 ((0 : ℂ), v₀, (0 : Fin 3 → ℂ)) hA₀).continuousAt
      have hΦc' : ContinuousAt (fun z : ℂ × (Idx m₁ m₂ m₃ → ℂ) => Phi T hn z.1 (piE z.2) (uL z.2) hJ)
          ((0 : ℂ), v₀) := by
        have h := ContinuousAt.comp (g := fun x : ℂ × (Idx m₁ m₂ m₃ → ℂ) × (Fin 3 → ℂ) =>
          Phi T hn x.1 x.2.1 x.2.2 hJ) (f := fun z : ℂ × (Idx m₁ m₂ m₃ → ℂ) => (z.1, piE z.2, uL z.2))
          (x := ((0 : ℂ), v₀)) (by simpa [hpv₀, huv₀] using hΦc) hLc.continuousAt
        exact h
      have hc : ContinuousAt (fun z : ℂ × (Idx m₁ m₂ m₃ → ℂ) =>
          ((z.1, piE z.2), -Phi T hn z.1 (piE z.2) (uL z.2) hJ)) ((0 : ℂ), v₀) :=
        (continuous_fst.prodMk hcpi).continuousAt.prodMk hΦc'.neg
      refine hc.preimage_mem_nhds (hUo.mem_nhds ?_)
      simpa [hpv₀, huv₀, hΦ₀] using hu₀U
  obtain ⟨r, hr, hall⟩ := Metric.eventually_nhds_iff.mp ((hψev.and hE2).and (hE3.and hE4))
  have hbox : ∀ t v, ‖t‖ < r → ‖v - v₀‖ < r → dist (t, v) ((0 : ℂ), v₀) < r := by
    intro t v ht hv
    rw [Prod.dist_eq, max_lt_iff, dist_zero_right, dist_eq_norm]
    exact ⟨ht, hv⟩
  -- `δ`
  obtain ⟨δ, hδ, hδr⟩ : ∃ δ > 0, δ ≤ r ∧ ∀ y : Idx m₁ m₂ m₃ → ℂ, ‖y - v₀‖ < δ → ‖piE y - v₀‖ < r := by
    have hc : ContinuousAt (piE : (Idx m₁ m₂ m₃ → ℂ) →L[ℂ] _) v₀ := piE.continuous.continuousAt
    obtain ⟨δ', hδ', h'⟩ := Metric.eventually_nhds_iff.mp
      (hc.preimage_mem_nhds (Metric.ball_mem_nhds (piE v₀) hr))
    refine ⟨min δ' r, lt_min hδ' hr, min_le_right _ _, fun y hy => ?_⟩
    have := h' (show dist y v₀ < δ' by rw [dist_eq_norm]; exact hy.trans_le (min_le_left _ _))
    rw [Metric.mem_ball, dist_eq_norm, hpv₀] at this
    exact this
  -- the chart
  set G : FocalChart m₁ m₂ m₃ :=
    { v₀ := v₀, ε := r, ρ := r, p := fun t v => ψ (t, v) + (Fv (piE v) - Fv v) }
  have hGp_E : ∀ t v, v ∈ (zeroSum : Submodule ℂ (Idx m₁ m₂ m₃ → ℂ)) → G.p t v = ψ (t, v) := by
    intro t v hv
    show ψ (t, v) + (Fv (piE v) - Fv v) = ψ (t, v)
    rw [piE_of_mem hv, sub_self, add_zero]
  have hGy : ∀ t v, G.y t v = v + t • eOf (G.p t v) := fun t v => rfl
  refine ⟨G, rfl, ⟨hv₀, hr, hr, ?_, ?_, ?_, δ, hδ, ?_⟩, ?_⟩
  · -- holomorphy
    intro tv htv
    obtain ⟨ht, hv⟩ := htv
    rw [Metric.mem_ball, dist_zero_right] at ht
    rw [Metric.mem_ball, dist_eq_norm] at hv
    obtain ⟨⟨⟨-, -, hdψ⟩, hd⟩, -⟩ := hall (hbox tv.1 tv.2 ht hv)
    refine DifferentiableAt.differentiableWithinAt ?_
    have h1 : DifferentiableAt ℂ (fun w => Fv (piE w)) tv.2 :=
      ((contDiffAt_F Rsp 1 fun l => (hd l).2).differentiableAt one_ne_zero).comp tv.2
        piE.differentiableAt
    have h2 : DifferentiableAt ℂ Fv tv.2 :=
      (contDiffAt_F Rsp 1 fun l => (hd l).1).differentiableAt one_ne_zero
    exact hdψ.add ((h1.comp tv differentiableAt_snd).sub (h2.comp tv differentiableAt_snd))
  · -- `p(0, v) = −F(v)`
    intro v hv l
    obtain ⟨⟨⟨-, hg, -⟩, hd⟩, hA, -⟩ := hall (hbox 0 v (by simpa using hr) hv)
    have hψ : ψ ((0 : ℂ), v) = -Fv (piE v) := by
      have : ψ ((0 : ℂ), v) + Phi T hn 0 (piE v) 0 hJ = 0 := by
        simpa [gfun] using hg
      rw [hΦ (piE v) (piE_mem hn v) hA fun l => (hd l).2] at this
      exact eq_neg_of_add_eq_zero_left this
    show (ψ ((0 : ℂ), v) + (Fv (piE v) - Fv v)) l = -Rsp.F l v
    rw [hψ]
    simp only [Fv, Pi.add_apply, Pi.neg_apply, Pi.sub_apply]
    ring
  · -- rank `2k` on the graph
    intro t v ht0 htr hv hvr
    obtain ⟨⟨⟨hyU, hg, -⟩, -⟩, -⟩ := hall (hbox t v htr hvr)
    have ht : t ≠ 0 := norm_pos_iff.mp ht0
    have hpv : piE v = v := piE_of_mem hv
    have hdet : (blkA J (Nm T hn t v (t • ψ (t, v)))).det ≠ 0 := by
      have := hU1 _ hyU; simpa [hpv] using this
    rw [hGy, hGp_E t v hv, rank_Lt_eq_card_add T hn hJ ht hv _ hdet,
      resM_eq_zero_on_graph T hn hJ hbound hcard hUo hU1 hU2 ht hv hyU hg, rank_zero, add_zero, hcard]
  · -- locality
    intro t y' ht0 htr hy'δ hrank
    have ht : t ≠ 0 := norm_pos_iff.mp ht0
    obtain ⟨-, -, hA, hU⟩ := hall (hbox t y' htr (hy'δ.trans_le hδr.1))
    dsimp only at hA hU
    obtain ⟨v, hvdef⟩ : ∃ v, v = piE y' := ⟨_, rfl⟩
    obtain ⟨s, hsdef⟩ : ∃ s, s = uL y' := ⟨_, rfl⟩
    obtain ⟨p, hpdef⟩ : ∃ p, p = t⁻¹ • s := ⟨_, rfl⟩
    rw [← hvdef, ← hsdef] at hA hU
    have hv : v ∈ (zeroSum : Submodule ℂ (Idx m₁ m₂ m₃ → ℂ)) := hvdef ▸ piE_mem hn y'
    have hpv : piE v = v := piE_of_mem hv
    have hts : t • p = s := by rw [hpdef, smul_smul, mul_inv_cancel₀ ht, one_smul]
    have hy' : y' = v + t • eOf p := by
      rw [hvdef, hpdef, hsdef]; exact eq_piE_add ht y'
    have hA' : (blkA J (Nm T hn t v (t • p))).det ≠ 0 := by rw [hts]; exact hA
    -- the residual vanishes
    have hres : resM T hn J t v p = 0 := by
      have h1 := rank_Lt_eq_card_add T hn hJ ht hv p hA'
      rw [← hy'] at h1
      rw [← rank_eq_zero_iff']
      omega
    have hp : p + Phi T hn t v s hJ = 0 := by
      refine (Xp_eq_zero_iff _).mp fun i j => ?_
      have := congrFun (congrFun hres (rJ hn hJ i)) (rJ hn hJ j)
      rwa [resM_rep T hn hJ, hts] at this
    have hpU : ((t, v), p) ∈ U := by
      have : p = -Phi T hn t v s hJ := eq_neg_of_add_eq_zero_left hp
      rw [this]; exact hU
    have hg : gfun T hn hJ ((t, v), p) = 0 := by
      show p + Phi T hn t (piE v) (t • p) hJ = 0
      rw [hpv, hts, hp]
    have hψ : ψ (t, v) = p := hU3 _ hpU hg
    refine ⟨v, hv, hvdef ▸ hδr.2 y' hy'δ, ?_⟩
    rw [hGy, hGp_E t v hv, hψ]
    exact hy'
  · -- analyticity at the base point
    have hd1 : ∀ l, eval (piE v₀) (Rsp.den l) ≠ 0 := by rw [hpv₀]; exact hden₀
    have hFpi : ContDiffAt ℂ ω (fun q : ℂ × (Idx m₁ m₂ m₃ → ℂ) => Fv (piE q.2)) ((0 : ℂ), v₀) :=
      (contDiffAt_F Rsp ω hd1).comp ((0 : ℂ), v₀) ((piE.contDiff.comp contDiff_snd).contDiffAt)
    have hF : ContDiffAt ℂ ω (fun q : ℂ × (Idx m₁ m₂ m₃ → ℂ) => Fv q.2) ((0 : ℂ), v₀) :=
      (contDiffAt_F Rsp ω hden₀).comp ((0 : ℂ), v₀) contDiff_snd.contDiffAt
    have h := (hψan.contDiffAt (n := ω)).add (hFpi.sub hF)
    exact h.analyticAt

/-- **B3.1 with analytic chart functions**: generically on `E` there is a focal chart whose chart function is
analytic at `(0, v₀)` -/
theorem focalGraph_exists_an (hU : True) (MM : TrioN m₁ m₂ m₃)
    (Rsp : SeparatedResponse m₁ m₂ m₃) (hR : IsLineResponse MM.T Rsp) :
    Generically (σ := Idx m₁ m₂ m₃) (K := ℂ) fun x =>
      ∃ G : FocalChart m₁ m₂ m₃, G.v₀ = projE' x ∧ IsFocalChart MM.T Rsp G ∧
        AnalyticAt ℂ (fun q : ℂ × (Idx m₁ m₂ m₃ → ℂ) => G.p q.1 q.2) (0, G.v₀) := by
  have hn := nonempty3_of_MM MM
  obtain ⟨J, c₁, hJ, hcard, hc₁, hc₁A⟩ := exists_generic_J MM.T hn
  obtain ⟨c, hc, hden, hΦ⟩ := Phi_zero_eq_F MM.T hn Rsp hR hJ hcard hc₁ hc₁A
  refine ⟨c * c₁, mul_ne_zero hc hc₁, fun x hx => ?_⟩
  rw [eval_mul] at hx
  exact focalChart_an MM.T hn Rsp MM.rank hJ hcard (projE'_mem x) (hc₁A x (right_ne_zero_of_mul hx))
    (hden x (left_ne_zero_of_mul hx)) hΦ

end S3Q
