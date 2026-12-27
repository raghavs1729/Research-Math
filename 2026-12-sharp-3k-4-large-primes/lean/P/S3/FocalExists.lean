import P.S3.GraphRank
import P.Circle.S3Statements

/-!
# B3.1 `focalGraph_exists` (focallocus.md l.12–56)

`focalChart_at`: at a base point `v₀ ∈ E` where the eliminated `J`-block is nonsingular, the
denominators of `F` do not vanish and `Φ(0, ·, 0) = F` on `E`, the chart
`p(t, v) = ψ(t, v) + F(piE v) − F(v)` (with `ψ` the implicit function of `Chart.lean`) is a focal
chart: holomorphic, `p(0, v) = −F(v)`, rank `2k` on the graph (`GraphRank.lean`), and local
(every rank drop near `v₀` lies on the graph: with `v = piE y'`, `s = u(y')`, `p = s/t`, the
vanishing residual forces `p = −Φ(t, v, s)`, which is near `−F(v₀)`, and the implicit function
theorem's uniqueness gives `p = ψ(t, v)`).

`focalGraph_exists_proof` is the original statement.
-/

open Matrix MvPolynomial Circle Fuchs Filter Topology

noncomputable section

namespace S3

variable {m₁ m₂ m₃ : ℕ} (T : Trio m₁ m₂ m₃) (hn : Nonempty3 m₁ m₂ m₃)

theorem continuous_uL : Continuous (uL : (Idx m₁ m₂ m₃ → ℂ) →ₗ[ℂ] (Fin 3 → ℂ)) :=
  LinearMap.continuous_of_finiteDimensional _

theorem eOf_eq_sum (p : Fin 3 → ℂ) : (eOf p : Idx m₁ m₂ m₃ → ℂ) = ∑ l, p l • eVec l := rfl

/-- **a focal chart at a good base point** -/
theorem focalChart_at (Rsp : SeparatedResponse m₁ m₂ m₃) (hbound : twoR T ≤ twoK T + 2)
    {J : Finset (Idx m₁ m₂ m₃)} (hJ : AvoidsRep hn J) (hcard : J.card = twoK T)
    {v₀ : Idx m₁ m₂ m₃ → ℂ} (hv₀ : v₀ ∈ (zeroSum : Submodule ℂ (Idx m₁ m₂ m₃ → ℂ)))
    (hA₀ : (blkA J (Nm T hn 0 v₀ 0)).det ≠ 0) (hden₀ : ∀ l, eval v₀ (Rsp.den l) ≠ 0)
    (hΦ : ∀ v ∈ (zeroSum : Submodule ℂ (Idx m₁ m₂ m₃ → ℂ)), (blkA J (Nm T hn 0 v 0)).det ≠ 0 →
      (∀ l, eval v (Rsp.den l) ≠ 0) → Phi T hn 0 v 0 hJ = fun l => Rsp.F l v) :
    ∃ G : FocalChart m₁ m₂ m₃, G.v₀ = v₀ ∧ IsFocalChart T Rsp G := by
  set Fv : (Idx m₁ m₂ m₃ → ℂ) → Fin 3 → ℂ := fun w l => Rsp.F l w
  have hpv₀ : piE v₀ = v₀ := piE_of_mem hv₀
  have hΦ₀ : Phi T hn 0 v₀ 0 hJ = Fv v₀ := hΦ v₀ hv₀ hA₀ hden₀
  obtain ⟨ψ, U, hUo, hu₀U, hU1, hU2, hU3, hψ0, hψev⟩ := exists_implicit T hn hJ Fv hv₀ hA₀ hΦ₀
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
  refine ⟨G, rfl, hv₀, hr, hr, ?_, ?_, ?_, δ, hδ, ?_⟩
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

/-- the lists of a matched minimum are nonempty -/
theorem nonempty3_of_MM (MM : MatchedMinimum m₁ m₂ m₃) : Nonempty3 m₁ m₂ m₃ :=
  ⟨by have := MM.counts.1; omega, by have := MM.counts.2.1; omega, by have := MM.counts.2.2; omega⟩

/-- **B3.1** `focalGraph_exists`, the original statement -/
theorem focalGraph_exists_proof (hU : UnitaryRankBound) (MM : MatchedMinimum m₁ m₂ m₃)
    (Rsp : SeparatedResponse m₁ m₂ m₃) (hR : IsLineResponse MM.T Rsp) :
    Generically (σ := Idx m₁ m₂ m₃) (K := ℂ) fun x =>
      ∃ G : FocalChart m₁ m₂ m₃, G.v₀ = projE' x ∧ IsFocalChart MM.T Rsp G := by
  have hn := nonempty3_of_MM MM
  obtain ⟨J, c₁, hJ, hcard, hc₁, hc₁A⟩ := exists_generic_J MM.T hn
  obtain ⟨c, hc, hden, hΦ⟩ := Phi_zero_eq_F MM.T hn Rsp hR hJ hcard hc₁ hc₁A
  refine ⟨c * c₁, mul_ne_zero hc hc₁, fun x hx => ?_⟩
  rw [eval_mul] at hx
  have hpv : piE (projE' x) = projE' x := piE_of_mem (projE'_mem x)
  exact focalChart_at MM.T hn Rsp (hU MM) hJ hcard (projE'_mem x) (hc₁A x (right_ne_zero_of_mul hx))
    (hden x (left_ne_zero_of_mul hx)) hΦ

/-- the statement exactly as in `S3Statements.lean` -/
theorem focalGraph_exists_statement :
    ∀ (_hU : UnitaryRankBound) {m₁ m₂ m₃ : ℕ} (MM : MatchedMinimum m₁ m₂ m₃)
      (Rsp : SeparatedResponse m₁ m₂ m₃) (_hR : IsLineResponse MM.T Rsp),
      Generically (σ := Idx m₁ m₂ m₃) (K := ℂ) fun x =>
        ∃ G : FocalChart m₁ m₂ m₃, G.v₀ = projE' x ∧ IsFocalChart MM.T Rsp G :=
  fun hU _ _ _ MM Rsp hR => focalGraph_exists_proof hU MM Rsp hR

/-!
## B3.4, first bullet: separation from a derivative condition (corrected `focalGraph_product`)

`focalGraph_product` quantifies over `v, v'` in a ball of `D`; a focal chart is only
constrained on `E` (and at `t = 0`), so the statement needs `v, v' ∈ E`.
`FocalProduct` is the corrected statement. `focalProduct_of_deriv` reduces it to the pointwise
condition delivered by B3.2–B3.3: at graph points with `t ≠ 0`, the derivative of `w ↦ p_l(t, w)` vanishes
in every direction of `E` that is zero on list `l`. At `t = 0` nothing is needed: `p = −F` and `F_l`
only involves the variables of list `l` (`F_congr`).
-/


/-- **B3.3–B3.4, corrected**: `focalGraph_product` with `v, v' ∈ E` -/
def FocalProduct (G : FocalChart m₁ m₂ m₃) : Prop :=
  ∀ t v v' (l : Fin 3), ‖t‖ < G.ε → v ∈ (zeroSum : Submodule ℂ (Idx m₁ m₂ m₃ → ℂ)) →
    v' ∈ (zeroSum : Submodule ℂ (Idx m₁ m₂ m₃ → ℂ)) → ‖v - G.v₀‖ < G.ρ → ‖v' - G.v₀‖ < G.ρ →
      (∀ a, listOf a = l → v a = v' a) → G.p t v l = G.p t v' l

/-- polynomials in the variables of list `l` only see list `l` -/
theorem eval_congr_list {f : MvPolynomial (Idx m₁ m₂ m₃) ℂ} {l : Fin 3}
    (hf : ∀ c ∈ f.support, ∀ a, c a ≠ 0 → listOf a = l) {v v' : Idx m₁ m₂ m₃ → ℂ}
    (h : ∀ a, listOf a = l → v a = v' a) : eval v f = eval v' f := by
  rw [eval_eq', eval_eq']
  refine Finset.sum_congr rfl fun c hc => ?_
  congr 1
  refine Finset.prod_congr rfl fun a _ => ?_
  by_cases ha : c a = 0
  · rw [ha, pow_zero, pow_zero]
  · rw [h a (hf c hc a ha)]

theorem F_congr (Rsp : SeparatedResponse m₁ m₂ m₃) (l : Fin 3) {v v' : Idx m₁ m₂ m₃ → ℂ}
    (h : ∀ a, listOf a = l → v a = v' a) : Rsp.F l v = Rsp.F l v' := by
  have hn : ∀ c ∈ (Rsp.num l).support, ∀ a, c a ≠ 0 → listOf a = l := fun c hc =>
    Rsp.local_vars l c (Finset.mem_union_left _ hc)
  have hd : ∀ c ∈ (Rsp.den l).support, ∀ a, c a ≠ 0 → listOf a = l := fun c hc =>
    Rsp.local_vars l c (Finset.mem_union_right _ hc)
  rw [SeparatedResponse.F, SeparatedResponse.F, eval_congr_list hn h, eval_congr_list hd h]

/-- **reduction of the corrected product statement to the derivative condition** -/
theorem focalProduct_of_deriv (T : Trio m₁ m₂ m₃) (Rsp : SeparatedResponse m₁ m₂ m₃)
    (G : FocalChart m₁ m₂ m₃) (hG : IsFocalChart T Rsp G)
    (hder : ∀ t v (l : Fin 3), 0 < ‖t‖ → ‖t‖ < G.ε →
      v ∈ (zeroSum : Submodule ℂ (Idx m₁ m₂ m₃ → ℂ)) → ‖v - G.v₀‖ < G.ρ →
      ∀ d ∈ (zeroSum : Submodule ℂ (Idx m₁ m₂ m₃ → ℂ)), (∀ a, listOf a = l → d a = 0) →
        fderiv ℂ (fun w => G.p t w l) v d = 0) :
    FocalProduct G := by
  obtain ⟨-, -, -, hhol, hp0, -, -⟩ := hG
  intro t v v' l ht hv hv' hvr hv'r hvv'
  by_cases ht0 : t = 0
  · subst ht0
    rw [hp0 v hvr, hp0 v' hv'r, F_congr Rsp l hvv']
  have htpos : 0 < ‖t‖ := norm_pos_iff.mpr ht0
  set d := v' - v
  set w : ℂ → Idx m₁ m₂ m₃ → ℂ := fun s => v + s • d
  set S : Set ℂ := {s | ‖w s - G.v₀‖ < G.ρ}
  have hwc : Continuous w := continuous_const.add (continuous_id.smul continuous_const)
  have hSo : IsOpen S := isOpen_lt ((hwc.sub continuous_const).norm) continuous_const
  have hSc : Convex ℝ S := by
    intro a ha b hb α β hα hβ hαβ
    have e : w (α • a + β • b) = α • w a + β • w b := by
      have hv1 : v = α • v + β • v := by rw [← add_smul, hαβ, one_smul]
      simp only [w, add_smul, smul_add, smul_assoc]
      conv_lhs => rw [hv1]
      abel
    have ha' : w a ∈ Metric.ball G.v₀ G.ρ := by rw [Metric.mem_ball, dist_eq_norm]; exact ha
    have hb' : w b ∈ Metric.ball G.v₀ G.ρ := by rw [Metric.mem_ball, dist_eq_norm]; exact hb
    have := (convex_ball G.v₀ G.ρ) ha' hb' hα hβ hαβ
    rw [← e, Metric.mem_ball, dist_eq_norm] at this
    exact this
  have hwE : ∀ s, w s ∈ (zeroSum : Submodule ℂ (Idx m₁ m₂ m₃ → ℂ)) := fun s =>
    (zeroSum : Submodule ℂ _).add_mem hv ((zeroSum : Submodule ℂ _).smul_mem s
      ((zeroSum : Submodule ℂ _).sub_mem hv' hv))
  have hd0 : ∀ a, listOf a = l → d a = 0 := fun a ha => by simp [d, hvv' a ha]
  -- differentiability of `w ↦ p_l(t, w)` in the ball
  have hdiff : ∀ u, ‖u - G.v₀‖ < G.ρ → DifferentiableAt ℂ (fun w => G.p t w l) u := by
    intro u hu
    have hmem : (t, u) ∈ Metric.ball (0 : ℂ) G.ε ×ˢ Metric.ball G.v₀ G.ρ :=
      ⟨by simpa using ht, by simpa [dist_eq_norm] using hu⟩
    have hopen : IsOpen (Metric.ball (0 : ℂ) G.ε ×ˢ Metric.ball G.v₀ G.ρ) :=
      Metric.isOpen_ball.prod Metric.isOpen_ball
    have h1 := (hhol (t, u) hmem).differentiableAt (hopen.mem_nhds hmem)
    have h2 : DifferentiableAt ℂ (fun w : Idx m₁ m₂ m₃ → ℂ => G.p t w) u :=
      h1.comp u (differentiableAt_const t |>.prodMk differentiableAt_id)
    exact (differentiableAt_apply l _).comp u h2
  set φ : ℂ → ℂ := fun s => G.p t (w s) l
  have hφd : ∀ s ∈ S, HasDerivAt φ (fderiv ℂ (fun w => G.p t w l) (w s) d) s := by
    intro s hs
    have hw : HasDerivAt w d s := by
      have h := ((hasDerivAt_id s).smul_const d).const_add v
      rw [one_smul] at h
      exact h
    exact (hdiff (w s) hs).hasFDerivAt.comp_hasDerivAt s hw
  have h0S : (0 : ℂ) ∈ S := by simpa [S, w] using hvr
  have h1S : (1 : ℂ) ∈ S := by simpa [S, w, d] using hv'r
  have hconst := hSo.is_const_of_deriv_eq_zero hSc.isPreconnected
    (fun s hs => (hφd s hs).differentiableAt.differentiableWithinAt)
    (fun s hs => by
      rw [(hφd s hs).deriv]
      exact hder t (w s) l htpos ht (hwE s) hs d
        ((zeroSum : Submodule ℂ _).sub_mem hv' hv) hd0) h0S h1S
  simpa [φ, w, d] using hconst

end S3
